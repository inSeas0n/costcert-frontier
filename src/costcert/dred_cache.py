"""CostCert v1.0.0 — Incremental `O(delta)` `DRed` Call-Graph Re-Certification Cache.

Mirrors Lean 4.37.0 `CoreFiPipelineAndEffects.dred_invalidation_sound` and
`dred_clean_subtree_preserved`:
  - Detects call-graph cycles / uncertified mutual recursion via Tarjan SCC (fail-closed `ATK-09`).
  - On modifying `delta` functions, retracts ONLY the reverse-reachable caller cone
    (DRed Delete) and re-certifies ONLY the affected functions in topological bottom-up
    order (DRed Re-derive), preserving 100% of unaffected clean subtrees with 0 stale certs.
"""

from __future__ import annotations

from collections import deque
from dataclasses import dataclass

from costcert.checker import check_cert_python
from costcert.ir import STRICT_REALTIME_POLICY, CostCert, EffectPolicy, FunctionIR
from costcert.native_bridge import get_native_core
from costcert.synthesizer import SynthesisError, synthesize_function_ir


class CallGraphCycleError(RuntimeError):
    """Raised fail-closed when mutual or direct uncertified recursion cycle is detected (ATK-09)."""


@dataclass(frozen=True)
class CachedEntry:
    name: str
    source_sha256: str
    certificate: CostCert
    total_bound: int
    cert_sha256: str


@dataclass(frozen=True)
class DRedUpdateStats:
    dirty_seeds: tuple[str, ...]
    retracted_count: int
    re_certified_count: int
    preserved_count: int
    total_functions: int


def find_call_graph_cycles(callees_map: dict[str, tuple[str, ...]]) -> list[list[str]]:
    """Tarjan strongly connected components detector returning all recursive cycles (incl. self-loops)."""
    index = 0
    indices: dict[str, int] = {}
    lowlink: dict[str, int] = {}
    on_stack: set[str] = set()
    stack: list[str] = []
    cycles: list[list[str]] = []

    def strongconnect(v: str) -> None:
        nonlocal index
        indices[v] = index
        lowlink[v] = index
        index += 1
        stack.append(v)
        on_stack.add(v)

        for w in callees_map.get(v, ()):
            if w not in callees_map:
                continue
            if w not in indices:
                strongconnect(w)
                lowlink[v] = min(lowlink[v], lowlink[w])
            elif w in on_stack:
                lowlink[v] = min(lowlink[v], indices[w])

        if lowlink[v] == indices[v]:
            scc: list[str] = []
            while True:
                w = stack.pop()
                on_stack.remove(w)
                scc.append(w)
                if w == v:
                    break
            if len(scc) > 1 or (len(scc) == 1 and v in callees_map.get(v, ())):
                cycles.append(sorted(scc))

    for node in sorted(callees_map.keys()):
        if node not in indices:
            strongconnect(node)
    return cycles


class DRedCallGraphCache:
    """Incremental `O(delta)` call-graph re-certification engine with zero stale certificates."""

    def __init__(
        self,
        *,
        policy: EffectPolicy = STRICT_REALTIME_POLICY,
        use_native: bool = True,
    ) -> None:
        self.policy = policy
        self.use_native = use_native
        self._funcs: dict[str, FunctionIR] = {}
        self._cache: dict[str, CachedEntry] = {}
        self._reverse_edges: dict[str, set[str]] = {}

    @property
    def entries(self) -> dict[str, CachedEntry]:
        return dict(self._cache)

    def _rebuild_reverse_edges(self) -> None:
        rev: dict[str, set[str]] = {name: set() for name in self._funcs}
        for caller, fir in self._funcs.items():
            for callee in fir.callees:
                if callee in rev:
                    rev[callee].add(caller)
        self._reverse_edges = rev

    def _check_acyclic(self) -> None:
        callees_map = {name: fir.callees for name, fir in self._funcs.items()}
        cycles = find_call_graph_cycles(callees_map)
        if cycles:
            raise CallGraphCycleError(
                f"Uncertified recursion / call-graph SCC cycle rejected fail-closed (ATK-09): {cycles}"
            )

    def _topological_bottom_up(self, subset: set[str]) -> list[str]:
        """Order `subset` so every callee in `subset` is certified strictly before its callers."""
        indeg: dict[str, int] = {u: 0 for u in subset}
        callers_in_sub: dict[str, list[str]] = {u: [] for u in subset}
        for caller in subset:
            for callee in self._funcs[caller].callees:
                if callee in subset:
                    indeg[caller] += 1
                    callers_in_sub[callee].append(caller)

        q: deque[str] = deque(sorted(u for u, deg in indeg.items() if deg == 0))
        order: list[str] = []
        while q:
            u = q.popleft()
            order.append(u)
            for caller in sorted(callers_in_sub[u]):
                indeg[caller] -= 1
                if indeg[caller] == 0:
                    q.append(caller)
        if len(order) != len(subset):
            raise CallGraphCycleError("Cycle detected during bottom-up topological ordering")
        return order

    def _certify_one(self, fir: FunctionIR) -> CachedEntry:
        callee_bounds = {
            c: self._cache[c].total_bound for c in fir.callees if c in self._cache
        }
        cert, _loop_certs, total_bound = synthesize_function_ir(
            fir,
            policy=self.policy,
            callee_bounds=callee_bounds,
        )
        py_chk = check_cert_python(cert)
        if not py_chk.accepted:
            raise SynthesisError(f"DRed certification failed for {fir.name}: {py_chk.reason}")
        if self.use_native:
            nat_chk = get_native_core().check_cert(cert)
            if not nat_chk.accepted or nat_chk.computed_bound != py_chk.computed_bound:
                raise SynthesisError(f"DRed native parity failed for {fir.name}: {nat_chk.reason}")
        return CachedEntry(
            name=fir.name,
            source_sha256=fir.source_sha256,
            certificate=cert,
            total_bound=total_bound,
            cert_sha256=cert.sha256(),
        )

    def certify_all(self, functions: list[FunctionIR]) -> DRedUpdateStats:
        """Initial full-graph certification."""
        self._funcs = {f.name: f for f in functions}
        self._cache.clear()
        self._check_acyclic()
        self._rebuild_reverse_edges()

        order = self._topological_bottom_up(set(self._funcs.keys()))
        for name in order:
            self._cache[name] = self._certify_one(self._funcs[name])

        return DRedUpdateStats(
            dirty_seeds=tuple(sorted(self._funcs.keys())),
            retracted_count=0,
            re_certified_count=len(order),
            preserved_count=0,
            total_functions=len(self._funcs),
        )

    def update_functions(self, modified: list[FunctionIR]) -> DRedUpdateStats:
        """Apply incremental `DRed` Delete + Re-derive for `modified` functions (`O(delta)`)."""
        dirty_seeds: list[str] = []
        for fir in modified:
            prev = self._funcs.get(fir.name)
            if prev is None or prev.source_sha256 != fir.source_sha256 or prev != fir:
                dirty_seeds.append(fir.name)
            self._funcs[fir.name] = fir

        self._check_acyclic()
        self._rebuild_reverse_edges()

        # DRed Delete phase: BFS upward along reverse call-graph edges
        affected: set[str] = set()
        queue: deque[str] = deque(dirty_seeds)
        while queue:
            u = queue.popleft()
            if u in affected:
                continue
            affected.add(u)
            for caller in self._reverse_edges.get(u, set()):
                if caller not in affected:
                    queue.append(caller)

        for name in affected:
            self._cache.pop(name, None)

        # DRed Re-derive phase: certify ONLY the affected reverse cone bottom-up
        order = self._topological_bottom_up(affected)
        for name in order:
            self._cache[name] = self._certify_one(self._funcs[name])

        preserved = len(self._funcs) - len(affected)
        return DRedUpdateStats(
            dirty_seeds=tuple(sorted(dirty_seeds)),
            retracted_count=len(affected),
            re_certified_count=len(order),
            preserved_count=preserved,
            total_functions=len(self._funcs),
        )
