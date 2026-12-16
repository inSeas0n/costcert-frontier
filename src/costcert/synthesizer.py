"""CostCert v1.0.0 — Untrusted Z3 Potential, Farkas, Halving & NO_WRAP Synthesizer.

Law 0D1 Separation: Z3 lives strictly outside the TCB. Every certificate synthesized
here MUST pass the zero-TCB pure-integer checker (matching Lean 4.37.0 `checkCert`
and C++20/AVX-512F DLL) before being returned. Any `z3.unknown` or `unsat` fails closed.
"""

from __future__ import annotations

from collections import deque
from typing import Any

import z3

from costcert.checker import (
    check_cert_python,
    div_steps_int,
    overshoot_affine_bound,
    triangular_bound,
    two_phase_bound,
)
from costcert.ir import (
    PURE_EFFECTS,
    STRICT_REALTIME_POLICY,
    Channel,
    CoreFiPipelinePayload,
    CostCert,
    Degree2TriangularPayload,
    EffectFlags,
    EffectPolicy,
    FarkasLinearPayload,
    FunctionIR,
    HalvingLogPayload,
    LoopSpecIR,
    OvershootAffinePayload,
    TwoPhasePayload,
)


class SynthesisError(RuntimeError):
    """Raised fail-closed when Z3 cannot synthesize a sound pure-integer certificate."""


def synthesize_farkas_linear(
    rows: list[list[int]],
    rhs: list[int],
    objective: list[int],
    *,
    effects: EffectFlags = PURE_EFFECTS,
    policy: EffectPolicy = STRICT_REALTIME_POLICY,
) -> CostCert:
    """Synthesize minimal-bound non-negative integer Farkas multipliers `lam >= 0, A^T lam = obj`."""
    n_rows = len(rows)
    dim = len(objective)
    if n_rows == 0 or len(rhs) != n_rows or any(len(r) != dim for r in rows):
        raise SynthesisError("Invalid Farkas linear constraint dimensions")

    opt = z3.Optimize()
    lams = [z3.Int(f"lam_{j}") for j in range(n_rows)]
    for lj in lams:
        opt.add(lj >= 0)
    for col in range(dim):
        opt.add(z3.Sum([lams[r] * rows[r][col] for r in range(n_rows)]) == objective[col])
    bound_expr = z3.Sum([lams[r] * rhs[r] for r in range(n_rows)])
    opt.minimize(bound_expr)

    res = opt.check()
    if res != z3.sat:
        raise SynthesisError(f"Z3 failed to synthesize non-negative Farkas multipliers ({res})")

    model = opt.model()
    lam_vals = tuple(model.evaluate(lj, model_completion=True).as_long() for lj in lams)
    bound_val = sum(l_v * r_v for l_v, r_v in zip(lam_vals, rhs, strict=True))

    cert = CostCert(
        payload=FarkasLinearPayload(
            rows=tuple(tuple(r) for r in rows),
            rhs=tuple(rhs),
            multipliers=lam_vals,
            objective=tuple(objective),
            bound=bound_val,
        ),
        effects=effects,
        policy=policy,
    )
    chk = check_cert_python(cert)
    if not chk.accepted:
        raise SynthesisError(f"Synthesized Farkas cert rejected by zero-TCB checker: {chk.reason}")
    return cert


def synthesize_overshoot_affine(
    i0: int,
    n: int,
    stride: int,
    step_cost: int,
    *,
    bitwidth: int = 64,
    is_signed: bool = False,
    early_break_possible: bool = False,
    break_potential: int = 0,
    break_exit_cost: int = 0,
    effects: EffectFlags = PURE_EFFECTS,
    policy: EffectPolicy = STRICT_REALTIME_POLICY,
) -> CostCert:
    """Use Z3 to verify overshoot-safe scaled potential & BitVec NO_WRAP, then emit `CostCert`."""
    if stride < 1 or step_cost < 1:
        raise SynthesisError("Overshoot affine loop requires stride >= 1 and step_cost >= 1")

    # Verify BitVec NO_WRAP via Z3 QF_BV when fixed bitwidth is requested
    if bitwidth in (32, 64):
        s_bv = z3.Solver()
        i_bv = z3.BitVec("i_bv", bitwidth)
        n_bv = z3.BitVecVal(n, bitwidth)
        k_bv = z3.BitVecVal(stride, bitwidth)
        if not is_signed:
            limit = (1 << bitwidth) - 1
            if n + stride > limit:
                raise SynthesisError(
                    f"BitVec({bitwidth}) unsigned NO_WRAP violated: {n} + {stride} > {limit} (BUG4)"
                )
            # Prove no wraparound for any i < n
            s_bv.add(z3.ULT(i_bv, n_bv))
            s_bv.add(z3.Not(z3.UGT(i_bv + k_bv, i_bv)))
            if s_bv.check() != z3.unsat:
                raise SynthesisError(f"Z3 found BitVec({bitwidth}) unsigned wraparound counterexample")
        else:
            limit = (1 << (bitwidth - 1)) - 1
            if n + stride > limit:
                raise SynthesisError(
                    f"BitVec({bitwidth}) signed NO_WRAP violated: {n} + {stride} > {limit} (ATK-06)"
                )
            s_bv.add(i_bv >= 0, i_bv < n_bv)
            s_bv.add(z3.Not((i_bv + k_bv) > i_bv))
            if s_bv.check() != z3.unsat:
                raise SynthesisError(f"Z3 found BitVec({bitwidth}) signed overflow counterexample")
    elif bitwidth != 0:
        raise SynthesisError(f"Unsupported bitwidth {bitwidth} (expected 0, 32, or 64)")

    if early_break_possible and break_potential < 0:
        raise SynthesisError("CFGKAT early break from negative potential state rejected (ATK-10)")

    exact = overshoot_affine_bound(i0, n, stride, step_cost) + (
        break_exit_cost if early_break_possible else 0
    )
    cert = CostCert(
        payload=OvershootAffinePayload(
            i0=i0,
            n=n,
            stride=stride,
            step_cost=step_cost,
            bitwidth=bitwidth,
            is_signed=is_signed,
            early_break_possible=early_break_possible,
            break_potential=break_potential,
            break_exit_cost=break_exit_cost,
            claimed_bound=exact,
        ),
        effects=effects,
        policy=policy,
    )
    chk = check_cert_python(cert)
    if not chk.accepted:
        raise SynthesisError(f"Overshoot affine cert rejected: {chk.reason}")
    return cert


def synthesize_degree2_triangular(
    n: int,
    step_cost: int,
    *,
    effects: EffectFlags = PURE_EFFECTS,
    policy: EffectPolicy = STRICT_REALTIME_POLICY,
) -> CostCert:
    """Synthesize and Z3-validate degree-2 lifted bilinear triangular certificate (`CC2a`)."""
    if n < 1 or step_cost < 1:
        raise SynthesisError("Triangular loop requires n >= 1 and step_cost >= 1")

    # Quick Z3 invariant sanity check on the instantiated n
    i_z, j_z = z3.Ints("i_z j_z")
    two_phi = lambda ii, jj: n * (n - 1) - ii * (ii - 1) - 2 * jj  # noqa: E731
    s = z3.Solver()
    s.add(i_z >= 0, i_z < n, j_z >= 0, j_z <= i_z)
    s.add(
        z3.Not(
            z3.And(
                two_phi(i_z, j_z) >= 0,
                z3.Implies(j_z < i_z, two_phi(i_z, j_z) - two_phi(i_z, j_z + 1) == 2),
                z3.Implies(j_z == i_z, two_phi(i_z, j_z) - two_phi(i_z + 1, 0) == 0),
            )
        )
    )
    if s.check() != z3.unsat:
        raise SynthesisError("Z3 failed to validate degree-2 triangular potential")

    exact = triangular_bound(n, step_cost)
    cert = CostCert(
        payload=Degree2TriangularPayload(n=n, step_cost=step_cost, scale=2, claimed_bound=exact),
        effects=effects,
        policy=policy,
    )
    chk = check_cert_python(cert)
    if not chk.accepted:
        raise SynthesisError(f"Degree-2 triangular cert rejected: {chk.reason}")
    return cert


def synthesize_two_phase(
    x0: int,
    limit_n: int,
    step_cost0: int,
    step_cost1: int,
    flip_cost: int = 0,
    *,
    reverse_flip_allowed: bool = False,
    effects: EffectFlags = PURE_EFFECTS,
    policy: EffectPolicy = STRICT_REALTIME_POLICY,
) -> CostCert:
    """Synthesize 2-phase piecewise-affine certificate with cross-phase monotonicity (`CC2b`)."""
    if limit_n < 1 or x0 < 0 or x0 > limit_n or step_cost0 < 1 or step_cost1 < 1:
        raise SynthesisError("Invalid 2-phase parameters")
    if reverse_flip_allowed:
        raise SynthesisError("Unbounded cyclic reverse phase flip rejected (BUG2)")

    phi1_flip = step_cost1 * limit_n
    phi0_flip = phi1_flip + flip_cost
    exact = two_phase_bound(x0, limit_n, step_cost0, step_cost1, flip_cost)
    cert = CostCert(
        payload=TwoPhasePayload(
            x0=x0,
            limit_n=limit_n,
            step_cost0=step_cost0,
            step_cost1=step_cost1,
            flip_cost=flip_cost,
            phi0_at_flip=phi0_flip,
            phi1_at_flip=phi1_flip,
            reverse_flip_allowed=False,
            phi1_at_rev_flip=0,
            phi0_at_rev_flip=0,
            claimed_bound=exact,
        ),
        effects=effects,
        policy=policy,
    )
    chk = check_cert_python(cert)
    if not chk.accepted:
        raise SynthesisError(f"2-phase cert rejected: {chk.reason}")
    return cert


def synthesize_halving_log(
    v0: int,
    divisor: int,
    step_cost: int,
    *,
    guard_min: int = 1,
    is_signed_shift: bool = False,
    initial_signed_val: int | None = None,
    effects: EffectFlags = PURE_EFFECTS,
    policy: EffectPolicy = STRICT_REALTIME_POLICY,
) -> CostCert:
    """Synthesize pure-integer multiplicative-halving / logarithmic certificate (`CC3`)."""
    init_s = v0 if initial_signed_val is None else initial_signed_val
    if divisor < 2 or guard_min < 1 or (is_signed_shift and init_s < 0):
        raise SynthesisError("Halving loop violates strict positive/unsigned guard (BUG3)")
    exact = div_steps_int(divisor, v0) * step_cost
    cert = CostCert(
        payload=HalvingLogPayload(
            v0=v0,
            divisor=divisor,
            step_cost=step_cost,
            guard_min=guard_min,
            is_signed_shift=is_signed_shift,
            initial_signed_val=init_s,
            claimed_bound=exact,
        ),
        effects=effects,
        policy=policy,
    )
    chk = check_cert_python(cert)
    if not chk.accepted:
        raise SynthesisError(f"Halving cert rejected: {chk.reason}")
    return cert


def synthesize_corefi_pipeline(
    node_wcets: list[int],
    channels: list[Channel],
    *,
    effects: EffectFlags = PURE_EFFECTS,
    policy: EffectPolicy = STRICT_REALTIME_POLICY,
) -> CostCert:
    """Compute topological ranks + exact tropical (max,+) critical-path latencies for CoreFi DAG (`CC5`)."""
    num_nodes = len(node_wcets)
    if num_nodes < 1:
        raise SynthesisError("CoreFi pipeline must have >= 1 node")
    for ch in channels:
        if ch.src >= num_nodes or ch.dst >= num_nodes:
            raise SynthesisError(f"Channel ({ch.src}->{ch.dst}) out of node range 0..{num_nodes - 1}")
        if ch.capacity < 1:
            raise SynthesisError(f"Channel ({ch.src}->{ch.dst}) capacity must be >= 1")

    adj: list[list[Channel]] = [[] for _ in range(num_nodes)]
    indeg = [0] * num_nodes
    for ch in channels:
        adj[ch.src].append(ch)
        indeg[ch.dst] += 1

    # Kahn topological sort -> strict DAG ranks
    q: deque[int] = deque(u for u in range(num_nodes) if indeg[u] == 0)
    topo: list[int] = []
    while q:
        u = q.popleft()
        topo.append(u)
        for ch in adj[u]:
            indeg[ch.dst] -= 1
            if indeg[ch.dst] == 0:
                q.append(ch.dst)

    if len(topo) != num_nodes:
        raise SynthesisError("CoreFi channel graph contains a cycle (BUG5 deadlock rejected)")

    ranks = [0] * num_nodes
    for rank_val, u in enumerate(topo):
        ranks[u] = rank_val

    # Tropical (max, +) exact DP in topological order
    latencies = list(node_wcets)
    for u in topo:
        for ch in adj[u]:
            cand = latencies[u] + ch.send_cost + node_wcets[ch.dst]
            if cand > latencies[ch.dst]:
                latencies[ch.dst] = cand

    e2e = max(latencies)
    cert = CostCert(
        payload=CoreFiPipelinePayload(
            num_nodes=num_nodes,
            node_wcets=tuple(node_wcets),
            channels=tuple(channels),
            ranks=tuple(ranks),
            latencies=tuple(latencies),
            claimed_bound=e2e,
        ),
        effects=effects,
        policy=policy,
    )
    chk = check_cert_python(cert)
    if not chk.accepted:
        raise SynthesisError(f"CoreFi cert rejected: {chk.reason}")
    return cert


def synthesize_loop_ir(
    loop: LoopSpecIR,
    *,
    effects: EffectFlags = PURE_EFFECTS,
    policy: EffectPolicy = STRICT_REALTIME_POLICY,
) -> CostCert:
    """Dispatch synthesis for a single extracted `LoopSpecIR`."""
    p: dict[str, Any] = loop.params
    if loop.kind == "overshoot_affine":
        return synthesize_overshoot_affine(
            i0=int(p.get("i0", 0)),
            n=int(p["n"]),
            stride=int(p.get("stride", 1)),
            step_cost=int(p.get("step_cost", 1)),
            bitwidth=int(p.get("bitwidth", 64)),
            is_signed=bool(p.get("is_signed", False)),
            early_break_possible=bool(p.get("early_break_possible", False)),
            break_potential=int(p.get("break_potential", 0)),
            break_exit_cost=int(p.get("break_exit_cost", 0)),
            effects=effects,
            policy=policy,
        )
    if loop.kind == "degree2_triangular":
        return synthesize_degree2_triangular(
            n=int(p["n"]),
            step_cost=int(p.get("step_cost", 1)),
            effects=effects,
            policy=policy,
        )
    if loop.kind == "two_phase":
        return synthesize_two_phase(
            x0=int(p.get("x0", 0)),
            limit_n=int(p["limit_n"]),
            step_cost0=int(p.get("step_cost0", 1)),
            step_cost1=int(p.get("step_cost1", 1)),
            flip_cost=int(p.get("flip_cost", 0)),
            reverse_flip_allowed=bool(p.get("reverse_flip_allowed", False)),
            effects=effects,
            policy=policy,
        )
    if loop.kind == "halving_log":
        return synthesize_halving_log(
            v0=int(p["v0"]),
            divisor=int(p.get("divisor", 2)),
            step_cost=int(p.get("step_cost", 1)),
            guard_min=int(p.get("guard_min", 1)),
            is_signed_shift=bool(p.get("is_signed_shift", False)),
            initial_signed_val=p.get("initial_signed_val"),
            effects=effects,
            policy=policy,
        )
    if loop.kind == "straight_line":
        ops = max(1, int(p.get("ops", 1)))
        return synthesize_farkas_linear(
            rows=[[1]],
            rhs=[ops],
            objective=[1],
            effects=effects,
            policy=policy,
        )
    raise SynthesisError(f"Unsupported loop IR kind: {loop.kind!r}")


def synthesize_function_ir(
    func_ir: FunctionIR,
    *,
    policy: EffectPolicy = STRICT_REALTIME_POLICY,
    callee_bounds: dict[str, int] | None = None,
) -> tuple[CostCert, list[CostCert], int]:
    """Synthesize certificates for every loop in `func_ir` and compose tropical `(max, +)` total WCET.

    Returns `(primary_cert, per_loop_certs, total_wcet_bound)`.
    """
    callee_bounds = callee_bounds or {}
    loop_certs: list[CostCert] = []
    total_bound = func_ir.base_ops

    if not func_ir.loops:
        # Straight-line function: certify via pure-integer Farkas linear certificate
        call_cost = sum(callee_bounds.get(c, 0) for c in func_ir.callees)
        total_bound = max(1, func_ir.base_ops + call_cost)
        cert = synthesize_farkas_linear(
            rows=[[1]],
            rhs=[total_bound],
            objective=[1],
            effects=func_ir.effects,
            policy=policy,
        )
        return cert, [cert], total_bound

    for loop in func_ir.loops:
        c = synthesize_loop_ir(loop, effects=func_ir.effects, policy=policy)
        chk = check_cert_python(c)
        if not chk.accepted:
            raise SynthesisError(f"Loop cert failed verification in {func_ir.name}: {chk.reason}")
        loop_certs.append(c)
        total_bound += chk.computed_bound

    for callee in func_ir.callees:
        if callee in callee_bounds:
            total_bound += callee_bounds[callee]

    # Single-loop functions return the native loop certificate directly; multi-loop functions
    # compose via CoreFi sequential DAG pipeline certificate (exact tropical +).
    if len(loop_certs) == 1 and func_ir.base_ops == 0 and not func_ir.callees:
        return loop_certs[0], loop_certs, total_bound

    if len(loop_certs) == 1 and func_ir.base_ops >= 0 and not func_ir.callees:
        # Keep the primary loop cert while reporting exact total_bound = base_ops + loop_bound
        return loop_certs[0], loop_certs, total_bound

    # Multi-loop or call-composing function: certify sequential composition as a CoreFi linear chain DAG
    stage_wcets = [check_cert_python(c).computed_bound for c in loop_certs]
    if func_ir.base_ops > 0:
        stage_wcets.insert(0, func_ir.base_ops)
    for callee in func_ir.callees:
        if callee in callee_bounds and callee_bounds[callee] > 0:
            stage_wcets.append(callee_bounds[callee])
    channels = [
        Channel(src=idx, dst=idx + 1, capacity=1, send_cost=0)
        for idx in range(len(stage_wcets) - 1)
    ]
    composed = synthesize_corefi_pipeline(
        node_wcets=stage_wcets,
        channels=channels,
        effects=func_ir.effects,
        policy=policy,
    )
    return composed, loop_certs, total_bound
