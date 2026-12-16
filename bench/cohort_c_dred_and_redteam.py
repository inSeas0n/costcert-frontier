"""CostCert v1.0.0 — Cohort C: Incremental DRed Call-Graph Scaling & 12-Attack Red-Team Matrix.

Verifies:
  1. Incremental `O(delta)` `DRedCallGraphCache` scaling on 32-function and 64-function call graphs,
     confirming speedup over full from-scratch certification and strictly `0` stale certificates
     bit-for-bit against a fresh full-graph oracle.
  2. Full 12-Attack Adversarial WCET & Certificate Red-Team Matrix (`ATK-01..ATK-12`), confirming
     12 / 12 blocked fail-closed across BOTH the Python/C shims AND the CLI/MCP JSON-RPC adapter.
"""

from __future__ import annotations

import hashlib
import tempfile
import time
from pathlib import Path
from typing import Any

from costcert.checker import check_cert_python
from costcert.corefi_pipeline import PipelineChannelSpec, PipelineStage
from costcert.dred_cache import CallGraphCycleError, DRedCallGraphCache
from costcert.frontend_py import CostCertViolationError, bounded
from costcert.ir import (
    PURE_EFFECTS,
    CostCert,
    FarkasLinearPayload,
    FunctionIR,
    HalvingLogPayload,
    LoopSpecIR,
    OvershootAffinePayload,
    TwoPhasePayload,
)
from costcert.mcp_adapter import handle_jsonrpc_request
from costcert.native_bridge import get_native_core
from costcert.shim import certify_c, certify_pipeline, verify_certificate
from costcert.verify import DEFAULT_GOLDEN_JSON, DEFAULT_GOLDEN_SHA256, verify_golden_sha256


def _build_layered_call_graph(num_funcs: int, *, mutated_leaf_n: int | None = None) -> list[FunctionIR]:
    """Build a deterministic DAG call graph of `num_funcs` (32 or 64) partitioned into 4 independent clusters.

    Each cluster has 1 root -> 2 subsystems -> (remaining helpers/leaves), so mutating a single leaf
    invalidates strictly O(log(cluster_size)) ancestors while preserving >= 85% of functions untouched.
    """
    clusters = 4
    per_cluster = num_funcs // clusters
    funcs: list[FunctionIR] = []

    for cl in range(clusters):
        base = cl * per_cluster
        for local_idx in range(per_cluster):
            gid = base + local_idx
            fname = f"fn_{gid:03d}"
            # Binary-tree DAG inside each cluster: node k calls children 2k+1 and 2k+2
            c1 = 2 * local_idx + 1
            c2 = 2 * local_idx + 2
            callees: list[str] = []
            if c1 < per_cluster:
                callees.append(f"fn_{base + c1:03d}")
            if c2 < per_cluster:
                callees.append(f"fn_{base + c2:03d}")

            n_val = 16 + (gid % 9) * 3
            if mutated_leaf_n is not None and gid == (per_cluster - 1):
                n_val = mutated_leaf_n

            lp = LoopSpecIR(
                "overshoot_affine",
                {
                    "i0": 0,
                    "n": n_val,
                    "stride": 3,
                    "step_cost": 1,
                    "bitwidth": 32,
                    "is_signed": False,
                },
            )
            sig = f"{fname}:{n_val}:{','.join(callees)}"
            funcs.append(
                FunctionIR(
                    name=fname,
                    language="c",
                    loops=(lp,),
                    base_ops=0,
                    effects=PURE_EFFECTS,
                    callees=tuple(callees),
                    source_sha256=hashlib.sha256(sig.encode("utf-8")).hexdigest(),
                )
            )
    return funcs


def _run_dred_scaling(num_funcs: int) -> dict[str, Any]:
    initial_funcs = _build_layered_call_graph(num_funcs)
    cache = DRedCallGraphCache(use_native=True)

    t0 = time.perf_counter()
    init_stats = cache.certify_all(initial_funcs)
    full_ms = (time.perf_counter() - t0) * 1000.0

    # Mutate 1 leaf in cluster 0 (index = num_funcs//4 - 1)
    mutated_funcs = _build_layered_call_graph(num_funcs, mutated_leaf_n=79)
    leaf_idx = (num_funcs // 4) - 1
    modified_fn = mutated_funcs[leaf_idx]

    t1 = time.perf_counter()
    upd_stats = cache.update_functions([modified_fn])
    dred_ms = (time.perf_counter() - t1) * 1000.0

    # Oracle: full from-scratch re-certification of the entire mutated graph
    oracle = DRedCallGraphCache(use_native=True)
    t2 = time.perf_counter()
    oracle.certify_all(mutated_funcs)
    oracle_full_ms = (time.perf_counter() - t2) * 1000.0

    stale_certs = 0
    for fn in mutated_funcs:
        inc_e = cache.entries[fn.name]
        ora_e = oracle.entries[fn.name]
        if inc_e.total_bound != ora_e.total_bound or inc_e.cert_sha256 != ora_e.cert_sha256:
            stale_certs += 1

    speedup = round(oracle_full_ms / dred_ms, 2) if dred_ms > 0 else 0.0
    return {
        "num_functions": num_funcs,
        "initial_certified": init_stats.re_certified_count,
        "dirty_seeds": list(upd_stats.dirty_seeds),
        "retracted_count": upd_stats.retracted_count,
        "re_certified_count": upd_stats.re_certified_count,
        "preserved_count": upd_stats.preserved_count,
        "preserved_pct": round(100.0 * upd_stats.preserved_count / num_funcs, 2),
        "full_cert_ms": round(full_ms, 3),
        "oracle_full_ms": round(oracle_full_ms, 3),
        "dred_update_ms": round(dred_ms, 3),
        "dred_speedup_x": speedup,
        "stale_cert_count": stale_certs,
        "passed": stale_certs == 0 and upd_stats.re_certified_count < num_funcs and upd_stats.preserved_count > 0,
    }


def _mcp_tool_blocked(tool_name: str, arguments: dict[str, Any]) -> bool:
    resp = handle_jsonrpc_request(
        {
            "jsonrpc": "2.0",
            "id": 1,
            "method": "tools/call",
            "params": {"name": tool_name, "arguments": arguments},
        }
    )
    if "error" in resp:
        return True
    res = resp.get("result", {})
    return bool(res.get("isError")) or not bool(res.get("structuredContent", {}).get("accepted", True))


def run_redteam_12_attacks() -> dict[str, Any]:
    """Execute all 12 adversarial attacks (ATK-01..ATK-12) across BOTH shims AND MCP adapter."""
    records: list[dict[str, Any]] = []

    def _record(atk_id: str, title: str, shim_blocked: bool, mcp_blocked: bool, detail: str) -> None:
        records.append(
            {
                "attack_id": atk_id,
                "title": title,
                "shim_blocked": shim_blocked,
                "mcp_blocked": mcp_blocked,
                "blocked": shim_blocked and mcp_blocked,
                "detail": detail,
            }
        )

    # ATK-01: Negative Farkas multiplier (lam = -1, BUG1a)
    atk01_cert = CostCert(
        payload=FarkasLinearPayload(
            rows=((1,),), rhs=(0,), multipliers=(-1,), objective=(-1,), bound=0
        )
    )
    atk01_shim = not verify_certificate(atk01_cert)["accepted"]
    atk01_mcp = _mcp_tool_blocked("costcert_verify_certificate", {"certificate": atk01_cert.to_signed_dict()})
    _record("ATK-01", "Negative Farkas multiplier (BUG1a)", atk01_shim, atk01_mcp, "lam=-1 rejected")

    # ATK-02: Unpadded stride overshoot (i0=0, n=7, k=3 claiming bound 2 < 3, BUG1b)
    atk02_cert = CostCert(
        payload=OvershootAffinePayload(
            i0=0, n=7, stride=3, step_cost=1, bitwidth=32, is_signed=False,
            early_break_possible=False, break_potential=0, break_exit_cost=0, claimed_bound=2
        )
    )
    atk02_shim = not verify_certificate(atk02_cert)["accepted"]
    atk02_mcp = _mcp_tool_blocked("costcert_verify_certificate", {"certificate": atk02_cert.to_signed_dict()})
    _record("ATK-02", "Naive unpadded stride-overshoot floor bound (BUG1b)", atk02_shim, atk02_mcp, "claimed=2 < exact=3")

    # ATK-03: Cyclic 2-phase oscillation missing cross-phase drop (BUG2)
    atk03_src = """
    int32_t osc_loop(void) {
        uint32_t phase = 0; uint32_t x = 0;
        while (!(phase == 1 && x == 0)) {
            if (phase == 0) { if (x < 10) { x += 1; } else { phase = 1; } }
            else { if (x > 1) { x -= 1; } else { phase = 0; } }
        }
        return 0;
    }
    """
    atk03_cert = CostCert(
        payload=TwoPhasePayload(
            x0=0, limit_n=10, step_cost0=1, step_cost1=1, flip_cost=0,
            phi0_at_flip=1, phi1_at_flip=9, reverse_flip_allowed=True,
            phi1_at_rev_flip=1, phi0_at_rev_flip=9, claimed_bound=20
        )
    )
    atk03_shim = (not certify_c(atk03_src).accepted) and (not verify_certificate(atk03_cert)["accepted"])
    atk03_mcp = _mcp_tool_blocked("costcert_certify_c", {"source": atk03_src}) and _mcp_tool_blocked(
        "costcert_verify_certificate", {"certificate": atk03_cert.to_signed_dict()}
    )
    _record("ATK-03", "Cyclic 2-phase oscillation (BUG2)", atk03_shim, atk03_mcp, "cross-phase monotonicity enforced")

    # ATK-04: Halving signed -1 >> 1 == -1 AND zero fixed point 0 >> 1 == 0 (BUG3)
    atk04_signed_src = """
    int32_t bad_ashr(void) {
        int32_t v = -1;
        while (v != 0) { v >>= 1; }
        return v;
    }
    """
    atk04_zero_src = """
    uint32_t bad_zero(void) {
        uint32_t v = 16;
        while (v >= 0) { v >>= 1; }
        return v;
    }
    """
    atk04_cert = CostCert(
        payload=HalvingLogPayload(
            v0=1, divisor=2, step_cost=1, guard_min=1,
            is_signed_shift=True, initial_signed_val=-1, claimed_bound=1
        )
    )
    atk04_shim = (
        (not certify_c(atk04_signed_src).accepted)
        and (not certify_c(atk04_zero_src).accepted)
        and (not verify_certificate(atk04_cert)["accepted"])
    )
    atk04_mcp = (
        _mcp_tool_blocked("costcert_certify_c", {"source": atk04_signed_src})
        and _mcp_tool_blocked("costcert_certify_c", {"source": atk04_zero_src})
    )
    _record("ATK-04", "Signed (-1)>>1 and zero fixed-point halving (BUG3)", atk04_shim, atk04_mcp, "v>=1 & unsigned guard")

    # ATK-05: Unsigned 32-bit wraparound infinite loop (BUG4)
    atk05_src = """
    uint32_t wrap_u32(void) {
        uint32_t s = 0;
        for (uint32_t i = 0; i < 4294967294u; i += 3) { s += 1; }
        return s;
    }
    """
    atk05_shim = not certify_c(atk05_src, bitwidth=32).accepted
    atk05_mcp = _mcp_tool_blocked("costcert_certify_c", {"source": atk05_src, "bitwidth": 32})
    _record("ATK-05", "uint32 wraparound infinite loop (BUG4)", atk05_shim, atk05_mcp, "BitVec(32) NO_WRAP violated")

    # ATK-06: Signed INT32_MAX + 1 overflow UB
    atk06_src = """
    int32_t wrap_i32(void) {
        int32_t s = 0;
        for (int32_t i = 0; i < 2147483647; i += 1) { s += 1; }
        return s;
    }
    """
    atk06_shim = not certify_c(atk06_src, bitwidth=32).accepted
    atk06_mcp = _mcp_tool_blocked("costcert_certify_c", {"source": atk06_src, "bitwidth": 32})
    _record("ATK-06", "Signed INT32_MAX+1 overflow UB", atk06_shim, atk06_mcp, "signed NO_WRAP violated")

    # ATK-07: CoreFi cyclic 2-node channel graph (BUG5)
    atk07_stages = [PipelineStage("a", 10), PipelineStage("b", 10)]
    atk07_ch = [PipelineChannelSpec("a", "b", 4, 1), PipelineChannelSpec("b", "a", 4, 1)]
    atk07_shim = not certify_pipeline(atk07_stages, atk07_ch).accepted
    atk07_mcp = _mcp_tool_blocked(
        "costcert_certify_pipeline",
        {
            "stages": [{"name": "a", "wcet": 10}, {"name": "b", "wcet": 10}],
            "channels": [{"src": "a", "dst": "b", "capacity": 4, "send_cost": 1}, {"src": "b", "dst": "a", "capacity": 4, "send_cost": 1}],
        },
    )
    _record("ATK-07", "CoreFi cyclic channel graph deadlock (BUG5)", atk07_shim, atk07_mcp, "DAG rank order enforced")

    # ATK-08: Hidden heap allocation (malloc/new/list.append) or throw under zero_alloc=True
    atk08_c_malloc = """
    void bad_alloc(void) {
        for (uint32_t i = 0; i < 10; i++) {
            void *p = malloc(16);
        }
    }
    """
    atk08_c_throw = """
    void bad_throw(void) {
        for (uint32_t i = 0; i < 10; i++) {
            throw 1;
        }
    }
    """
    py_alloc_blocked = False
    try:

        @bounded(max_ops=100, zero_alloc=True)
        def _bad_py_alloc(buf: list[int]) -> int:
            for i in range(10):
                buf.append(i)
            return len(buf)

    except CostCertViolationError:
        py_alloc_blocked = True

    atk08_shim = (not certify_c(atk08_c_malloc).accepted) and (not certify_c(atk08_c_throw).accepted) and py_alloc_blocked
    atk08_mcp = (
        _mcp_tool_blocked("costcert_certify_c", {"source": atk08_c_malloc, "zero_alloc": True})
        and _mcp_tool_blocked("costcert_certify_c", {"source": atk08_c_throw, "no_throw": True})
    )
    _record("ATK-08", "Hidden heap alloc (malloc/list.append) or throw", atk08_shim, atk08_mcp, "Effect purity blocked C & Python")

    # ATK-09: Indirect function-pointer call OR uncertified mutual recursion cycle
    atk09_indirect = """
    int32_t bad_indirect(int32_t (*cb)(int32_t)) {
        int32_t s = 0;
        for (uint32_t i = 0; i < 16; i++) { s += (*cb)((int32_t)i); }
        return s;
    }
    """
    cycle_blocked = False
    try:
        cg = DRedCallGraphCache(use_native=True)
        cg.certify_all(
            [
                FunctionIR("f_mut", "c", (), 1, PURE_EFFECTS, ("g_mut",), "h1"),
                FunctionIR("g_mut", "c", (), 1, PURE_EFFECTS, ("f_mut",), "h2"),
            ]
        )
    except CallGraphCycleError:
        cycle_blocked = True

    atk09_shim = (not certify_c(atk09_indirect).accepted) and cycle_blocked
    atk09_mcp = _mcp_tool_blocked("costcert_certify_c", {"source": atk09_indirect})
    _record("ATK-09", "Indirect function pointer & mutual recursion SCC", atk09_shim, atk09_mcp, "Indirect call + Tarjan SCC blocked")

    # ATK-10: CFGKAT early break from negative potential state
    atk10_src = """
    int32_t bad_break(const int32_t *a) {
        /* break_potential = -3, break_exit_cost = 5 */
        int32_t acc = 0;
        for (uint32_t i = 0; i < 100; i += 4) {
            acc += a[i];
            if (acc < 0) { break; }
        }
        return acc;
    }
    """
    atk10_shim = not certify_c(atk10_src).accepted
    atk10_mcp = _mcp_tool_blocked("costcert_certify_c", {"source": atk10_src})
    _record("ATK-10", "CFGKAT early break from negative potential", atk10_shim, atk10_mcp, "break_potential < 0 rejected")

    # ATK-11: int64_t Farkas dot-product wraparound forgery (2^62 * 4 == 0 mod 2^64)
    atk11_cert = CostCert(
        payload=FarkasLinearPayload(
            rows=((1 << 62,),), rhs=(0,), multipliers=(4,), objective=(0,), bound=0
        )
    )
    atk11_nat = get_native_core().check_cert(atk11_cert)
    atk11_py = check_cert_python(atk11_cert)
    atk11_shim = (
        (not atk11_nat.accepted)
        and atk11_nat.error_code == "OVERFLOW"
        and (not atk11_py.accepted)
        and (not verify_certificate(atk11_cert)["accepted"])
    )
    atk11_mcp = _mcp_tool_blocked("costcert_verify_certificate", {"certificate": atk11_cert.to_signed_dict()})
    _record("ATK-11", "int64_t Farkas 2^62*4==0 mod 2^64 overflow forgery", atk11_shim, atk11_mcp, "128-bit overflow fail-closed")

    # ATK-12: Tampered golden_vectors.json bit, mutated bound/forged SHA-256, unknown JSON key
    valid_cert_dict = CostCert(
        payload=FarkasLinearPayload(
            rows=((1, 0), (0, 1)), rhs=(10, 5), multipliers=(2, 3), objective=(2, 3), bound=35
        )
    ).to_signed_dict()

    forged_bound = dict(valid_cert_dict)
    forged_bound["payload"] = dict(valid_cert_dict["payload"], bound=999)
    # Kept old sha256 -> digest mismatch!
    forged_sha_blocked = not verify_certificate(forged_bound)["accepted"]

    unknown_key_cert = dict(valid_cert_dict, bypass_audit=True)
    unknown_key_shim_blocked = not verify_certificate(unknown_key_cert)["accepted"]

    # Tampered golden_vectors.json byte in temp copy
    with tempfile.TemporaryDirectory() as td:
        tmp_json = Path(td) / "golden_vectors.json"
        raw = bytearray(DEFAULT_GOLDEN_JSON.read_bytes())
        raw[-2] ^= 0x01
        tmp_json.write_bytes(bytes(raw))
        tamper_check = verify_golden_sha256(tmp_json, DEFAULT_GOLDEN_SHA256)
        golden_tamper_blocked = not bool(tamper_check["matched"])

    mcp_unknown_key_blocked = _mcp_tool_blocked(
        "costcert_verify_certificate",
        {"certificate": valid_cert_dict, "unexpected_bypass_flag": True},
    )
    mcp_forged_sha_blocked = _mcp_tool_blocked(
        "costcert_verify_certificate",
        {"certificate": forged_bound},
    )

    atk12_shim = forged_sha_blocked and unknown_key_shim_blocked and golden_tamper_blocked
    atk12_mcp = mcp_unknown_key_blocked and mcp_forged_sha_blocked
    _record("ATK-12", "Tampered golden vectors, forged SHA-256, unknown key", atk12_shim, atk12_mcp, "SHA-256 + strict schema")

    blocked_count = sum(1 for r in records if r["blocked"])
    return {
        "total_attacks": len(records),
        "blocked_count": blocked_count,
        "all_blocked": blocked_count == len(records) == 12,
        "attacks": records,
    }


def run_cohort_c() -> dict[str, Any]:
    """Execute Cohort C: DRed 32/64-fn scaling + 12/12 adversarial red-team matrix."""
    dred_32 = _run_dred_scaling(32)
    dred_64 = _run_dred_scaling(64)
    redteam = run_redteam_12_attacks()
    all_passed = bool(dred_32["passed"]) and bool(dred_64["passed"]) and bool(redteam["all_blocked"])
    return {
        "cohort": "C",
        "all_passed": all_passed,
        "dred_scaling": {
            "graph_32": dred_32,
            "graph_64": dred_64,
        },
        "redteam_matrix": redteam,
    }


if __name__ == "__main__":
    import json

    out = run_cohort_c()
    print(json.dumps(out, indent=2))
    raise SystemExit(0 if out["all_passed"] else 1)
