"""CostCert v1.0.0 — 4-Way Semantic-Fidelity Verifier.

Verifies bit-for-bit agreement across all 4 independent execution/proof arms:
  1. Pure-Init Lean 4.37.0 kernel-exported oracle (`artifacts/golden_vectors.json` + `.sha256`)
  2. Compiled C++20/AVX-512F 128-bit overflow-checked DLL (`artifacts/build/costcert_core.dll`)
  3. Zero-TCB Pure-Python integer checker mirror (`src/costcert/checker.py`)
  4. Live Instrumented Step Counter (`execute_loop_ir_instrumented` / `simulate_corefi_pipeline_instrumented`)
"""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
from typing import Any

from costcert.checker import check_cert_python
from costcert.corefi_pipeline import simulate_corefi_pipeline_instrumented
from costcert.frontend_c import execute_loop_ir_instrumented
from costcert.ir import (
    CoreFiPipelinePayload,
    CostCert,
    Degree2TriangularPayload,
    FarkasLinearPayload,
    HalvingLogPayload,
    LoopSpecIR,
    OvershootAffinePayload,
    TwoPhasePayload,
)
from costcert.native_bridge import REPO_ROOT, NativeCostCertCore, get_native_core

DEFAULT_GOLDEN_JSON = REPO_ROOT / "artifacts" / "golden_vectors.json"
DEFAULT_GOLDEN_SHA256 = REPO_ROOT / "artifacts" / "golden_vectors.sha256"


def verify_golden_sha256(
    json_path: Path = DEFAULT_GOLDEN_JSON,
    sha_path: Path = DEFAULT_GOLDEN_SHA256,
    *,
    native: NativeCostCertCore | None = None,
) -> dict[str, Any]:
    """Verify canonical SHA-256 parity across Lean `.sha256`, Python hashlib, and C++20 DLL."""
    raw = json_path.read_bytes()
    expected = sha_path.read_text(encoding="utf-8").strip().split()[0].lower()
    py_hash = hashlib.sha256(raw).hexdigest().lower()
    nat = native or get_native_core()
    nat_hash = nat.sha256(raw).lower()
    matched = (expected == py_hash) and (py_hash == nat_hash)
    return {
        "matched": matched,
        "lean_sha256": expected,
        "python_sha256": py_hash,
        "native_sha256": nat_hash,
        "byte_length": len(raw),
    }


def _evaluate_farkas_live(p: FarkasLinearPayload) -> dict[str, Any]:
    """Construct a concrete feasible integer state x satisfying A x <= b and observe obj . x."""
    dim = len(p.objective)
    # Extract axis-aligned bounds if present
    ub: list[int | None] = [None] * dim
    lb: list[int | None] = [None] * dim
    for row, rhs in zip(p.rows, p.rhs, strict=True):
        nz = [(j, c) for j, c in enumerate(row) if c != 0]
        if len(nz) == 1:
            j, c = nz[0]
            if c == 1:
                cur_ub = ub[j]
                ub[j] = rhs if cur_ub is None else min(cur_ub, rhs)
            elif c == -1:
                lb_cand = -rhs
                cur_lb = lb[j]
                lb[j] = lb_cand if cur_lb is None else max(cur_lb, lb_cand)

    x: list[int] = []
    for j in range(dim):
        u_j = ub[j]
        l_j = lb[j]
        if p.objective[j] > 0:
            val = u_j if u_j is not None else (l_j if l_j is not None else 0)
        elif p.objective[j] < 0:
            val = l_j if l_j is not None else ((u_j - 100) if u_j is not None else -100)
        else:
            val = l_j if l_j is not None else (u_j if u_j is not None else 0)
        x.append(val)

    feasible = all(
        sum(a * xv for a, xv in zip(row, x, strict=True)) <= rhs
        for row, rhs in zip(p.rows, p.rhs, strict=True)
    )
    obs = sum(c * xv for c, xv in zip(p.objective, x, strict=True))
    return {
        "terminated": feasible,
        "feasible_witness": x,
        "observed_cost": obs,
        "witness_exceeds_claimed": feasible and obs > p.bound,
    }


def _execute_golden_vector_instrumented(cert: CostCert) -> dict[str, Any]:
    """Run the 4th arm (Live Instrumented Step Counter) on a golden vector payload."""
    p = cert.payload
    if isinstance(p, FarkasLinearPayload):
        return _evaluate_farkas_live(p)

    if isinstance(p, OvershootAffinePayload):
        # For large 32-bit wraparound/overflow witnesses, probe near the upper boundary directly
        # so wraparound is observed in microseconds without billions of iterations.
        if p.bitwidth == 32 and p.n > 100_000:
            if not p.is_signed and p.n + p.stride > (1 << 32) - 1:
                probe_i0 = p.n - 1
                res = execute_loop_ir_instrumented(
                    LoopSpecIR(
                        "overshoot_affine",
                        {
                            "i0": probe_i0,
                            "n": p.n,
                            "stride": p.stride,
                            "step_cost": p.step_cost,
                            "bitwidth": 32,
                            "is_signed": False,
                        },
                    ),
                    fuel=2000,
                )
                res["wraparound_probe"] = True
                return res
            return {
                "terminated": False,
                "observed_cost": 0,
                "reason": "SIGNED_INT32_NO_WRAP_VIOLATED",
            }

        full = execute_loop_ir_instrumented(
            LoopSpecIR(
                "overshoot_affine",
                {
                    "i0": p.i0,
                    "n": p.n,
                    "stride": p.stride,
                    "step_cost": p.step_cost,
                    "bitwidth": p.bitwidth,
                    "is_signed": p.is_signed,
                    "break_exit_cost": p.break_exit_cost,
                },
            ),
            fuel=50_000,
        )
        if p.early_break_possible:
            brk = execute_loop_ir_instrumented(
                LoopSpecIR(
                    "overshoot_affine",
                    {
                        "i0": p.i0,
                        "n": p.n,
                        "stride": p.stride,
                        "step_cost": p.step_cost,
                        "bitwidth": p.bitwidth,
                        "is_signed": p.is_signed,
                        "break_exit_cost": p.break_exit_cost,
                    },
                ),
                fuel=50_000,
                trigger_break_at=min(5, max(0, full["iters"] - 1)),
            )
            full["early_break_observed_cost"] = brk["observed_cost"]
            full["observed_cost"] = max(int(full["observed_cost"]), int(brk["observed_cost"]))
        return full

    if isinstance(p, Degree2TriangularPayload):
        return execute_loop_ir_instrumented(
            LoopSpecIR("degree2_triangular", {"n": p.n, "step_cost": p.step_cost}),
            fuel=50_000,
        )

    if isinstance(p, TwoPhasePayload):
        return execute_loop_ir_instrumented(
            LoopSpecIR(
                "two_phase",
                {
                    "x0": p.x0,
                    "limit_n": p.limit_n,
                    "step_cost0": p.step_cost0,
                    "step_cost1": p.step_cost1,
                    "flip_cost": p.flip_cost,
                    "reverse_flip_allowed": p.reverse_flip_allowed,
                },
            ),
            fuel=2000,
        )

    if isinstance(p, HalvingLogPayload):
        return execute_loop_ir_instrumented(
            LoopSpecIR(
                "halving_log",
                {
                    "v0": p.v0,
                    "divisor": p.divisor,
                    "step_cost": p.step_cost,
                    "guard_min": p.guard_min,
                    "is_signed_shift": p.is_signed_shift,
                    "initial_signed_val": p.initial_signed_val,
                },
            ),
            fuel=2000,
        )

    if isinstance(p, CoreFiPipelinePayload):
        # Detect cycle before simulating topological execution
        has_cycle = any(p.ranks[ch.src] >= p.ranks[ch.dst] for ch in p.channels)
        if has_cycle:
            return {
                "terminated": False,
                "observed_cost": 0,
                "blocking_waits": 0,
                "reason": "COREFI_CYCLE_DETECTED",
            }
        return simulate_corefi_pipeline_instrumented(p)

    return {"terminated": False, "observed_cost": 0, "reason": "UNKNOWN_PAYLOAD"}


def verify_golden_vectors_4way(
    json_path: Path = DEFAULT_GOLDEN_JSON,
    sha_path: Path = DEFAULT_GOLDEN_SHA256,
    *,
    native: NativeCostCertCore | None = None,
) -> dict[str, Any]:
    """Run full 4-way bit-for-bit semantic-fidelity verification over `golden_vectors.json`."""
    nat = native or get_native_core()
    sha_info = verify_golden_sha256(json_path, sha_path, native=nat)
    doc = json.loads(json_path.read_text(encoding="utf-8"))
    vectors: list[dict[str, Any]] = doc["vectors"]

    records: list[dict[str, Any]] = []
    mismatches: list[dict[str, Any]] = []
    accepted_count = 0
    rejected_count = 0

    for vec in vectors:
        vid = vec["id"]
        lean_accept = bool(vec["lean_accept"])
        lean_bound = int(vec["lean_computed_bound"])
        cert = CostCert.from_dict(
            {
                "effects": vec["effects"],
                "policy": vec["policy"],
                "payload": vec["payload"],
            }
        )
        py_res = check_cert_python(cert)
        nat_res = nat.check_cert(cert)
        live = _execute_golden_vector_instrumented(cert)

        accept_parity = (lean_accept == py_res.accepted) and (py_res.accepted == nat_res.accepted)
        bound_parity = (lean_bound == py_res.computed_bound) and (
            py_res.computed_bound == nat_res.computed_bound
        )
        digest_parity = py_res.digest_sha256 == nat_res.digest_sha256
        if lean_accept:
            accepted_count += 1
            live_sound = bool(live.get("terminated")) and int(live["observed_cost"]) <= lean_bound
        else:
            rejected_count += 1
            live_sound = True

        passed = accept_parity and bound_parity and digest_parity and live_sound
        rec = {
            "id": vid,
            "category": vec["category"],
            "lean_accept": lean_accept,
            "python_accept": py_res.accepted,
            "native_accept": nat_res.accepted,
            "lean_bound": lean_bound,
            "python_bound": py_res.computed_bound,
            "native_bound": nat_res.computed_bound,
            "observed_cost": live.get("observed_cost"),
            "live_terminated": live.get("terminated"),
            "digest_sha256": py_res.digest_sha256,
            "accept_parity": accept_parity,
            "bound_parity": bound_parity,
            "digest_parity": digest_parity,
            "live_sound": live_sound,
            "passed": passed,
        }
        records.append(rec)
        if not passed:
            mismatches.append(rec)

    all_passed = bool(sha_info["matched"]) and len(mismatches) == 0 and len(records) == len(vectors)
    return {
        "schema": doc.get("schema", ""),
        "lean_version": doc.get("lean_version", ""),
        "all_passed": all_passed,
        "vector_count": len(records),
        "accepted_count": accepted_count,
        "rejected_count": rejected_count,
        "mismatch_count": len(mismatches),
        "mismatches": mismatches,
        "sha256_parity": sha_info,
        "native_abi_version": nat.abi_version,
        "native_avx512f": nat.has_avx512f,
        "records": records,
    }
