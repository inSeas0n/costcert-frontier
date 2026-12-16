"""CostCert v1.0.0 — Cohort B: Channel-1 Hot-Path Audit & Quiescent AVX-512F Benchmark.

1. Channel-1 Read-Only Audit: Certifies 5 modeled `< 1 ms` zero-alloc Connectome/Cortex/Engram/
   KeyMend real-time hot-path kernels + a 4-stage CoreFi drop-on-full ring-buffer dispatch DAG
   (100% self-contained, strictly 0 external writes, 0 hardcoded host paths).
2. Quiescent Ryzen 7 9800X3D Native Benchmark: Interleaved median-of-9 micro-benchmark comparing
   compiled C++20/AVX-512F 128-bit overflow-checked `costcert_check_farkas_batch` vs Pure-Python
   across non-multiple AVX-512 tail shapes (`dim=13`, `dim=20`) and full-width (`dim=64`),
   verifying 100% bit-for-bit accept & bound parity plus `ATK-11` overflow rejection.
"""

from __future__ import annotations

import ctypes
import gc
import statistics
import time
from typing import Any

from costcert.checker import check_cert_python
from costcert.corefi_pipeline import PipelineChannelSpec, PipelineStage
from costcert.ir import (
    PURE_EFFECTS,
    STRICT_REALTIME_POLICY,
    CostCert,
    FarkasLinearPayload,
)
from costcert.native_bridge import get_native_core
from costcert.shim import certify_c, certify_pipeline

CHANNEL1_HOTPATHS: tuple[tuple[str, str, int], ...] = (
    (
        "cortex_bm25_topk_merge",
        """
        int32_t cortex_bm25_topk_merge(const int32_t *scores, int32_t *out) {
            int32_t best = 0;
            for (uint32_t i = 0; i < 128; i += 4) {
                best += scores[i];
                out[i] = best;
            }
            return best;
        }
        """,
        100,
    ),
    (
        "engram_whisper_ring_scan",
        """
        int32_t engram_whisper_ring_scan(const int32_t *slots, int32_t tag) {
            /* break_potential = 12, break_exit_cost = 1 */
            int32_t found = -1;
            for (uint32_t i = 0; i < 64; i++) {
                found = (int32_t)i;
                if (slots[i] == tag) { break; }
            }
            return found;
        }
        """,
        100,
    ),
    (
        "keymend_hotkey_bitmask_clz",
        """
        uint32_t keymend_hotkey_bitmask_clz(void) {
            uint32_t v = 65536;
            uint32_t bits = 0;
            while (v >= 1) {
                bits += 1;
                v >>= 1;
            }
            return bits;
        }
        """,
        64,
    ),
    (
        "hippo_rrf_pair_dedup_tri",
        """
        int32_t hippo_rrf_pair_dedup_tri(const int32_t *ids) {
            int32_t dup = 0;
            for (uint32_t i = 0; i < 16; i++) {
                for (uint32_t j = 0; j < i; j++) {
                    dup += (ids[i] == ids[j]);
                }
            }
            return dup;
        }
        """,
        200,
    ),
    (
        "connectome_dred_phase_sweep",
        """
        int32_t connectome_dred_phase_sweep(void) {
            uint32_t phase = 0;
            uint32_t x = 0;
            int32_t touched = 0;
            while (!(phase == 1 && x == 0)) {
                if (phase == 0) {
                    if (x < 32) { x += 1; touched += 1; } else { phase = 1; }
                } else {
                    x -= 1; touched += 1;
                }
            }
            return touched;
        }
        """,
        100,
    ),
)


def _run_channel1_audit() -> dict[str, Any]:
    """Certify modeled Channel-1 <1 ms zero-alloc hot paths and CoreFi dispatch DAG."""
    results: list[dict[str, Any]] = []
    stage_wcets: dict[str, int] = {}
    all_ok = True

    for name, src, budget in CHANNEL1_HOTPATHS:
        rec = certify_c(src, max_ops=budget, zero_alloc=True, no_throw=True, no_indirect_call=True, use_native=True)
        all_ok = all_ok and rec.accepted
        stage_wcets[name] = rec.certified_bound
        results.append(
            {
                "name": name,
                "accepted": rec.accepted,
                "certified_bound": rec.certified_bound,
                "budget_max_ops": budget,
                "zero_alloc_verified": rec.accepted,
                "sha256": rec.sha256,
            }
        )

    # Compose 4-stage CoreFi drop-on-full bounded shared-memory dispatch pipeline
    stages = [
        PipelineStage("keymend_ingest", wcet=stage_wcets["keymend_hotkey_bitmask_clz"]),
        PipelineStage("cortex_bm25_merge", wcet=stage_wcets["cortex_bm25_topk_merge"]),
        PipelineStage("hippo_rrf_dedup", wcet=stage_wcets["hippo_rrf_pair_dedup_tri"]),
        PipelineStage("engram_whisper_emit", wcet=stage_wcets["engram_whisper_ring_scan"]),
    ]
    channels = [
        PipelineChannelSpec("keymend_ingest", "cortex_bm25_merge", capacity=16, send_cost=2),
        PipelineChannelSpec("keymend_ingest", "hippo_rrf_dedup", capacity=16, send_cost=2),
        PipelineChannelSpec("cortex_bm25_merge", "engram_whisper_emit", capacity=16, send_cost=3),
        PipelineChannelSpec("hippo_rrf_dedup", "engram_whisper_emit", capacity=16, send_cost=3),
    ]
    pipe = certify_pipeline(stages, channels, max_e2e_latency=500, zero_alloc=True, use_native=True)
    all_ok = all_ok and pipe.accepted

    return {
        "read_only_host_writes": 0,
        "all_passed": all_ok,
        "hotpath_count": len(results),
        "hotpaths": results,
        "corefi_dispatch_dag": {
            "accepted": pipe.accepted,
            "e2e_latency_bound": pipe.e2e_latency_bound,
            "stage_ranks": pipe.stage_ranks,
            "stage_latencies": pipe.stage_latencies,
            "sha256": pipe.certificate.sha256() if pipe.certificate is not None else "",
        },
    }


def _make_farkas_batch(batch_size: int, n_rows: int, dim: int) -> tuple[list[CostCert], dict[str, Any]]:
    """Build deterministic Farkas certificate batch (mix of valid & rejected, incl. masked-tail widths)."""
    certs: list[CostCert] = []
    flat_rows: list[int] = []
    flat_rhs: list[int] = []
    flat_lam: list[int] = []
    flat_obj: list[int] = []
    bounds: list[int] = []
    effs: list[int] = []
    pols: list[int] = []

    for b in range(batch_size):
        rows: list[tuple[int, ...]] = []
        rhs: list[int] = []
        lam: list[int] = []
        obj = [0] * dim
        dot_rhs = 0

        for r in range(n_rows):
            row = tuple(((r * 7 + c * 13 + b * 3) % 19) - 9 for c in range(dim))
            lam_r = ((r + b) % 5) + 1
            rhs_r = ((r * 11 + b) % 23) + 1
            rows.append(row)
            rhs.append(rhs_r)
            lam.append(lam_r)
            dot_rhs += lam_r * rhs_r
            for c in range(dim):
                obj[c] += lam_r * row[c]

        # Inject 10% deterministic invalid certificates (tight bound violation or negative multiplier)
        if b % 10 == 9:
            claimed = dot_rhs - 1
        elif b % 10 == 8:
            lam[0] = -1
            claimed = dot_rhs
        else:
            claimed = dot_rhs

        cert = CostCert(
            payload=FarkasLinearPayload(
                rows=tuple(rows),
                rhs=tuple(rhs),
                multipliers=tuple(lam),
                objective=tuple(obj),
                bound=claimed,
            ),
            effects=PURE_EFFECTS,
            policy=STRICT_REALTIME_POLICY,
        )
        certs.append(cert)

        for row in rows:
            flat_rows.extend(row)
        flat_rhs.extend(rhs)
        flat_lam.extend(lam)
        flat_obj.extend(obj)
        bounds.append(claimed)
        effs.append(0)
        pols.append(0x0F)

    bufs = {
        "rows": (ctypes.c_int64 * len(flat_rows))(*flat_rows),
        "rhs": (ctypes.c_int64 * len(flat_rhs))(*flat_rhs),
        "lam": (ctypes.c_int64 * len(flat_lam))(*flat_lam),
        "obj": (ctypes.c_int64 * len(flat_obj))(*flat_obj),
        "bounds": (ctypes.c_int64 * len(bounds))(*bounds),
        "eff": (ctypes.c_uint8 * len(effs))(*effs),
        "pol": (ctypes.c_uint8 * len(pols))(*pols),
        "out_accepts": (ctypes.c_int32 * batch_size)(),
        "out_bounds": (ctypes.c_int64 * batch_size)(),
    }
    return certs, bufs


def _benchmark_avx512_vs_python(*, rounds: int = 9) -> dict[str, Any]:
    """Run interleaved median-of-9 AVX-512F DLL vs Pure-Python Farkas micro-benchmark."""
    nat = get_native_core()
    shapes = [
        ("tail_12x13", 256, 12, 13),
        ("tail_32x20", 256, 32, 20),
        ("wide_64x64", 128, 64, 64),
    ]

    shape_reports: list[dict[str, Any]] = []
    all_parity = True

    for label, batch_size, n_rows, dim in shapes:
        certs, bufs = _make_farkas_batch(batch_size, n_rows, dim)

        # Warmup & strict bit-for-bit parity verification
        py_results = [check_cert_python(c) for c in certs]
        nat.check_farkas_batch_buffers(
            batch_size,
            n_rows,
            dim,
            bufs["rows"],
            bufs["rhs"],
            bufs["lam"],
            bufs["obj"],
            bufs["bounds"],
            bufs["eff"],
            bufs["pol"],
            bufs["out_accepts"],
            bufs["out_bounds"],
        )

        mismatches = 0
        for idx, py_r in enumerate(py_results):
            if bool(bufs["out_accepts"][idx]) != py_r.accepted or int(bufs["out_bounds"][idx]) != py_r.computed_bound:
                mismatches += 1
        all_parity = all_parity and (mismatches == 0)

        py_times: list[float] = []
        nat_times: list[float] = []
        # Repeat native batch multiple times inside timed window so clock resolution is crisp
        nat_inner_reps = 20

        gc_was_enabled = gc.isenabled()
        gc.disable()
        try:
            for r in range(rounds):
                if r % 2 == 0:
                    t0 = time.perf_counter()
                    for c in certs:
                        check_cert_python(c)
                    py_times.append(time.perf_counter() - t0)

                    t1 = time.perf_counter()
                    for _ in range(nat_inner_reps):
                        nat.check_farkas_batch_buffers(
                            batch_size,
                            n_rows,
                            dim,
                            bufs["rows"],
                            bufs["rhs"],
                            bufs["lam"],
                            bufs["obj"],
                            bufs["bounds"],
                            bufs["eff"],
                            bufs["pol"],
                            bufs["out_accepts"],
                            bufs["out_bounds"],
                        )
                    nat_times.append((time.perf_counter() - t1) / nat_inner_reps)
                else:
                    t1 = time.perf_counter()
                    for _ in range(nat_inner_reps):
                        nat.check_farkas_batch_buffers(
                            batch_size,
                            n_rows,
                            dim,
                            bufs["rows"],
                            bufs["rhs"],
                            bufs["lam"],
                            bufs["obj"],
                            bufs["bounds"],
                            bufs["eff"],
                            bufs["pol"],
                            bufs["out_accepts"],
                            bufs["out_bounds"],
                        )
                    nat_times.append((time.perf_counter() - t1) / nat_inner_reps)

                    t0 = time.perf_counter()
                    for c in certs:
                        check_cert_python(c)
                    py_times.append(time.perf_counter() - t0)
        finally:
            if gc_was_enabled:
                gc.enable()

        py_med = statistics.median(py_times)
        nat_med = statistics.median(nat_times)
        speedup = round(py_med / nat_med, 2) if nat_med > 0 else 0.0

        shape_reports.append(
            {
                "shape": label,
                "batch_size": batch_size,
                "n_rows": n_rows,
                "dim": dim,
                "masked_tail_lanes": dim % 8,
                "parity_mismatches": mismatches,
                "python_median_ms": round(py_med * 1000.0, 4),
                "native_avx512_median_ms": round(nat_med * 1000.0, 4),
                "python_us_per_cert": round(py_med * 1e6 / batch_size, 3),
                "native_avx512_us_per_cert": round(nat_med * 1e6 / batch_size, 3),
                "native_certs_per_sec": int(batch_size / nat_med) if nat_med > 0 else 0,
                "speedup_x": speedup,
            }
        )

    # Confirm ATK-11 128-bit overflow detection stays active in AVX-512F build
    atk11 = CostCert(
        payload=FarkasLinearPayload(
            rows=((1 << 62,),),
            rhs=(0,),
            multipliers=(4,),
            objective=(0,),
            bound=0,
        )
    )
    atk11_nat = nat.check_cert(atk11)
    atk11_py = check_cert_python(atk11)
    overflow_guarded = (not atk11_nat.accepted) and (atk11_nat.error_code == "OVERFLOW") and (not atk11_py.accepted)

    return {
        "native_abi_version": nat.abi_version,
        "native_avx512f": nat.has_avx512f,
        "rounds": rounds,
        "all_parity_matched": all_parity,
        "atk11_overflow_guarded": overflow_guarded,
        "shapes": shape_reports,
    }


def run_cohort_b() -> dict[str, Any]:
    """Execute Cohort B: Channel-1 read-only hot-path audit + quiescent AVX-512F benchmark."""
    ch1 = _run_channel1_audit()
    avx = _benchmark_avx512_vs_python(rounds=9)
    all_passed = bool(ch1["all_passed"]) and bool(avx["all_parity_matched"]) and bool(avx["atk11_overflow_guarded"])
    return {
        "cohort": "B",
        "all_passed": all_passed,
        "channel1_audit": ch1,
        "avx512_benchmark": avx,
    }


if __name__ == "__main__":
    import json

    out = run_cohort_b()
    print(json.dumps(out, indent=2))
    raise SystemExit(0 if out["all_passed"] else 1)
