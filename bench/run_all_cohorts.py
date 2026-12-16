"""CostCert v1.0.0 — Unified Reproducible 3-Cohort Runner (`artifacts/phase1_report.json`).

Enforces strict 0 B GPU isolation (`CUDA_VISIBLE_DEVICES=-1`, Ollama `size_vram == 0`),
runs Cohort A (4-way parity + 24 TACLeBench/CMSIS-DSP/TermComp kernels), Cohort B (Channel-1
read-only audit + quiescent AVX-512F benchmark), and Cohort C (DRed 32/64-fn scaling +
12/12 adversarial red-team suite), and writes `artifacts/phase1_report.json`.
"""

from __future__ import annotations

import json
import os
import platform
import sys
import urllib.error
import urllib.request
from datetime import UTC, datetime
from pathlib import Path
from typing import Any

# Ensure repo root is importable when invoked as `uv run python bench/run_all_cohorts.py`
REPO_ROOT = Path(__file__).resolve().parents[1]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from bench.cohort_a_tacle_cmsis_parity import run_cohort_a  # noqa: E402
from bench.cohort_b_channel1_avx512 import run_cohort_b  # noqa: E402
from bench.cohort_c_dred_and_redteam import run_cohort_c  # noqa: E402

REPORT_PATH = REPO_ROOT / "artifacts" / "phase1_report.json"


def check_ollama_zero_vram() -> dict[str, Any]:
    """Confirm local Ollama reports `size_vram == 0` bypassing any system proxy."""
    opener = urllib.request.build_opener(urllib.request.ProxyHandler({}))
    try:
        with opener.open("http://127.0.0.1:11434/api/ps", timeout=3.0) as resp:
            data = json.loads(resp.read().decode("utf-8"))
        models = data.get("models", [])
        total_vram = sum(int(m.get("size_vram", 0)) for m in models)
        return {
            "ollama_reachable": True,
            "loaded_models": len(models),
            "size_vram_bytes": total_vram,
            "zero_vram_ok": total_vram == 0,
        }
    except (urllib.error.URLError, TimeoutError, OSError):
        return {
            "ollama_reachable": False,
            "loaded_models": 0,
            "size_vram_bytes": 0,
            "zero_vram_ok": True,
        }


def run_all() -> dict[str, Any]:
    os.environ.setdefault("CUDA_VISIBLE_DEVICES", "-1")
    os.environ.setdefault("HIPPO_TELEMETRY", "0")
    os.environ.setdefault("CONNECTOME_DISABLE_LEDGER", "1")
    os.environ.setdefault("PYTHONUTF8", "1")

    gpu_check = check_ollama_zero_vram()
    cuda_vis = os.environ.get("CUDA_VISIBLE_DEVICES", "")
    zero_gpu_ok = bool(gpu_check["zero_vram_ok"]) and cuda_vis == "-1"

    cohort_a = run_cohort_a()
    cohort_b = run_cohort_b()
    cohort_c = run_cohort_c()

    all_passed = (
        zero_gpu_ok
        and bool(cohort_a["all_passed"])
        and bool(cohort_b["all_passed"])
        and bool(cohort_c["all_passed"])
    )

    report = {
        "schema": "costcert.phase1_report.v1",
        "version": "1.0.0",
        "generated_utc": datetime.now(UTC).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "environment": {
            "python_version": platform.python_version(),
            "platform": platform.platform(),
            "processor": platform.processor(),
            "cuda_visible_devices": cuda_vis,
            "ollama_vram_check": gpu_check,
            "zero_gpu_ok": zero_gpu_ok,
        },
        "all_passed": all_passed,
        "cohort_a": cohort_a,
        "cohort_b": cohort_b,
        "cohort_c": cohort_c,
    }

    REPORT_PATH.parent.mkdir(parents=True, exist_ok=True)
    REPORT_PATH.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8", newline="\n")
    return report


def main() -> int:
    report = run_all()
    a_k = report["cohort_a"]["canonical_kernels"]
    a_g = report["cohort_a"]["golden_vectors_4way"]
    b_avx = report["cohort_b"]["avx512_benchmark"]
    c_d32 = report["cohort_c"]["dred_scaling"]["graph_32"]
    c_d64 = report["cohort_c"]["dred_scaling"]["graph_64"]
    c_rt = report["cohort_c"]["redteam_matrix"]

    print(f"CostCert v1.0.0 3-Cohort Report -> {REPORT_PATH.name}")
    print(f"  Zero-GPU check : CUDA_VISIBLE_DEVICES={report['environment']['cuda_visible_devices']} size_vram={report['environment']['ollama_vram_check']['size_vram_bytes']} OK={report['environment']['zero_gpu_ok']}")
    print(f"  Cohort A       : 4-way golden={a_g['vector_count'] - a_g['mismatch_count']}/{a_g['vector_count']} | kernels={a_k['certified']}/{a_k['total']} ({a_k['coverage_pct']}% vs linear-only {a_k['linear_only_baseline_pct']}%) | tightness=[{a_k['tightness_min']}, {a_k['tightness_max']}]")
    ch1_hps = report["cohort_b"]["channel1_audit"]["hotpaths"]
    ch1_ok = sum(1 for h in ch1_hps if h["accepted"])
    print(f"  Cohort B       : Channel-1={ch1_ok}/{len(ch1_hps)} + CoreFi DAG e2e={report['cohort_b']['channel1_audit']['corefi_dispatch_dag']['e2e_latency_bound']} | AVX-512F={b_avx['native_avx512f']}")
    for s in b_avx["shapes"]:
        print(f"    AVX-512 {s['shape']:10s}: Python={s['python_us_per_cert']:7.2f} us/cert vs Native={s['native_avx512_us_per_cert']:6.3f} us/cert ({s['speedup_x']}x speedup, parity_err={s['parity_mismatches']})")
    print(f"  Cohort C DRed  : 32-fn preserved={c_d32['preserved_count']}/32 ({c_d32['dred_speedup_x']}x, stale={c_d32['stale_cert_count']}) | 64-fn preserved={c_d64['preserved_count']}/64 ({c_d64['dred_speedup_x']}x, stale={c_d64['stale_cert_count']})")
    print(f"  Cohort C ATK   : {c_rt['blocked_count']}/{c_rt['total_attacks']} blocked fail-closed across shims & MCP")
    print(f"  ALL PASSED     : {report['all_passed']}")
    return 0 if report["all_passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
