"""Phase-0 Verification Tests: Pure-Init Lean 4.37.0 Proof Tower, 10 Negative Controls & Z3 Suite.

All Lean invocations run strictly sequentially so VerifyAxioms and negative controls never
observe stale `.olean` artifacts.
"""

from __future__ import annotations

import json
import os
import re
import subprocess
import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
LEAN_DIR = REPO_ROOT / "lean"
NEG_DIR = LEAN_DIR / "neg"
Z3_SCRIPT = REPO_ROOT / "proofs" / "symbolic" / "verify_costcert_z3.py"


def _cpu_env() -> dict[str, str]:
    env = dict(os.environ)
    env["CUDA_VISIBLE_DEVICES"] = "-1"
    env["HIPPO_TELEMETRY"] = "0"
    env["CONNECTOME_DISABLE_LEDGER"] = "1"
    env["PYTHONUTF8"] = "1"
    return env


def test_lean_build_verify_axioms_and_emit_golden_sequential() -> None:
    """Sequentially run `lake build`, `VerifyAxioms.lean`, and `EmitGoldenVectors.lean`."""
    env = _cpu_env()

    # 1. Build 5-module Pure-Init Lean 4.37.0 proof tower
    p_build = subprocess.run(
        ["lake", "-d", str(LEAN_DIR), "build"],
        cwd=str(REPO_ROOT),
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )
    assert p_build.returncode == 0, f"lake build failed:\n{p_build.stdout}\n{p_build.stderr}"

    # 2. Verify zero forbidden axioms & zero-axiom constructive core
    p_ax = subprocess.run(
        [
            "lake",
            "-d",
            str(LEAN_DIR),
            "env",
            "lean",
            "-D",
            "warningAsError=true",
            "-D",
            "warn.sorry=true",
            str(LEAN_DIR / "VerifyAxioms.lean"),
        ],
        cwd=str(REPO_ROOT),
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )
    assert p_ax.returncode == 0, f"VerifyAxioms.lean failed:\n{p_ax.stdout}\n{p_ax.stderr}"
    combined = p_ax.stdout + "\n" + p_ax.stderr
    for forbidden in ("sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler"):
        assert forbidden not in combined, f"Forbidden axiom {forbidden!r} found in VerifyAxioms output"

    # Confirm constructive decidable core declarations depend on literally ZERO axioms
    constructive_core = (
        "CostCert.checkCert",
        "CostCert.checkPayload",
        "CostCert.checkFarkasLe",
        "CostCert.checkCoreFiCert",
        "CostCert.checkNoWrap",
        "CostCert.overshootAffineBound",
        "CostCert.checkCrossPhaseMono",
        "CostCert.checkHalvingGuard",
        "CostCert.divSteps",
        "CostCert.checkEffectPurity",
        "CostCert.exactComputedBound",
        "CostCert.goldenVectors_self_consistent",
    )
    for decl in constructive_core:
        pattern = rf"'{re.escape(decl)}' does not depend on any axioms"
        assert re.search(pattern, combined), f"Expected zero-axiom core declaration {decl}"

    # 3. Run EmitGoldenVectors.lean and verify deterministic SHA-256 file exists
    p_emit = subprocess.run(
        [
            "lake",
            "-d",
            str(LEAN_DIR),
            "env",
            "lean",
            "-D",
            "warningAsError=true",
            "-D",
            "warn.sorry=true",
            "--run",
            str(LEAN_DIR / "EmitGoldenVectors.lean"),
        ],
        cwd=str(REPO_ROOT),
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )
    assert p_emit.returncode == 0, f"EmitGoldenVectors.lean failed:\n{p_emit.stdout}\n{p_emit.stderr}"
    assert (REPO_ROOT / "artifacts" / "golden_vectors.json").exists()
    assert (REPO_ROOT / "artifacts" / "golden_vectors.sha256").exists()


def test_all_10_lean_negative_controls_fail_kernel_elaboration() -> None:
    """Confirm all 10 `lean/neg/neg_*.lean` controls fail strictly on kernel elaboration (`rc == 1`)."""
    env = _cpu_env()
    neg_files = sorted(NEG_DIR.glob("neg_*.lean"))
    assert len(neg_files) == 10, f"Expected 10 negative controls, found {len(neg_files)}"

    for nf in neg_files:
        proc = subprocess.run(
            ["lake", "-d", str(LEAN_DIR), "env", "lean", str(nf)],
            cwd=str(REPO_ROOT),
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )
        assert proc.returncode == 1, f"{nf.name} unexpectedly exited with rc={proc.returncode}"
        out = proc.stdout + "\n" + proc.stderr
        assert "not definitionally equal" in out or "type mismatch" in out, (
            f"{nf.name} failed for non-kernel reason:\n{out}"
        )


def test_z3_symbolic_verification_suite_passes() -> None:
    """Confirm `proofs/symbolic/verify_costcert_z3.py` passes 100% (20/20 checks)."""
    proc = subprocess.run(
        [sys.executable, str(Z3_SCRIPT)],
        cwd=str(REPO_ROOT),
        env=_cpu_env(),
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc.returncode == 0, f"Z3 verification failed:\n{proc.stdout}\n{proc.stderr}"
    payload = json.loads(proc.stdout)
    assert payload["all_passed"] is True
    assert payload["total_checks"] == 20
