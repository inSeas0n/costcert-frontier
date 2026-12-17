<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/hero-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/hero-light.svg">
    <img alt="costcert-frontier — Verified Results Overview" src="assets/hero-light.svg" width="100%">
  </picture>
</p>

<!-- fleet:constellation:start -->
> **[@inSeas0n Research Constellation](https://github.com/inSeas0n)** · [Pillar III · Formal & Tools](https://jordanendres.com/systems#math-abstract) · `Systems & Hardware Verifiers` · Related: [`weakmemcert-frontier`](https://github.com/inSeas0n/weakmemcert-frontier) · [`bpfcert-frontier`](https://github.com/inSeas0n/bpfcert-frontier) · [`safebarrier-av`](https://github.com/inSeas0n/safebarrier-av) · [`reltaylor-fp`](https://github.com/inSeas0n/reltaylor-fp) · [Agent Index](llms.txt) · [Full Catalog](https://github.com/inSeas0n/inSeas0n/blob/main/docs/CATALOG.md)
<!-- fleet:constellation:end -->

> **Preprint (7 pp, CC-BY-4.0):** [Monograph & BibTeX](https://jordanendres.com/papers/costcert-frontier) · [Preprint PDF](https://jordanendres.com/papers/costcert-frontier.pdf) · TeX in [`paper/`](paper/main.tex)

# CostCert v1.0.0

**Proof-Carrying WCET, Overshoot-Safe Farkas/Degree-2/2-Phase/Halving Cost Bounds & CoreFi Real-Time Pipeline Certifier**

[![Lean 4.37.0](https://img.shields.io/badge/Lean-4.37.0%20Pure--Init-4285F4)](lean/lean-toolchain)
[![License: MIT + CC0](https://img.shields.io/badge/License-MIT%20%2B%20CC0--1.0-34A853)](LICENSE)
[![ORCID](https://img.shields.io/badge/ORCID-0009--0007--1081--324X-A6CE39)](https://orcid.org/0009-0007-1081-324X)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25314326.svg)](https://doi.org/10.5281/zenodo.25314326)
`CostCert` synthesizes and independently kernel-checks **pure-integer worst-case execution time (WCET)** and **real-time effect purity** certificates for C/C++, Python, and acyclic multi-stage `CoreFi` pipelines. Untrusted Z3 synthesis sits strictly outside the trusted computing base (TCB); every certificate is verified by a constructive, zero-axiom Lean `4.37.0` proof core mirrored bit-for-bit by a compiled zero-dependency C++20/AVX-512F 128-bit overflow-checked checker (`costcert_core.dll`) and a zero-TCB Pure-Python mirror.

## Key Formal Contributions (`CC1`–`CC5`, Closing `BUG1a`–`BUG5`)

| Claim | Formal Guarantee | Bug Closed | Lean Module |
| :--- | :--- | :--- | :--- |
| **`CC1`** | Exact pure-integer Farkas soundness (`lam >= 0`, `A^T lam = c`) + overshoot-safe strided affine ceiling `ceil((n - i0)/k) * step` via scaled potential `Psi(n, i) = c*(n - i + k - 1)` | `BUG1a` (negative multiplier forgery) & `BUG1b` (naive floor underestimate on `i0=0, n=7, k=3`) | [`lean/FarkasIntegerChecker.lean`](lean/FarkasIntegerChecker.lean) |
| **`CC2a`** | Degree-2 lifted bilinear triangular exact potential `2*Phi = n(n-1) - i(i-1) - 2j` certifying `n(n-1)/2` (2x tighter than rectangular `n^2`) | Rectangular over-approximation ceiling | [`lean/FarkasIntegerChecker.lean`](lean/FarkasIntegerChecker.lean) |
| **`CC2b`** | 2-phase lexicographic piecewise-affine potential with cross-phase monotonicity `Phi_0 >= Phi_1 + c_flip` | `BUG2` (cyclic `0 -> 1 -> 0` oscillation) | [`lean/FarkasIntegerChecker.lean`](lean/FarkasIntegerChecker.lean) |
| **`CC3`** | Pure-integer multiplicative-halving / logarithmic potential (`d^t * v_t <= v_0`, 0 floats, 0 logs) | `BUG3` (`0 >> 1 == 0` and signed `(-1) >> 1 == -1` fixed points) | [`lean/HalvingAndBitwidthNoWrap.lean`](lean/HalvingAndBitwidthNoWrap.lean) |
| **`CC4a` / `CC4b`** | Fixed-width `BitVec 32` / `BitVec 64` unsigned & signed `NO_WRAP` bridge + `CFGKAT` early `break`/`return` absorption (`Phi(x_break) >= 0`) | `BUG4` (`uint32` wraparound & signed `INT32_MAX + 1` UB) | [`lean/HalvingAndBitwidthNoWrap.lean`](lean/HalvingAndBitwidthNoWrap.lean), [`lean/TropicalCostMonoid.lean`](lean/TropicalCostMonoid.lean) |
| **`CC5`** | `CoreFi` non-blocking drop-on-full bounded shared-memory ring-buffer DAG rank deadlock freedom, tropical `(max, +)` critical-path WCET, `DRed` call-graph invalidation, and Real-Time Effect Purity (`zero_alloc`, `no_throw`, `no_indirect_call`, `no_unbounded_recursion`) | `BUG5` (cyclic channel deadlock & stale caller certs) | [`lean/CoreFiPipelineAndEffects.lean`](lean/CoreFiPipelineAndEffects.lean) |

## Verification Summary (`v1.0.0`, CPU-Only / `0 B` GPU)

- **Pure-`Init` Lean `4.37.0` Proof Tower:** **89 public theorems** across 5 modules (`TropicalCostMonoid`: 17, `FarkasIntegerChecker`: 31, `HalvingAndBitwidthNoWrap`: 17, `CoreFiPipelineAndEffects`: 14, `CertificateCheckerAndSoundness`: 10) built with `-D warningAsError=true -D warn.sorry=true -D linter.unusedSimpArgs=true -D linter.unusedVariables=true`.
- **Axiom & Negative-Control Audit:** [`lean/VerifyAxioms.lean`](lean/VerifyAxioms.lean) audits **100 declarations** (`0` `sorryAx`, `0` `Lean.ofReduceBool`, `0` `Lean.trustCompiler`, `0` Mathlib). All core constructive decidable checker functions and all 7 `inhabitation_*` witnesses (**31 declarations**) depend on **0 axioms (`0 Classical.choice`)**. All **10 / 10** negative controls in [`lean/neg/`](lean/neg/) fail strictly on kernel elaboration (`rc = 1`).
- **Z3 Symbolic Suite:** [`proofs/symbolic/verify_costcert_z3.py`](proofs/symbolic/verify_costcert_z3.py) passes **20 / 20** checks (`Z3 5.5.0`): 9 theorems (SAT anti-vacuity + UNSAT negation), 8 concrete SAT bug witnesses (`BUG1a`–`BUG5`), and 3 automated template syntheses.
- **Cohort A (4-Way Parity & 24 Canonical Kernels):** **20 / 20** golden vectors ([`artifacts/golden_vectors.json`](artifacts/golden_vectors.json), SHA-256 `5a98bba4217fa921adc210083827d56b372e95343798b409e358619ec6e8c294`) match bit-for-bit across Lean `4.37.0`, C++20/AVX-512F DLL, Pure-Python, and Live Instrumented Step Counter (`0` mismatches). **24 / 24 (`100%`)** TACLeBench / CMSIS-DSP / TermComp kernels certify with `observed_cost <= certified_bound` (tightness `[0.9697, 1.0000]`), extending linear-only coverage (`8 / 24 = 33.33%`) by `+16` kernels (`+66.67` percentage points).
- **Cohort B (Channel-1 Hot Paths & Quiescent AVX-512F Benchmark):** **5 / 5** modeled `< 1 ms` zero-alloc Channel-1 hot paths plus a 4-stage `CoreFi` dispatch DAG (`e2e = 224` ops, `0` external host writes). On quiescent Ryzen 7 9800X3D (median of 9 interleaved rounds, `0` parity errors, explicit 128-bit overflow guard active):
  - `tail_12x13` (`dim % 8 = 5` masked tail): `58.93 us/cert` (Python) vs `0.049 us/cert` (AVX-512F DLL) — **`1203.0x`** speedup
  - `tail_32x20` (`dim % 8 = 4` masked tail): `204.73 us/cert` (Python) vs `0.207 us/cert` (AVX-512F DLL) — **`989.2x`** speedup
  - `wide_64x64`: `1131.86 us/cert` (Python) vs `0.796 us/cert` (AVX-512F DLL) — **`1421.2x`** speedup
- **Cohort C (Incremental `DRed` & 12-Attack Red-Team Matrix):** Mutating 1 leaf re-certifies only its reverse caller cone with **0 stale certificates** vs. full oracle (`32`-fn: `28 / 32` preserved, **`8.42x`** speedup; `64`-fn: `59 / 64` preserved, **`12.55x`** speedup). **12 / 12** adversarial attacks (`ATK-01`–`ATK-12`) are blocked fail-closed across both Python/C shims and the MCP JSON-RPC adapter.

## Quickstart

```bash
# Install CPU-only dependencies (Python 3.14+, uv, z3-solver, pytest, ruff, ty)
uv sync

# 1. Build Lean 4.37.0 tower, verify axioms, and emit golden vectors (sequential)
lake -d lean build
lake -d lean env lean -D warningAsError=true -D warn.sorry=true lean/VerifyAxioms.lean
lake -d lean env lean -D warningAsError=true -D warn.sorry=true --run lean/EmitGoldenVectors.lean

# 2. Run Z3 symbolic suite, 3-cohort benchmarks, and full pytest verification
uv run python proofs/symbolic/verify_costcert_z3.py
uv run python bench/run_all_cohorts.py
uv run python -m pytest -v
uv run ruff check . && uv run ty check
```

### Drop-In Python & C Certification

```python
import costcert

@costcert.bounded(max_ops=50, zero_alloc=True, bitwidth=64)
def stride_sum(xs: tuple[int, ...]) -> int:
    acc = 0
    for i in range(0, 20, 3):
        acc += xs[i]
    return acc

receipt = costcert.certify_c(
    "uint32_t fir(const uint32_t *a){ uint32_t s=0; for(uint32_t i=0;i<7;i+=3){ s+=a[i]; } return s; }",
    max_ops=3,
    zero_alloc=True,
)
assert receipt.accepted and receipt.certified_bound == 3
```

CLI / MCP JSON-RPC 2.0: `uv run costcert verify-golden` or `uv run costcert mcp-stdio`.

## Licensing, Authorship & Non-Affiliation

- **Author:** Jordan D. Endres, Independent Researcher ([jordanendres.com](https://jordanendres.com), ORCID [`0009-0007-1081-324X`](https://orcid.org/0009-0007-1081-324X), `jdendres93@gmail.com`).
- **AI Assistance:** Built and formally verified with AI engineering assistance from **Gemini 4 Neon xHigh**; all Lean `4.37.0` theorems, Z3 symbolic checks, C++20/AVX-512F kernels, and tests were mechanically verified.
- **Licensing:** Software source code is licensed under the **MIT License** ([`LICENSE`](LICENSE)). Lean formal proofs and golden verification vectors are dedicated under **CC0-1.0** ([`LICENSE-DATA-CC0`](LICENSE-DATA-CC0)).
- **Non-Affiliation Disclaimer:** Independent research by Jordan D. Endres. Not affiliated with or endorsed by Google LLC, Google DeepMind, Alphabet Inc., or Springer Nature / Nature Portfolio.
