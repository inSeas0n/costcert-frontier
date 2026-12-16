"""CostCert v1.0.0 — Zero-TCB Pure-Python Integer Certificate Checker Mirror.

Mirrors Lean 4.37.0 `CertificateCheckerAndSoundness.checkCert` and `exactComputedBound`
100% bit-for-bit using pure integer arithmetic (0 floats, 0 logs, 0 solver dependencies),
with explicit signed/unsigned 64-bit overflow checking matching C++20/AVX-512F DLL semantics.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any

from costcert.ir import (
    CoreFiPipelinePayload,
    CostCert,
    Degree2TriangularPayload,
    EffectFlags,
    EffectPolicy,
    FarkasLinearPayload,
    HalvingLogPayload,
    OvershootAffinePayload,
    SchemaValidationError,
    TwoPhasePayload,
)

INT64_MIN = -(1 << 63)
INT64_MAX = (1 << 63) - 1
UINT64_MAX = (1 << 64) - 1


@dataclass(frozen=True)
class CheckResult:
    accepted: bool
    computed_bound: int
    error_code: str
    reason: str
    digest_sha256: str


def _fits_i64(x: int) -> bool:
    return INT64_MIN <= x <= INT64_MAX


def _fits_u64(x: int) -> bool:
    return 0 <= x <= UINT64_MAX


def check_effect_purity(effects: EffectFlags, policy: EffectPolicy) -> bool:
    return (effects.to_mask() & policy.to_mask()) == 0


def div_steps_int(divisor: int, v0: int) -> int:
    """Exact pure-integer mirror of Lean `divSteps d v` (0 floats, 0 logs)."""
    if divisor < 2 or v0 <= 0:
        return 0
    steps = 0
    cur = v0
    while cur > 0:
        cur //= divisor
        steps += 1
    return steps


def overshoot_affine_bound(i0: int, n: int, stride: int, step_cost: int) -> int:
    """Exact pure-integer mirror of Lean `overshootAffineBound`."""
    if i0 < n and stride >= 1:
        return ((n - i0 + stride - 1) // stride) * step_cost
    return 0


def triangular_bound(n: int, step_cost: int) -> int:
    """Exact pure-integer mirror of Lean `triangularBound`."""
    if n < 2:
        return 0
    return ((n * (n - 1)) // 2) * step_cost


def two_phase_bound(x0: int, limit_n: int, c0: int, c1: int, c_flip: int) -> int:
    """Exact pure-integer mirror of Lean `twoPhaseBound`."""
    diff = limit_n - x0 if limit_n >= x0 else 0
    return diff * c0 + c_flip + limit_n * c1


def check_no_wrap(bitwidth: int, is_signed: bool, n: int, stride: int) -> bool:
    """Exact mirror of Lean `checkNoWrap`."""
    if bitwidth == 0:
        return True
    if bitwidth in (32, 64):
        limit = (1 << (bitwidth - 1)) - 1 if is_signed else (1 << bitwidth) - 1
        return n + stride <= limit
    return False


def check_cross_phase_mono(
    phi0_at_flip: int,
    phi1_at_flip: int,
    flip_cost: int,
    reverse_flip_allowed: bool,
    phi1_at_rev_flip: int,
    phi0_at_rev_flip: int,
) -> bool:
    """Exact mirror of Lean `checkCrossPhaseMono`."""
    if phi1_at_flip < 0:
        return False
    if phi1_at_flip + flip_cost > phi0_at_flip:
        return False
    if reverse_flip_allowed:
        if phi0_at_rev_flip < 0:
            return False
        if phi0_at_rev_flip + flip_cost > phi1_at_rev_flip:
            return False
        if not (phi1_at_flip + phi0_at_rev_flip < phi0_at_flip + phi1_at_rev_flip):
            return False
    return True


def check_halving_guard(
    divisor: int, guard_min: int, is_signed_shift: bool, initial_signed_val: int
) -> bool:
    """Exact mirror of Lean `checkHalvingGuard`."""
    if divisor < 2 or guard_min < 1:
        return False
    return not (is_signed_shift and initial_signed_val < 0)


def check_cert_python(cert: CostCert, *, check_i64_overflow: bool = True) -> CheckResult:
    """Zero-TCB pure-Python integer verifier mirroring Lean 4.37.0 `checkCert`."""
    digest = cert.sha256()
    p = cert.payload

    if isinstance(p, FarkasLinearPayload):
        n_rows = len(p.rows)
        dim = len(p.objective)
        if len(p.rhs) != n_rows or len(p.multipliers) != n_rows:
            return CheckResult(False, 0, "INVALID_ARGS", "Farkas row/rhs/multiplier length mismatch", digest)
        if any(len(r) != dim for r in p.rows):
            return CheckResult(False, 0, "INVALID_ARGS", "Farkas row dimension mismatch", digest)

        # Compute lam . rhs with optional int64 overflow parity guard (ATK-11)
        dot_rhs = 0
        for lam_j, rhs_j in zip(p.multipliers, p.rhs, strict=True):
            prod = lam_j * rhs_j
            if check_i64_overflow and (not _fits_i64(lam_j) or not _fits_i64(rhs_j) or not _fits_i64(prod)):
                return CheckResult(False, 0, "OVERFLOW", "64-bit integer overflow in Farkas rhs product", digest)
            dot_rhs += prod
            if check_i64_overflow and not _fits_i64(dot_rhs):
                return CheckResult(False, 0, "OVERFLOW", "64-bit integer overflow in Farkas rhs sum", digest)

        if not check_effect_purity(cert.effects, cert.policy):
            return CheckResult(False, dot_rhs, "EFFECT_PURITY", "Real-time effect purity violated", digest)
        if any(lam_j < 0 for lam_j in p.multipliers):
            return CheckResult(False, dot_rhs, "NEG_MULTIPLIER", "Negative Farkas multiplier rejected (BUG1a)", digest)

        acc = [0] * dim
        for lam_j, row in zip(p.multipliers, p.rows, strict=True):
            if lam_j == 0:
                continue
            for c_idx, a_jc in enumerate(row):
                prod = lam_j * a_jc
                if check_i64_overflow and (not _fits_i64(a_jc) or not _fits_i64(prod)):
                    return CheckResult(False, dot_rhs, "OVERFLOW", "64-bit integer overflow in Farkas A^T*lam product (ATK-11)", digest)
                acc[c_idx] += prod
                if check_i64_overflow and not _fits_i64(acc[c_idx]):
                    return CheckResult(False, dot_rhs, "OVERFLOW", "64-bit integer overflow in Farkas A^T*lam sum (ATK-11)", digest)

        if tuple(acc) != p.objective:
            return CheckResult(False, dot_rhs, "FARKAS_MISMATCH", "Farkas equality A^T*lam == obj failed", digest)
        if dot_rhs > p.bound:
            return CheckResult(False, dot_rhs, "BOUND_EXCEEDED", f"Farkas bound {dot_rhs} > {p.bound}", digest)
        return CheckResult(True, dot_rhs, "OK", "Accepted pure-integer Farkas certificate", digest)

    if isinstance(p, OvershootAffinePayload):
        base = overshoot_affine_bound(p.i0, p.n, p.stride, p.step_cost)
        computed = base + (p.break_exit_cost if p.early_break_possible else 0)
        if check_i64_overflow and not _fits_u64(computed):
            return CheckResult(False, 0, "OVERFLOW", "64-bit unsigned overflow in overshoot bound", digest)
        if not check_effect_purity(cert.effects, cert.policy):
            return CheckResult(False, computed, "EFFECT_PURITY", "Real-time effect purity violated", digest)
        if p.stride < 1 or p.step_cost < 1:
            return CheckResult(False, computed, "INVALID_ARGS", "stride and step_cost must be >= 1", digest)
        if not check_no_wrap(p.bitwidth, p.is_signed, p.n, p.stride):
            return CheckResult(False, computed, "NOWRAP_VIOLATION", "BitVec NO_WRAP violated (BUG4/ATK-06)", digest)
        if p.early_break_possible and p.break_potential < 0:
            return CheckResult(False, computed, "NEG_BREAK_POTENTIAL", "CFGKAT break potential < 0 (ATK-10)", digest)
        if computed > p.claimed_bound:
            return CheckResult(False, computed, "BOUND_EXCEEDED", f"Overshoot-safe bound {computed} > {p.claimed_bound} (BUG1b)", digest)
        return CheckResult(True, computed, "OK", "Accepted overshoot-safe affine certificate", digest)

    if isinstance(p, Degree2TriangularPayload):
        computed = triangular_bound(p.n, p.step_cost)
        if check_i64_overflow and not _fits_u64(computed):
            return CheckResult(False, 0, "OVERFLOW", "64-bit unsigned overflow in degree-2 bound", digest)
        if not check_effect_purity(cert.effects, cert.policy):
            return CheckResult(False, computed, "EFFECT_PURITY", "Real-time effect purity violated", digest)
        if p.scale != 2:
            return CheckResult(False, computed, "BAD_SCALE", f"Degree-2 triangular scale must be 2, got {p.scale}", digest)
        if p.n < 1 or p.step_cost < 1:
            return CheckResult(False, computed, "INVALID_ARGS", "n and step_cost must be >= 1", digest)
        if computed > p.claimed_bound:
            return CheckResult(False, computed, "BOUND_EXCEEDED", f"Degree-2 bound {computed} > {p.claimed_bound}", digest)
        return CheckResult(True, computed, "OK", "Accepted degree-2 triangular certificate", digest)

    if isinstance(p, TwoPhasePayload):
        computed = two_phase_bound(p.x0, p.limit_n, p.step_cost0, p.step_cost1, p.flip_cost)
        if check_i64_overflow and not _fits_u64(computed):
            return CheckResult(False, 0, "OVERFLOW", "64-bit unsigned overflow in 2-phase bound", digest)
        if not check_effect_purity(cert.effects, cert.policy):
            return CheckResult(False, computed, "EFFECT_PURITY", "Real-time effect purity violated", digest)
        if p.limit_n < 1 or p.x0 > p.limit_n or p.step_cost0 < 1 or p.step_cost1 < 1:
            return CheckResult(False, computed, "INVALID_ARGS", "Invalid 2-phase domain bounds", digest)
        if not check_cross_phase_mono(
            p.phi0_at_flip,
            p.phi1_at_flip,
            p.flip_cost,
            p.reverse_flip_allowed,
            p.phi1_at_rev_flip,
            p.phi0_at_rev_flip,
        ):
            return CheckResult(False, computed, "CROSS_PHASE_MONO", "Cross-phase monotonicity violated (BUG2)", digest)
        if computed > p.claimed_bound:
            return CheckResult(False, computed, "BOUND_EXCEEDED", f"2-phase bound {computed} > {p.claimed_bound}", digest)
        return CheckResult(True, computed, "OK", "Accepted 2-phase lexicographic certificate", digest)

    if isinstance(p, HalvingLogPayload):
        computed = div_steps_int(p.divisor, p.v0) * p.step_cost
        if check_i64_overflow and not _fits_u64(computed):
            return CheckResult(False, 0, "OVERFLOW", "64-bit unsigned overflow in halving bound", digest)
        if not check_effect_purity(cert.effects, cert.policy):
            return CheckResult(False, computed, "EFFECT_PURITY", "Real-time effect purity violated", digest)
        if not check_halving_guard(p.divisor, p.guard_min, p.is_signed_shift, p.initial_signed_val):
            return CheckResult(False, computed, "HALVING_GUARD", "Halving positive/unsigned guard violated (BUG3)", digest)
        if p.step_cost < 1:
            return CheckResult(False, computed, "INVALID_ARGS", "step_cost must be >= 1", digest)
        if computed > p.claimed_bound:
            return CheckResult(False, computed, "BOUND_EXCEEDED", f"Halving bound {computed} > {p.claimed_bound}", digest)
        return CheckResult(True, computed, "OK", "Accepted pure-integer halving logarithmic certificate", digest)

    if isinstance(p, CoreFiPipelinePayload):
        computed = max(p.latencies, default=0)
        if p.num_nodes < 1 or len(p.node_wcets) != p.num_nodes or len(p.ranks) != p.num_nodes or len(p.latencies) != p.num_nodes:
            return CheckResult(False, computed, "INVALID_ARGS", "CoreFi node array length mismatch", digest)
        if not check_effect_purity(cert.effects, cert.policy):
            return CheckResult(False, computed, "EFFECT_PURITY", "Real-time effect purity violated", digest)
        for ch in p.channels:
            if ch.src >= p.num_nodes or ch.dst >= p.num_nodes:
                return CheckResult(False, computed, "INVALID_ARGS", "CoreFi channel node index out of range", digest)
            if ch.capacity < 1:
                return CheckResult(False, computed, "COREFI_CAPACITY", "CoreFi ring buffer capacity must be >= 1", digest)
            if not (p.ranks[ch.src] < p.ranks[ch.dst]):
                return CheckResult(False, computed, "COREFI_CYCLE", "CoreFi DAG rank order violated (BUG5)", digest)
        for u in range(p.num_nodes):
            if p.node_wcets[u] > p.latencies[u] or p.latencies[u] > p.claimed_bound:
                return CheckResult(False, computed, "COREFI_LATENCY", "CoreFi node latency potential violated", digest)
        for ch in p.channels:
            edge_lat = p.latencies[ch.src] + ch.send_cost + p.node_wcets[ch.dst]
            if check_i64_overflow and not _fits_u64(edge_lat):
                return CheckResult(False, computed, "OVERFLOW", "CoreFi latency overflow", digest)
            if edge_lat > p.latencies[ch.dst]:
                return CheckResult(False, computed, "COREFI_LATENCY", "CoreFi tropical Bellman-Ford inequality violated", digest)
        return CheckResult(True, computed, "OK", "Accepted CoreFi DAG pipeline certificate", digest)

    raise SchemaValidationError(f"Unsupported payload type: {type(p).__name__}")


def check_cert_dict_strict(data: dict[str, Any]) -> CheckResult:
    """Parse and verify a raw JSON certificate dict fail-closed (catches ATK-12 tampering/unknown keys)."""
    try:
        cert = CostCert.from_dict(data)
    except SchemaValidationError as exc:
        return CheckResult(False, 0, "SCHEMA_OR_DIGEST_ERROR", str(exc), "")
    return check_cert_python(cert)
