"""CostCert v1.0.0 — Self-Contained CostIR, Certificate Schema & Strict Deserializer.

Every certificate mirrors the exact Lean 4.37.0 `CostCert` structure from
`lean/CertificateCheckerAndSoundness.lean` and rejects unknown schema keys fail-closed.
"""

from __future__ import annotations

import hashlib
import json
from dataclasses import dataclass, field
from typing import Any

# Bitmask constants matching csrc/costcert_core.h
CC_EFF_HEAP_ALLOC = 0x01
CC_EFF_THROW = 0x02
CC_EFF_INDIRECT_CALL = 0x04
CC_EFF_UNBOUNDED_RECURSION = 0x08
CC_EFF_ALL_STRICT = 0x0F


class SchemaValidationError(ValueError):
    """Raised fail-closed when a certificate or RPC payload contains invalid/unknown keys."""


def _require_exact_keys(
    obj: dict[str, Any],
    required: set[str],
    optional: set[str] | None = None,
    context: str = "object",
) -> None:
    if not isinstance(obj, dict):
        raise SchemaValidationError(f"{context}: expected JSON object")
    allowed = required | (optional or set())
    unknown = set(obj.keys()) - allowed
    if unknown:
        raise SchemaValidationError(f"{context}: unknown schema keys rejected: {sorted(unknown)}")
    missing = required - set(obj.keys())
    if missing:
        raise SchemaValidationError(f"{context}: missing required keys: {sorted(missing)}")


def _require_bool(val: Any, name: str) -> bool:
    if not isinstance(val, bool):
        raise SchemaValidationError(f"{name}: expected bool, got {type(val).__name__}")
    return val


def _require_int(val: Any, name: str) -> int:
    if isinstance(val, bool) or not isinstance(val, int):
        raise SchemaValidationError(f"{name}: expected int, got {type(val).__name__}")
    return val


def _require_nat(val: Any, name: str) -> int:
    v = _require_int(val, name)
    if v < 0:
        raise SchemaValidationError(f"{name}: expected non-negative int, got {v}")
    return v


@dataclass(frozen=True)
class EffectFlags:
    has_heap_alloc: bool = False
    has_throw: bool = False
    has_indirect_call: bool = False
    has_unbounded_recursion: bool = False

    def to_mask(self) -> int:
        mask = 0
        if self.has_heap_alloc:
            mask |= CC_EFF_HEAP_ALLOC
        if self.has_throw:
            mask |= CC_EFF_THROW
        if self.has_indirect_call:
            mask |= CC_EFF_INDIRECT_CALL
        if self.has_unbounded_recursion:
            mask |= CC_EFF_UNBOUNDED_RECURSION
        return mask

    def union(self, other: EffectFlags) -> EffectFlags:
        return EffectFlags(
            has_heap_alloc=self.has_heap_alloc or other.has_heap_alloc,
            has_throw=self.has_throw or other.has_throw,
            has_indirect_call=self.has_indirect_call or other.has_indirect_call,
            has_unbounded_recursion=self.has_unbounded_recursion or other.has_unbounded_recursion,
        )

    def to_dict(self) -> dict[str, bool]:
        return {
            "has_heap_alloc": self.has_heap_alloc,
            "has_throw": self.has_throw,
            "has_indirect_call": self.has_indirect_call,
            "has_unbounded_recursion": self.has_unbounded_recursion,
        }

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> EffectFlags:
        _require_exact_keys(
            data,
            {"has_heap_alloc", "has_throw", "has_indirect_call", "has_unbounded_recursion"},
            context="effects",
        )
        return cls(
            has_heap_alloc=_require_bool(data["has_heap_alloc"], "effects.has_heap_alloc"),
            has_throw=_require_bool(data["has_throw"], "effects.has_throw"),
            has_indirect_call=_require_bool(data["has_indirect_call"], "effects.has_indirect_call"),
            has_unbounded_recursion=_require_bool(
                data["has_unbounded_recursion"], "effects.has_unbounded_recursion"
            ),
        )


@dataclass(frozen=True)
class EffectPolicy:
    require_zero_alloc: bool = True
    require_no_throw: bool = True
    require_no_indirect_call: bool = True
    require_no_unbounded_recursion: bool = True

    def to_mask(self) -> int:
        mask = 0
        if self.require_zero_alloc:
            mask |= CC_EFF_HEAP_ALLOC
        if self.require_no_throw:
            mask |= CC_EFF_THROW
        if self.require_no_indirect_call:
            mask |= CC_EFF_INDIRECT_CALL
        if self.require_no_unbounded_recursion:
            mask |= CC_EFF_UNBOUNDED_RECURSION
        return mask

    def to_dict(self) -> dict[str, bool]:
        return {
            "require_zero_alloc": self.require_zero_alloc,
            "require_no_throw": self.require_no_throw,
            "require_no_indirect_call": self.require_no_indirect_call,
            "require_no_unbounded_recursion": self.require_no_unbounded_recursion,
        }

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> EffectPolicy:
        _require_exact_keys(
            data,
            {
                "require_zero_alloc",
                "require_no_throw",
                "require_no_indirect_call",
                "require_no_unbounded_recursion",
            },
            context="policy",
        )
        return cls(
            require_zero_alloc=_require_bool(data["require_zero_alloc"], "policy.require_zero_alloc"),
            require_no_throw=_require_bool(data["require_no_throw"], "policy.require_no_throw"),
            require_no_indirect_call=_require_bool(
                data["require_no_indirect_call"], "policy.require_no_indirect_call"
            ),
            require_no_unbounded_recursion=_require_bool(
                data["require_no_unbounded_recursion"], "policy.require_no_unbounded_recursion"
            ),
        )


PURE_EFFECTS = EffectFlags()
STRICT_REALTIME_POLICY = EffectPolicy()


@dataclass(frozen=True)
class Channel:
    src: int
    dst: int
    capacity: int
    send_cost: int

    def to_dict(self) -> dict[str, int]:
        return {
            "src": self.src,
            "dst": self.dst,
            "capacity": self.capacity,
            "send_cost": self.send_cost,
        }

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> Channel:
        _require_exact_keys(data, {"src", "dst", "capacity", "send_cost"}, context="channel")
        return cls(
            src=_require_nat(data["src"], "channel.src"),
            dst=_require_nat(data["dst"], "channel.dst"),
            capacity=_require_nat(data["capacity"], "channel.capacity"),
            send_cost=_require_nat(data["send_cost"], "channel.send_cost"),
        )


@dataclass(frozen=True)
class FarkasLinearPayload:
    rows: tuple[tuple[int, ...], ...]
    rhs: tuple[int, ...]
    multipliers: tuple[int, ...]
    objective: tuple[int, ...]
    bound: int
    kind: str = field(default="farkas_linear", init=False)

    def to_dict(self) -> dict[str, Any]:
        return {
            "kind": self.kind,
            "rows": [list(r) for r in self.rows],
            "rhs": list(self.rhs),
            "multipliers": list(self.multipliers),
            "objective": list(self.objective),
            "bound": self.bound,
        }

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> FarkasLinearPayload:
        _require_exact_keys(
            data, {"kind", "rows", "rhs", "multipliers", "objective", "bound"}, context="farkas_linear"
        )
        if not isinstance(data["rows"], list):
            raise SchemaValidationError("farkas_linear.rows: expected list")
        rows = tuple(
            tuple(_require_int(v, "farkas_linear.rows[i][j]") for v in row)
            for row in data["rows"]
            if isinstance(row, list)
        )
        if len(rows) != len(data["rows"]):
            raise SchemaValidationError("farkas_linear.rows: every row must be a list")
        rhs = tuple(_require_int(v, "farkas_linear.rhs[i]") for v in data["rhs"])
        lam = tuple(_require_int(v, "farkas_linear.multipliers[i]") for v in data["multipliers"])
        obj = tuple(_require_int(v, "farkas_linear.objective[i]") for v in data["objective"])
        bound = _require_int(data["bound"], "farkas_linear.bound")
        return cls(rows=rows, rhs=rhs, multipliers=lam, objective=obj, bound=bound)


@dataclass(frozen=True)
class OvershootAffinePayload:
    i0: int
    n: int
    stride: int
    step_cost: int
    bitwidth: int
    is_signed: bool
    early_break_possible: bool
    break_potential: int
    break_exit_cost: int
    claimed_bound: int
    kind: str = field(default="overshoot_affine", init=False)

    def to_dict(self) -> dict[str, Any]:
        return {
            "kind": self.kind,
            "i0": self.i0,
            "n": self.n,
            "stride": self.stride,
            "step_cost": self.step_cost,
            "bitwidth": self.bitwidth,
            "is_signed": self.is_signed,
            "early_break_possible": self.early_break_possible,
            "break_potential": self.break_potential,
            "break_exit_cost": self.break_exit_cost,
            "claimed_bound": self.claimed_bound,
        }

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> OvershootAffinePayload:
        _require_exact_keys(
            data,
            {
                "kind",
                "i0",
                "n",
                "stride",
                "step_cost",
                "bitwidth",
                "is_signed",
                "early_break_possible",
                "break_potential",
                "break_exit_cost",
                "claimed_bound",
            },
            context="overshoot_affine",
        )
        return cls(
            i0=_require_nat(data["i0"], "overshoot_affine.i0"),
            n=_require_nat(data["n"], "overshoot_affine.n"),
            stride=_require_nat(data["stride"], "overshoot_affine.stride"),
            step_cost=_require_nat(data["step_cost"], "overshoot_affine.step_cost"),
            bitwidth=_require_nat(data["bitwidth"], "overshoot_affine.bitwidth"),
            is_signed=_require_bool(data["is_signed"], "overshoot_affine.is_signed"),
            early_break_possible=_require_bool(
                data["early_break_possible"], "overshoot_affine.early_break_possible"
            ),
            break_potential=_require_int(data["break_potential"], "overshoot_affine.break_potential"),
            break_exit_cost=_require_nat(data["break_exit_cost"], "overshoot_affine.break_exit_cost"),
            claimed_bound=_require_nat(data["claimed_bound"], "overshoot_affine.claimed_bound"),
        )


@dataclass(frozen=True)
class Degree2TriangularPayload:
    n: int
    step_cost: int
    scale: int
    claimed_bound: int
    kind: str = field(default="degree2_triangular", init=False)

    def to_dict(self) -> dict[str, Any]:
        return {
            "kind": self.kind,
            "n": self.n,
            "step_cost": self.step_cost,
            "scale": self.scale,
            "claimed_bound": self.claimed_bound,
        }

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> Degree2TriangularPayload:
        _require_exact_keys(
            data, {"kind", "n", "step_cost", "scale", "claimed_bound"}, context="degree2_triangular"
        )
        return cls(
            n=_require_nat(data["n"], "degree2_triangular.n"),
            step_cost=_require_nat(data["step_cost"], "degree2_triangular.step_cost"),
            scale=_require_nat(data["scale"], "degree2_triangular.scale"),
            claimed_bound=_require_nat(data["claimed_bound"], "degree2_triangular.claimed_bound"),
        )


@dataclass(frozen=True)
class TwoPhasePayload:
    x0: int
    limit_n: int
    step_cost0: int
    step_cost1: int
    flip_cost: int
    phi0_at_flip: int
    phi1_at_flip: int
    reverse_flip_allowed: bool
    phi1_at_rev_flip: int
    phi0_at_rev_flip: int
    claimed_bound: int
    kind: str = field(default="two_phase", init=False)

    def to_dict(self) -> dict[str, Any]:
        return {
            "kind": self.kind,
            "x0": self.x0,
            "limit_n": self.limit_n,
            "step_cost0": self.step_cost0,
            "step_cost1": self.step_cost1,
            "flip_cost": self.flip_cost,
            "phi0_at_flip": self.phi0_at_flip,
            "phi1_at_flip": self.phi1_at_flip,
            "reverse_flip_allowed": self.reverse_flip_allowed,
            "phi1_at_rev_flip": self.phi1_at_rev_flip,
            "phi0_at_rev_flip": self.phi0_at_rev_flip,
            "claimed_bound": self.claimed_bound,
        }

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> TwoPhasePayload:
        _require_exact_keys(
            data,
            {
                "kind",
                "x0",
                "limit_n",
                "step_cost0",
                "step_cost1",
                "flip_cost",
                "phi0_at_flip",
                "phi1_at_flip",
                "reverse_flip_allowed",
                "phi1_at_rev_flip",
                "phi0_at_rev_flip",
                "claimed_bound",
            },
            context="two_phase",
        )
        return cls(
            x0=_require_nat(data["x0"], "two_phase.x0"),
            limit_n=_require_nat(data["limit_n"], "two_phase.limit_n"),
            step_cost0=_require_nat(data["step_cost0"], "two_phase.step_cost0"),
            step_cost1=_require_nat(data["step_cost1"], "two_phase.step_cost1"),
            flip_cost=_require_nat(data["flip_cost"], "two_phase.flip_cost"),
            phi0_at_flip=_require_int(data["phi0_at_flip"], "two_phase.phi0_at_flip"),
            phi1_at_flip=_require_int(data["phi1_at_flip"], "two_phase.phi1_at_flip"),
            reverse_flip_allowed=_require_bool(
                data["reverse_flip_allowed"], "two_phase.reverse_flip_allowed"
            ),
            phi1_at_rev_flip=_require_int(data["phi1_at_rev_flip"], "two_phase.phi1_at_rev_flip"),
            phi0_at_rev_flip=_require_int(data["phi0_at_rev_flip"], "two_phase.phi0_at_rev_flip"),
            claimed_bound=_require_nat(data["claimed_bound"], "two_phase.claimed_bound"),
        )


@dataclass(frozen=True)
class HalvingLogPayload:
    v0: int
    divisor: int
    step_cost: int
    guard_min: int
    is_signed_shift: bool
    initial_signed_val: int
    claimed_bound: int
    kind: str = field(default="halving_log", init=False)

    def to_dict(self) -> dict[str, Any]:
        return {
            "kind": self.kind,
            "v0": self.v0,
            "divisor": self.divisor,
            "step_cost": self.step_cost,
            "guard_min": self.guard_min,
            "is_signed_shift": self.is_signed_shift,
            "initial_signed_val": self.initial_signed_val,
            "claimed_bound": self.claimed_bound,
        }

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> HalvingLogPayload:
        _require_exact_keys(
            data,
            {
                "kind",
                "v0",
                "divisor",
                "step_cost",
                "guard_min",
                "is_signed_shift",
                "initial_signed_val",
                "claimed_bound",
            },
            context="halving_log",
        )
        return cls(
            v0=_require_nat(data["v0"], "halving_log.v0"),
            divisor=_require_nat(data["divisor"], "halving_log.divisor"),
            step_cost=_require_nat(data["step_cost"], "halving_log.step_cost"),
            guard_min=_require_int(data["guard_min"], "halving_log.guard_min"),
            is_signed_shift=_require_bool(data["is_signed_shift"], "halving_log.is_signed_shift"),
            initial_signed_val=_require_int(
                data["initial_signed_val"], "halving_log.initial_signed_val"
            ),
            claimed_bound=_require_nat(data["claimed_bound"], "halving_log.claimed_bound"),
        )


@dataclass(frozen=True)
class CoreFiPipelinePayload:
    num_nodes: int
    node_wcets: tuple[int, ...]
    channels: tuple[Channel, ...]
    ranks: tuple[int, ...]
    latencies: tuple[int, ...]
    claimed_bound: int
    kind: str = field(default="corefi_pipeline", init=False)

    def to_dict(self) -> dict[str, Any]:
        return {
            "kind": self.kind,
            "num_nodes": self.num_nodes,
            "node_wcets": list(self.node_wcets),
            "channels": [ch.to_dict() for ch in self.channels],
            "ranks": list(self.ranks),
            "latencies": list(self.latencies),
            "claimed_bound": self.claimed_bound,
        }

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> CoreFiPipelinePayload:
        _require_exact_keys(
            data,
            {"kind", "num_nodes", "node_wcets", "channels", "ranks", "latencies", "claimed_bound"},
            context="corefi_pipeline",
        )
        return cls(
            num_nodes=_require_nat(data["num_nodes"], "corefi_pipeline.num_nodes"),
            node_wcets=tuple(_require_nat(v, "corefi_pipeline.node_wcets[i]") for v in data["node_wcets"]),
            channels=tuple(Channel.from_dict(ch) for ch in data["channels"]),
            ranks=tuple(_require_nat(v, "corefi_pipeline.ranks[i]") for v in data["ranks"]),
            latencies=tuple(_require_nat(v, "corefi_pipeline.latencies[i]") for v in data["latencies"]),
            claimed_bound=_require_nat(data["claimed_bound"], "corefi_pipeline.claimed_bound"),
        )


CertPayload = (
    FarkasLinearPayload
    | OvershootAffinePayload
    | Degree2TriangularPayload
    | TwoPhasePayload
    | HalvingLogPayload
    | CoreFiPipelinePayload
)


def payload_from_dict(data: dict[str, Any]) -> CertPayload:
    if not isinstance(data, dict) or "kind" not in data:
        raise SchemaValidationError("payload: missing 'kind'")
    kind = data["kind"]
    if kind == "farkas_linear":
        return FarkasLinearPayload.from_dict(data)
    if kind == "overshoot_affine":
        return OvershootAffinePayload.from_dict(data)
    if kind == "degree2_triangular":
        return Degree2TriangularPayload.from_dict(data)
    if kind == "two_phase":
        return TwoPhasePayload.from_dict(data)
    if kind == "halving_log":
        return HalvingLogPayload.from_dict(data)
    if kind == "corefi_pipeline":
        return CoreFiPipelinePayload.from_dict(data)
    raise SchemaValidationError(f"payload: unsupported kind '{kind}'")


@dataclass(frozen=True)
class CostCert:
    payload: CertPayload
    effects: EffectFlags = PURE_EFFECTS
    policy: EffectPolicy = STRICT_REALTIME_POLICY

    def to_dict(self) -> dict[str, Any]:
        return {
            "effects": self.effects.to_dict(),
            "policy": self.policy.to_dict(),
            "payload": self.payload.to_dict(),
        }

    def canonical_bytes(self) -> bytes:
        text = json.dumps(self.to_dict(), sort_keys=True, separators=(",", ":"))
        return text.encode("utf-8")

    def sha256(self) -> str:
        return hashlib.sha256(self.canonical_bytes()).hexdigest()

    def to_signed_dict(self) -> dict[str, Any]:
        d = self.to_dict()
        d["sha256"] = self.sha256()
        return d

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> CostCert:
        _require_exact_keys(
            data,
            required={"effects", "policy", "payload"},
            optional={"sha256"},
            context="certificate",
        )
        cert = cls(
            payload=payload_from_dict(data["payload"]),
            effects=EffectFlags.from_dict(data["effects"]),
            policy=EffectPolicy.from_dict(data["policy"]),
        )
        if "sha256" in data:
            digest = data["sha256"]
            if not isinstance(digest, str) or digest != cert.sha256():
                raise SchemaValidationError(
                    f"certificate: SHA-256 digest mismatch (got {digest!r}, expected {cert.sha256()!r})"
                )
        return cert


@dataclass(frozen=True)
class LoopSpecIR:
    """Extracted loop IR from C/C++ or Python frontends prior to untrusted synthesis."""

    kind: str  # "overshoot_affine" | "degree2_triangular" | "two_phase" | "halving_log" | "straight_line"
    params: dict[str, Any]


@dataclass(frozen=True)
class FunctionIR:
    """Self-contained CostIR for a parsed C/C++ or Python real-time function."""

    name: str
    language: str  # "c" | "python"
    loops: tuple[LoopSpecIR, ...]
    base_ops: int
    effects: EffectFlags
    callees: tuple[str, ...] = ()
    source_sha256: str = ""
