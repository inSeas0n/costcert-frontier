"""CostCert v1.0.0 — CoreFi Drop-on-Full Bounded Ring-Buffer Pipeline Certifier & Simulator.

Certifies acyclic multi-component real-time pipelines connected by non-blocking
drop-on-full bounded shared-memory ring buffers (`CC5`, closing `BUG5`), computing
topological ranks, exact tropical `(max, +)` end-to-end latency bounds, and 4-way
verified `CostCert(CoreFiPipelinePayload)` receipts.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any

from costcert.checker import CheckResult, check_cert_python
from costcert.ir import (
    PURE_EFFECTS,
    STRICT_REALTIME_POLICY,
    Channel,
    CoreFiPipelinePayload,
    CostCert,
    EffectFlags,
    EffectPolicy,
)
from costcert.native_bridge import get_native_core
from costcert.synthesizer import SynthesisError, synthesize_corefi_pipeline


@dataclass(frozen=True)
class PipelineStage:
    name: str
    wcet: int
    effects: EffectFlags = PURE_EFFECTS


@dataclass(frozen=True)
class PipelineChannelSpec:
    src: str
    dst: str
    capacity: int = 8
    send_cost: int = 1


@dataclass(frozen=True)
class CoreFiCertification:
    accepted: bool
    e2e_latency_bound: int
    stage_ranks: dict[str, int]
    stage_latencies: dict[str, int]
    certificate: CostCert | None
    python_check: CheckResult | None
    native_check: CheckResult | None
    reason: str


class DropOnFullRingBuffer:
    """Non-blocking bounded shared-memory ring buffer mirroring Lean `RingBuf.pushDrop`."""

    def __init__(self, capacity: int) -> None:
        if capacity < 1:
            raise ValueError("CoreFi ring buffer capacity must be >= 1")
        self.capacity = capacity
        self.count = 0
        self.dropped = 0
        self.blocking_waits = 0

    def push_drop(self) -> bool:
        if self.count < self.capacity:
            self.count += 1
            return True
        self.dropped += 1
        return False

    def pop_nonblock(self) -> bool:
        if self.count > 0:
            self.count -= 1
            return True
        return False


def certify_corefi_pipeline(
    stages: list[PipelineStage],
    channels: list[PipelineChannelSpec],
    *,
    policy: EffectPolicy = STRICT_REALTIME_POLICY,
    use_native: bool = True,
) -> CoreFiCertification:
    """Certify a CoreFi drop-on-full pipeline fail-closed across Python + C++20/AVX-512F DLL."""
    if not stages:
        return CoreFiCertification(False, 0, {}, {}, None, None, None, "Pipeline must have >= 1 stage")

    name_to_idx: dict[str, int] = {}
    combined_effects = PURE_EFFECTS
    for idx, st in enumerate(stages):
        if st.name in name_to_idx:
            return CoreFiCertification(False, 0, {}, {}, None, None, None, f"Duplicate stage name: {st.name}")
        if st.wcet < 0:
            return CoreFiCertification(False, 0, {}, {}, None, None, None, f"Negative WCET on stage {st.name}")
        name_to_idx[st.name] = idx
        combined_effects = combined_effects.union(st.effects)

    ir_channels: list[Channel] = []
    for ch in channels:
        if ch.src not in name_to_idx or ch.dst not in name_to_idx:
            return CoreFiCertification(
                False, 0, {}, {}, None, None, None, f"Unknown stage in channel {ch.src}->{ch.dst}"
            )
        ir_channels.append(
            Channel(
                src=name_to_idx[ch.src],
                dst=name_to_idx[ch.dst],
                capacity=ch.capacity,
                send_cost=ch.send_cost,
            )
        )

    try:
        cert = synthesize_corefi_pipeline(
            node_wcets=[s.wcet for s in stages],
            channels=ir_channels,
            effects=combined_effects,
            policy=policy,
        )
    except SynthesisError as exc:
        return CoreFiCertification(False, 0, {}, {}, None, None, None, str(exc))

    py_chk = check_cert_python(cert)
    nat_chk = get_native_core().check_cert(cert) if use_native else None
    if not py_chk.accepted:
        return CoreFiCertification(False, 0, {}, {}, cert, py_chk, nat_chk, py_chk.reason)
    if nat_chk is not None and (not nat_chk.accepted or nat_chk.computed_bound != py_chk.computed_bound):
        return CoreFiCertification(False, 0, {}, {}, cert, py_chk, nat_chk, f"Native parity failure: {nat_chk.reason}")

    assert isinstance(cert.payload, CoreFiPipelinePayload)
    rank_map = {st.name: cert.payload.ranks[i] for i, st in enumerate(stages)}
    lat_map = {st.name: cert.payload.latencies[i] for i, st in enumerate(stages)}
    return CoreFiCertification(
        accepted=True,
        e2e_latency_bound=py_chk.computed_bound,
        stage_ranks=rank_map,
        stage_latencies=lat_map,
        certificate=cert,
        python_check=py_chk,
        native_check=nat_chk,
        reason="CERTIFIED_COREFI_DAG",
    )


def simulate_corefi_pipeline_instrumented(payload: CoreFiPipelinePayload) -> dict[str, Any]:
    """Simulate a drop-on-full pipeline execution in topological order and observe critical-path latency."""
    order = sorted(range(payload.num_nodes), key=lambda u: payload.ranks[u])
    buffers = [DropOnFullRingBuffer(max(1, ch.capacity)) for ch in payload.channels]
    incoming: list[list[tuple[int, Channel]]] = [[] for _ in range(payload.num_nodes)]
    outgoing: list[list[tuple[int, Channel]]] = [[] for _ in range(payload.num_nodes)]
    for idx, ch in enumerate(payload.channels):
        incoming[ch.dst].append((idx, ch))
        outgoing[ch.src].append((idx, ch))

    arrival = [0] * payload.num_nodes
    total_blocking_waits = 0
    for u in order:
        start_time = 0
        for idx, ch in incoming[u]:
            buffers[idx].pop_nonblock()
            total_blocking_waits += buffers[idx].blocking_waits
            cand = arrival[ch.src] + ch.send_cost
            if cand > start_time:
                start_time = cand
        arrival[u] = start_time + payload.node_wcets[u]
        for idx, _ch in outgoing[u]:
            buffers[idx].push_drop()
            total_blocking_waits += buffers[idx].blocking_waits

    observed_e2e = max(arrival, default=0)
    return {
        "terminated": True,
        "observed_cost": observed_e2e,
        "blocking_waits": total_blocking_waits,
        "stage_arrivals": arrival,
    }
