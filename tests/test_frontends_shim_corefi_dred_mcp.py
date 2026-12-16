"""End-to-End Tests: C/Python Frontends, `@bounded`, CoreFi Pipelines, DRed Cache, CLI/MCP & 12-Attack Red-Team."""

from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path
from typing import Any, cast

import pytest

from bench.cohort_a_tacle_cmsis_parity import run_cohort_a
from bench.cohort_c_dred_and_redteam import run_cohort_c, run_redteam_12_attacks
from costcert.corefi_pipeline import DropOnFullRingBuffer, PipelineChannelSpec, PipelineStage
from costcert.dred_cache import CallGraphCycleError, DRedCallGraphCache
from costcert.frontend_py import CostCertViolationError, bounded
from costcert.ir import PURE_EFFECTS, FunctionIR
from costcert.mcp_adapter import handle_jsonrpc_request
from costcert.shim import certify_c, certify_pipeline, verify_certificate

REPO_ROOT = Path(__file__).resolve().parents[1]


def test_certify_c_all_classes_and_budget_enforcement() -> None:
    # Strided overshoot (i0=0, n=7, k=3 -> exact 3)
    rec = certify_c(
        """
        uint32_t stride3(const uint32_t *a) {
            uint32_t s = 0;
            for (uint32_t i = 0; i < 7; i += 3) { s += a[i]; }
            return s;
        }
        """,
        max_ops=3,
    )
    assert rec.accepted is True
    assert rec.certified_bound == 3
    assert rec.certificate is not None
    assert verify_certificate(rec.certificate.to_signed_dict())["accepted"] is True

    # Budget exceeded fails closed and raises when raise_on_fail=True
    with pytest.raises(CostCertViolationError):
        certify_c(
            """
            uint32_t stride3(const uint32_t *a) {
                uint32_t s = 0;
                for (uint32_t i = 0; i < 7; i += 3) { s += a[i]; }
                return s;
            }
            """,
            max_ops=2,
            raise_on_fail=True,
        )


def test_python_bounded_decorator_pass_and_reject() -> None:
    @bounded(max_ops=50, zero_alloc=True, bitwidth=64)
    def stride_sum(xs: tuple[int, ...]) -> int:
        acc = 0
        for i in range(0, 20, 3):
            acc += xs[i]
        return acc

    meta = cast(Any, stride_sum).__costcert__
    assert meta["status"] == "CERTIFIED"
    assert meta["certified_bound"] == 7  # ceil(20/3) == 7
    assert stride_sum(tuple(range(20))) == sum(range(0, 20, 3))

    @bounded(max_ops=200, zero_alloc=True, bitwidth=64)
    def tri_count() -> int:
        c = 0
        for i in range(16):
            for j in range(i):
                c += j
        return c

    assert cast(Any, tri_count).__costcert__["certified_bound"] == 120

    @bounded(max_ops=25, zero_alloc=True, bitwidth=64)
    def halving_count() -> int:
        v = 1024
        c = 0
        while v >= 1:
            c += 1
            v >>= 1
        return c

    assert cast(Any, halving_count).__costcert__["certified_bound"] == 22  # 2 ops * 11 steps

    # Reject hidden heap allocation under zero_alloc=True
    with pytest.raises(CostCertViolationError):

        @bounded(max_ops=100, zero_alloc=True)
        def bad_alloc(arr: list[int]) -> int:
            for i in range(5):
                arr.append(i)
            return len(arr)

    # Reject raise under no_throw=True
    with pytest.raises(CostCertViolationError):

        @bounded(max_ops=100, no_throw=True)
        def bad_throw() -> int:
            for _i in range(5):
                raise ValueError("forbidden")
            return 0


def test_corefi_ring_buffer_and_pipeline_certification() -> None:
    rb = DropOnFullRingBuffer(capacity=2)
    assert rb.push_drop() is True
    assert rb.push_drop() is True
    assert rb.push_drop() is False  # drop-on-full, never blocks
    assert rb.dropped == 1
    assert rb.blocking_waits == 0
    assert rb.pop_nonblock() is True

    stages = [
        PipelineStage("ingest", 10),
        PipelineStage("fft", 25),
        PipelineStage("crc", 15),
        PipelineStage("emit", 12),
    ]
    channels = [
        PipelineChannelSpec("ingest", "fft", capacity=8, send_cost=2),
        PipelineChannelSpec("ingest", "crc", capacity=8, send_cost=2),
        PipelineChannelSpec("fft", "emit", capacity=8, send_cost=3),
        PipelineChannelSpec("crc", "emit", capacity=8, send_cost=3),
    ]
    res = certify_pipeline(stages, channels, max_e2e_latency=60)
    assert res.accepted is True
    assert res.e2e_latency_bound == 52

    res_over = certify_pipeline(stages, channels, max_e2e_latency=50)
    assert res_over.accepted is False


def test_dred_self_recursion_and_mutual_recursion_rejected() -> None:
    cg = DRedCallGraphCache(use_native=True)
    with pytest.raises(CallGraphCycleError):
        cg.certify_all([FunctionIR("self_rec", "c", (), 1, PURE_EFFECTS, ("self_rec",), "h0")])
    with pytest.raises(CallGraphCycleError):
        cg.certify_all(
            [
                FunctionIR("a", "c", (), 1, PURE_EFFECTS, ("b",), "h1"),
                FunctionIR("b", "c", (), 1, PURE_EFFECTS, ("a",), "h2"),
            ]
        )


def test_cli_and_mcp_jsonrpc_strict_schema() -> None:
    # CLI verify-golden
    proc = subprocess.run(
        [sys.executable, "-m", "costcert", "verify-golden"],
        cwd=str(REPO_ROOT),
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc.returncode == 0, proc.stderr
    data = json.loads(proc.stdout)
    assert data["all_passed"] is True

    # MCP initialize + tools/list + valid call
    r_init = handle_jsonrpc_request({"jsonrpc": "2.0", "id": 1, "method": "initialize"})
    assert r_init["result"]["serverInfo"]["name"] == "costcert-mcp"

    r_list = handle_jsonrpc_request({"jsonrpc": "2.0", "id": 2, "method": "tools/list"})
    assert len(r_list["result"]["tools"]) == 4

    r_gold = handle_jsonrpc_request(
        {
            "jsonrpc": "2.0",
            "id": 3,
            "method": "tools/call",
            "params": {"name": "costcert_verify_golden_vectors", "arguments": {"toolSummary": "Audit"}},
        }
    )
    assert r_gold["result"]["isError"] is False
    assert r_gold["result"]["structuredContent"]["accepted"] is True

    # Unknown key rejected fail-closed (-32602)
    r_bad = handle_jsonrpc_request(
        {
            "jsonrpc": "2.0",
            "id": 4,
            "method": "tools/call",
            "params": {"name": "costcert_verify_golden_vectors", "arguments": {"evil_key": 1}},
        }
    )
    assert r_bad["error"]["code"] == -32602

    # Unknown method rejected (-32601)
    r_meth = handle_jsonrpc_request({"jsonrpc": "2.0", "id": 5, "method": "unknown/method"})
    assert r_meth["error"]["code"] == -32601


def test_cohort_a_24_kernels_and_cohort_c_12_redteam_and_dred() -> None:
    ca = run_cohort_a()
    assert ca["all_passed"] is True
    assert ca["canonical_kernels"]["certified"] == 24
    assert ca["canonical_kernels"]["sound_live"] == 24

    rt = run_redteam_12_attacks()
    assert rt["all_blocked"] is True
    assert rt["blocked_count"] == 12

    cc = run_cohort_c()
    assert cc["all_passed"] is True
    assert cc["dred_scaling"]["graph_32"]["stale_cert_count"] == 0
    assert cc["dred_scaling"]["graph_64"]["stale_cert_count"] == 0
