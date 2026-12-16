"""CostCert v1.0.0 — Zero-Dependency CLI & Strict Fail-Closed MCP JSON-RPC 2.0 Adapter.

Enforces strict schema validation (rejects unknown JSON keys fail-closed, allowing only
standard MCP `_meta`/`toolSummary` metadata fields) and routes every certification or
verification request through the dual Python + C++20/AVX-512F kernel checker.
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path
from typing import Any

from costcert.corefi_pipeline import PipelineChannelSpec, PipelineStage
from costcert.ir import PURE_EFFECTS, EffectFlags, SchemaValidationError
from costcert.shim import certify_c, certify_pipeline, verify_certificate
from costcert.verify import verify_golden_vectors_4way

_MCP_META_KEYS = frozenset({"_meta", "toolSummary"})

MCP_TOOLS: list[dict[str, Any]] = [
    {
        "name": "costcert_certify_c",
        "description": "Synthesize and dual-verify a proof-carrying WCET & Effect Purity certificate for a C/C++ real-time function.",
        "inputSchema": {
            "type": "object",
            "additionalProperties": False,
            "required": ["source"],
            "properties": {
                "source": {"type": "string"},
                "max_ops": {"type": "integer", "minimum": 0},
                "zero_alloc": {"type": "boolean"},
                "no_throw": {"type": "boolean"},
                "no_indirect_call": {"type": "boolean"},
                "no_unbounded_recursion": {"type": "boolean"},
                "bitwidth": {"type": "integer", "enum": [0, 32, 64]},
                "constants": {"type": "object"},
            },
        },
    },
    {
        "name": "costcert_certify_pipeline",
        "description": "Certify a CoreFi drop-on-full bounded shared-memory ring-buffer pipeline DAG and compute tropical (max,+) critical-path WCET.",
        "inputSchema": {
            "type": "object",
            "additionalProperties": False,
            "required": ["stages", "channels"],
            "properties": {
                "stages": {"type": "array"},
                "channels": {"type": "array"},
                "max_e2e_latency": {"type": "integer", "minimum": 0},
                "zero_alloc": {"type": "boolean"},
            },
        },
    },
    {
        "name": "costcert_verify_certificate",
        "description": "Verify a CostCert JSON certificate strictly fail-closed across Python and C++20/AVX-512F DLL with SHA-256 tamper check.",
        "inputSchema": {
            "type": "object",
            "additionalProperties": False,
            "required": ["certificate"],
            "properties": {
                "certificate": {"type": "object"},
            },
        },
    },
    {
        "name": "costcert_verify_golden_vectors",
        "description": "Run 4-way semantic-fidelity parity verification (Lean 4.37.0 <-> C++20/AVX-512F DLL <-> Python <-> Live Step Counter).",
        "inputSchema": {
            "type": "object",
            "additionalProperties": False,
            "properties": {},
        },
    },
]


def _check_keys(obj: Any, required: set[str], optional: set[str], context: str) -> dict[str, Any]:
    if not isinstance(obj, dict):
        raise SchemaValidationError(f"{context}: expected JSON object")
    allowed = required | optional | _MCP_META_KEYS
    unknown = set(obj.keys()) - allowed
    if unknown:
        raise SchemaValidationError(f"{context}: unknown keys rejected fail-closed: {sorted(unknown)}")
    missing = required - set(obj.keys())
    if missing:
        raise SchemaValidationError(f"{context}: missing required keys: {sorted(missing)}")
    return obj


def _dispatch_tool(name: str, raw_args: Any) -> dict[str, Any]:
    args = raw_args if raw_args is not None else {}
    if name == "costcert_certify_c":
        a = _check_keys(
            args,
            required={"source"},
            optional={
                "max_ops",
                "zero_alloc",
                "no_throw",
                "no_indirect_call",
                "no_unbounded_recursion",
                "bitwidth",
                "constants",
            },
            context="costcert_certify_c",
        )
        if not isinstance(a["source"], str):
            raise SchemaValidationError("costcert_certify_c.source: expected str")
        receipt = certify_c(
            a["source"],
            max_ops=a.get("max_ops"),
            zero_alloc=bool(a.get("zero_alloc", True)),
            no_throw=bool(a.get("no_throw", True)),
            no_indirect_call=bool(a.get("no_indirect_call", True)),
            no_unbounded_recursion=bool(a.get("no_unbounded_recursion", True)),
            bitwidth=int(a.get("bitwidth", 32)),
            constants=a.get("constants"),
        )
        return receipt.to_dict()

    if name == "costcert_certify_pipeline":
        a = _check_keys(
            args,
            required={"stages", "channels"},
            optional={"max_e2e_latency", "zero_alloc"},
            context="costcert_certify_pipeline",
        )
        if not isinstance(a["stages"], list) or not isinstance(a["channels"], list):
            raise SchemaValidationError("costcert_certify_pipeline: stages and channels must be lists")
        stages: list[PipelineStage] = []
        for idx, st in enumerate(a["stages"]):
            st_d = _check_keys(st, {"name", "wcet"}, {"effects"}, f"stages[{idx}]")
            eff = EffectFlags.from_dict(st_d["effects"]) if "effects" in st_d else PURE_EFFECTS
            stages.append(PipelineStage(name=str(st_d["name"]), wcet=int(st_d["wcet"]), effects=eff))
        channels: list[PipelineChannelSpec] = []
        for idx, ch in enumerate(a["channels"]):
            ch_d = _check_keys(ch, {"src", "dst"}, {"capacity", "send_cost"}, f"channels[{idx}]")
            channels.append(
                PipelineChannelSpec(
                    src=str(ch_d["src"]),
                    dst=str(ch_d["dst"]),
                    capacity=int(ch_d.get("capacity", 8)),
                    send_cost=int(ch_d.get("send_cost", 1)),
                )
            )
        res = certify_pipeline(
            stages,
            channels,
            max_e2e_latency=a.get("max_e2e_latency"),
            zero_alloc=bool(a.get("zero_alloc", True)),
        )
        return {
            "accepted": res.accepted,
            "e2e_latency_bound": res.e2e_latency_bound,
            "stage_ranks": res.stage_ranks,
            "stage_latencies": res.stage_latencies,
            "reason": res.reason,
            "certificate": res.certificate.to_signed_dict() if res.certificate is not None else None,
        }

    if name == "costcert_verify_certificate":
        a = _check_keys(args, required={"certificate"}, optional=set(), context="costcert_verify_certificate")
        return verify_certificate(a["certificate"])

    if name == "costcert_verify_golden_vectors":
        _check_keys(args, required=set(), optional=set(), context="costcert_verify_golden_vectors")
        summary = verify_golden_vectors_4way()
        return {
            "accepted": bool(summary["all_passed"]),
            "vector_count": summary["vector_count"],
            "mismatch_count": summary["mismatch_count"],
            "sha256_parity": summary["sha256_parity"],
            "native_avx512f": summary["native_avx512f"],
        }

    raise SchemaValidationError(f"Unknown MCP tool: {name!r}")


def handle_jsonrpc_request(request: dict[str, Any]) -> dict[str, Any]:
    """Handle one MCP JSON-RPC 2.0 request strictly fail-closed."""
    req_id = request.get("id") if isinstance(request, dict) else None
    try:
        req = _check_keys(request, {"jsonrpc", "method"}, {"id", "params"}, "jsonrpc_request")
        if req["jsonrpc"] != "2.0":
            raise SchemaValidationError(f"Unsupported jsonrpc version: {req['jsonrpc']!r}")
        method = req["method"]
        params = req.get("params", {})

        if method == "initialize":
            return {
                "jsonrpc": "2.0",
                "id": req_id,
                "result": {
                    "protocolVersion": "2024-11-05",
                    "serverInfo": {"name": "costcert-mcp", "version": "1.0.0"},
                    "capabilities": {"tools": {}},
                },
            }

        if method == "tools/list":
            return {
                "jsonrpc": "2.0",
                "id": req_id,
                "result": {"tools": MCP_TOOLS},
            }

        if method == "tools/call":
            p = _check_keys(params, {"name"}, {"arguments"}, "tools/call.params")
            result_obj = _dispatch_tool(str(p["name"]), p.get("arguments", {}))
            is_err = not bool(result_obj.get("accepted", False))
            return {
                "jsonrpc": "2.0",
                "id": req_id,
                "result": {
                    "isError": is_err,
                    "content": [{"type": "text", "text": json.dumps(result_obj, sort_keys=True)}],
                    "structuredContent": result_obj,
                },
            }

        return {
            "jsonrpc": "2.0",
            "id": req_id,
            "error": {"code": -32601, "message": f"Method not found: {method}"},
        }
    except SchemaValidationError as exc:
        return {
            "jsonrpc": "2.0",
            "id": req_id,
            "error": {"code": -32602, "message": f"Fail-closed schema error: {exc}"},
        }
    except Exception as exc:  # noqa: BLE001
        return {
            "jsonrpc": "2.0",
            "id": req_id,
            "error": {"code": -32603, "message": f"Internal error: {exc}"},
        }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(prog="costcert", description="CostCert v1.0.0 Proof-Carrying WCET CLI & MCP Adapter")
    sub = parser.add_subparsers(dest="command", required=True)

    sub.add_parser("verify-golden", help="Run 4-way semantic-fidelity verification on golden_vectors.json")

    p_c = sub.add_parser("certify-c", help="Certify a C/C++ real-time source file")
    p_c.add_argument("path", type=Path)
    p_c.add_argument("--max-ops", type=int, default=None)
    p_c.add_argument("--bitwidth", type=int, default=32)

    p_v = sub.add_parser("verify-cert", help="Verify a CostCert JSON certificate file")
    p_v.add_argument("path", type=Path)

    sub.add_parser("mcp-stdio", help="Run line-delimited MCP JSON-RPC 2.0 over stdio")

    ns = parser.parse_args(argv)
    if ns.command == "verify-golden":
        summary = verify_golden_vectors_4way()
        print(json.dumps(summary, indent=2))
        return 0 if summary["all_passed"] else 1

    if ns.command == "certify-c":
        src = ns.path.read_text(encoding="utf-8")
        receipt = certify_c(src, max_ops=ns.max_ops, bitwidth=ns.bitwidth)
        print(json.dumps(receipt.to_dict(), indent=2))
        return 0 if receipt.accepted else 1

    if ns.command == "verify-cert":
        raw = json.loads(ns.path.read_text(encoding="utf-8"))
        res = verify_certificate(raw)
        print(json.dumps(res, indent=2))
        return 0 if res["accepted"] else 1

    if ns.command == "mcp-stdio":
        for line in sys.stdin:
            text = line.strip()
            if not text:
                continue
            try:
                req = json.loads(text)
            except json.JSONDecodeError as exc:
                resp = {"jsonrpc": "2.0", "id": None, "error": {"code": -32700, "message": str(exc)}}
            else:
                resp = handle_jsonrpc_request(req)
            sys.stdout.write(json.dumps(resp, separators=(",", ":")) + "\n")
            sys.stdout.flush()
        return 0

    return 2


if __name__ == "__main__":
    raise SystemExit(main())
