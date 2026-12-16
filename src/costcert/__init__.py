"""CostCert v1.0.0 — Proof-Carrying WCET, Overshoot-Safe Farkas/Degree-2/2-Phase/Halving & CoreFi Certifier."""

from __future__ import annotations

from costcert.checker import CheckResult, check_cert_dict_strict, check_cert_python
from costcert.corefi_pipeline import (
    CoreFiCertification,
    DropOnFullRingBuffer,
    PipelineChannelSpec,
    PipelineStage,
    certify_corefi_pipeline,
)
from costcert.dred_cache import (
    CallGraphCycleError,
    DRedCallGraphCache,
    DRedUpdateStats,
    find_call_graph_cycles,
)
from costcert.frontend_c import execute_loop_ir_instrumented, parse_c_function
from costcert.frontend_py import CostCertViolationError, bounded, parse_python_source
from costcert.ir import (
    PURE_EFFECTS,
    STRICT_REALTIME_POLICY,
    Channel,
    CoreFiPipelinePayload,
    CostCert,
    Degree2TriangularPayload,
    EffectFlags,
    EffectPolicy,
    FarkasLinearPayload,
    FunctionIR,
    HalvingLogPayload,
    LoopSpecIR,
    OvershootAffinePayload,
    SchemaValidationError,
    TwoPhasePayload,
)
from costcert.mcp_adapter import handle_jsonrpc_request
from costcert.native_bridge import NativeCostCertCore, build_native_dll, get_native_core
from costcert.shim import CertificationReceipt, certify_c, certify_pipeline, verify_certificate
from costcert.synthesizer import (
    SynthesisError,
    synthesize_corefi_pipeline,
    synthesize_degree2_triangular,
    synthesize_farkas_linear,
    synthesize_function_ir,
    synthesize_halving_log,
    synthesize_overshoot_affine,
    synthesize_two_phase,
)
from costcert.verify import verify_golden_sha256, verify_golden_vectors_4way

__version__ = "1.0.0"

__all__ = [
    "PURE_EFFECTS",
    "STRICT_REALTIME_POLICY",
    "CallGraphCycleError",
    "CertificationReceipt",
    "Channel",
    "CheckResult",
    "CoreFiCertification",
    "CoreFiPipelinePayload",
    "CostCert",
    "CostCertViolationError",
    "DRedCallGraphCache",
    "DRedUpdateStats",
    "Degree2TriangularPayload",
    "DropOnFullRingBuffer",
    "EffectFlags",
    "EffectPolicy",
    "FarkasLinearPayload",
    "FunctionIR",
    "HalvingLogPayload",
    "LoopSpecIR",
    "NativeCostCertCore",
    "OvershootAffinePayload",
    "PipelineChannelSpec",
    "PipelineStage",
    "SchemaValidationError",
    "SynthesisError",
    "TwoPhasePayload",
    "__version__",
    "bounded",
    "build_native_dll",
    "certify_c",
    "certify_corefi_pipeline",
    "certify_pipeline",
    "check_cert_dict_strict",
    "check_cert_python",
    "execute_loop_ir_instrumented",
    "find_call_graph_cycles",
    "get_native_core",
    "handle_jsonrpc_request",
    "parse_c_function",
    "parse_python_source",
    "synthesize_corefi_pipeline",
    "synthesize_degree2_triangular",
    "synthesize_farkas_linear",
    "synthesize_function_ir",
    "synthesize_halving_log",
    "synthesize_overshoot_affine",
    "synthesize_two_phase",
    "verify_certificate",
    "verify_golden_sha256",
    "verify_golden_vectors_4way",
]
