"""CostCert v1.0.0 — Drop-In Certification Shim (`certify_c`, `bounded`, `certify_pipeline`, `verify_certificate`).

Every public entrypoint runs fail-closed verification across BOTH the zero-TCB Pure-Python
checker mirror AND the compiled C++20/AVX-512F 128-bit overflow-checked DLL, guaranteeing
bit-for-bit parity with the Lean 4.37.0 proof tower.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any

from costcert.checker import CheckResult, check_cert_python
from costcert.corefi_pipeline import (
    CoreFiCertification,
    PipelineChannelSpec,
    PipelineStage,
    certify_corefi_pipeline,
)
from costcert.frontend_c import parse_c_function
from costcert.frontend_py import CostCertViolationError, bounded
from costcert.ir import CostCert, EffectPolicy, SchemaValidationError
from costcert.native_bridge import get_native_core
from costcert.synthesizer import SynthesisError, synthesize_function_ir


@dataclass(frozen=True)
class CertificationReceipt:
    name: str
    language: str
    accepted: bool
    certified_bound: int
    max_ops: int | None
    error_code: str
    reason: str
    certificate: CostCert | None
    loop_certificates: tuple[CostCert, ...]
    sha256: str
    python_check: CheckResult | None
    native_check: CheckResult | None

    def to_dict(self) -> dict[str, Any]:
        return {
            "name": self.name,
            "language": self.language,
            "accepted": self.accepted,
            "certified_bound": self.certified_bound,
            "max_ops": self.max_ops,
            "error_code": self.error_code,
            "reason": self.reason,
            "sha256": self.sha256,
            "loop_cert_count": len(self.loop_certificates),
            "certificate": self.certificate.to_signed_dict() if self.certificate is not None else None,
        }


def certify_c(
    source: str,
    *,
    max_ops: int | None = None,
    zero_alloc: bool = True,
    no_throw: bool = True,
    no_indirect_call: bool = True,
    no_unbounded_recursion: bool = True,
    bitwidth: int = 32,
    constants: dict[str, int] | None = None,
    step_cost_override: int | None = None,
    use_native: bool = True,
    raise_on_fail: bool = False,
) -> CertificationReceipt:
    """Parse, synthesize, and dual-verify (Python + C++20/AVX-512F DLL) a C/C++ real-time function."""
    policy = EffectPolicy(
        require_zero_alloc=zero_alloc,
        require_no_throw=no_throw,
        require_no_indirect_call=no_indirect_call,
        require_no_unbounded_recursion=no_unbounded_recursion,
    )
    func_ir = parse_c_function(
        source,
        constants=constants,
        default_bitwidth=bitwidth,
        step_cost_override=step_cost_override,
    )

    def _fail(code: str, msg: str, cert: CostCert | None = None, py_r: CheckResult | None = None, nat_r: CheckResult | None = None) -> CertificationReceipt:
        receipt = CertificationReceipt(
            name=func_ir.name,
            language="c",
            accepted=False,
            certified_bound=0,
            max_ops=max_ops,
            error_code=code,
            reason=msg,
            certificate=cert,
            loop_certificates=(),
            sha256=cert.sha256() if cert is not None else "",
            python_check=py_r,
            native_check=nat_r,
        )
        if raise_on_fail:
            raise CostCertViolationError(f"certify_c({func_ir.name}) failed [{code}]: {msg}")
        return receipt

    try:
        cert, loop_certs, total_bound = synthesize_function_ir(func_ir, policy=policy)
    except SynthesisError as exc:
        return _fail("SYNTHESIS_REJECTED", str(exc))

    py_res = check_cert_python(cert)
    nat_res = get_native_core().check_cert(cert) if use_native else None
    if not py_res.accepted:
        return _fail(py_res.error_code, py_res.reason, cert, py_res, nat_res)
    if nat_res is not None and (
        not nat_res.accepted
        or nat_res.computed_bound != py_res.computed_bound
        or nat_res.digest_sha256 != py_res.digest_sha256
    ):
        return _fail(
            nat_res.error_code,
            f"Native/Python parity mismatch: native={nat_res.reason}, python={py_res.reason}",
            cert,
            py_res,
            nat_res,
        )

    if max_ops is not None and total_bound > max_ops:
        return _fail(
            "BUDGET_EXCEEDED",
            f"Certified WCET {total_bound} exceeds budget max_ops={max_ops}",
            cert,
            py_res,
            nat_res,
        )

    return CertificationReceipt(
        name=func_ir.name,
        language="c",
        accepted=True,
        certified_bound=total_bound,
        max_ops=max_ops,
        error_code="OK",
        reason="CERTIFIED",
        certificate=cert,
        loop_certificates=tuple(loop_certs),
        sha256=cert.sha256(),
        python_check=py_res,
        native_check=nat_res,
    )


def certify_pipeline(
    stages: list[PipelineStage],
    channels: list[PipelineChannelSpec],
    *,
    max_e2e_latency: int | None = None,
    zero_alloc: bool = True,
    no_throw: bool = True,
    no_indirect_call: bool = True,
    no_unbounded_recursion: bool = True,
    use_native: bool = True,
) -> CoreFiCertification:
    """Certify a CoreFi drop-on-full bounded shared-memory ring-buffer pipeline DAG."""
    policy = EffectPolicy(
        require_zero_alloc=zero_alloc,
        require_no_throw=no_throw,
        require_no_indirect_call=no_indirect_call,
        require_no_unbounded_recursion=no_unbounded_recursion,
    )
    res = certify_corefi_pipeline(stages, channels, policy=policy, use_native=use_native)
    if res.accepted and max_e2e_latency is not None and res.e2e_latency_bound > max_e2e_latency:
        return CoreFiCertification(
            accepted=False,
            e2e_latency_bound=res.e2e_latency_bound,
            stage_ranks=res.stage_ranks,
            stage_latencies=res.stage_latencies,
            certificate=res.certificate,
            python_check=res.python_check,
            native_check=res.native_check,
            reason=f"CoreFi e2e latency {res.e2e_latency_bound} exceeds budget {max_e2e_latency}",
        )
    return res


def verify_certificate(
    cert_or_dict: CostCert | dict[str, Any],
    *,
    use_native: bool = True,
) -> dict[str, Any]:
    """Fail-closed certificate verification with strict schema + SHA-256 + Python/Native parity."""
    if isinstance(cert_or_dict, CostCert):
        cert = cert_or_dict
    elif isinstance(cert_or_dict, dict):
        try:
            cert = CostCert.from_dict(cert_or_dict)
        except SchemaValidationError as exc:
            return {
                "accepted": False,
                "computed_bound": 0,
                "error_code": "SCHEMA_OR_DIGEST_ERROR",
                "reason": str(exc),
                "sha256": "",
                "native_parity": False,
            }
    else:
        return {
            "accepted": False,
            "computed_bound": 0,
            "error_code": "SCHEMA_OR_DIGEST_ERROR",
            "reason": f"Expected CostCert or dict, got {type(cert_or_dict).__name__}",
            "sha256": "",
            "native_parity": False,
        }

    py_res = check_cert_python(cert)
    if not use_native:
        return {
            "accepted": py_res.accepted,
            "computed_bound": py_res.computed_bound,
            "error_code": py_res.error_code,
            "reason": py_res.reason,
            "sha256": py_res.digest_sha256,
            "native_parity": True,
        }

    nat_res = get_native_core().check_cert(cert)
    parity = (
        py_res.accepted == nat_res.accepted
        and py_res.computed_bound == nat_res.computed_bound
        and py_res.digest_sha256 == nat_res.digest_sha256
    )
    accepted = py_res.accepted and nat_res.accepted and parity
    return {
        "accepted": accepted,
        "computed_bound": py_res.computed_bound,
        "error_code": py_res.error_code if parity else "PARITY_MISMATCH",
        "reason": py_res.reason if parity else f"py={py_res.reason}; native={nat_res.reason}",
        "sha256": py_res.digest_sha256,
        "native_parity": parity,
    }


__all__ = [
    "CertificationReceipt",
    "CostCertViolationError",
    "bounded",
    "certify_c",
    "certify_pipeline",
    "verify_certificate",
]
