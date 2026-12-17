"""CostCert v1.0.0 — ctypes Native Bridge & VS 2022 BuildTools Builder for `costcert_core.dll`."""

from __future__ import annotations

import ctypes
import os
import shutil
import subprocess
from pathlib import Path

from costcert.checker import INT64_MAX, INT64_MIN, UINT64_MAX, CheckResult
from costcert.ir import (
    CoreFiPipelinePayload,
    CostCert,
    Degree2TriangularPayload,
    FarkasLinearPayload,
    HalvingLogPayload,
    OvershootAffinePayload,
    TwoPhasePayload,
)

REPO_ROOT = Path(__file__).resolve().parents[2]
DEFAULT_DLL_PATH = REPO_ROOT / "artifacts" / "build" / "costcert_core.dll"
CSRC_PATH = REPO_ROOT / "csrc" / "costcert_core.cpp"
VCVARS64_CANDIDATES = (
    Path(r"C:\Program Files (x86)\Microsoft Visual Studio\2022\BuildTools\VC\Auxiliary\Build\vcvars64.bat"),
    Path(r"C:\Program Files\Microsoft Visual Studio\2022\Community\VC\Auxiliary\Build\vcvars64.bat"),
    Path(r"C:\Program Files\Microsoft Visual Studio\2022\Professional\VC\Auxiliary\Build\vcvars64.bat"),
    Path(r"C:\Program Files\Microsoft Visual Studio\2022\Enterprise\VC\Auxiliary\Build\vcvars64.bat"),
)

_ERR_NAMES = {
    0: "OK",
    1: "INVALID_ARGS",
    2: "EFFECT_PURITY",
    3: "NEG_MULTIPLIER",
    4: "FARKAS_MISMATCH",
    5: "BOUND_EXCEEDED",
    6: "OVERFLOW",
    7: "NOWRAP_VIOLATION",
    8: "NEG_BREAK_POTENTIAL",
    9: "BAD_SCALE",
    10: "CROSS_PHASE_MONO",
    11: "HALVING_GUARD",
    12: "COREFI_CYCLE",
    13: "COREFI_CAPACITY",
    14: "COREFI_LATENCY",
}


def build_native_dll(dll_path: Path = DEFAULT_DLL_PATH) -> Path:
    """Compile `csrc/costcert_core.cpp` into `artifacts/build/costcert_core.dll` (MSVC or g++)."""
    dll_path.parent.mkdir(parents=True, exist_ok=True)
    if os.name != "nt":
        compiler = shutil.which("g++") or shutil.which("clang++")
        if not compiler:
            raise RuntimeError("No C++20 compiler found (g++/clang++)")
        proc = subprocess.run(
            [compiler, "-O2", "-std=c++20", "-shared", "-fPIC", str(CSRC_PATH), "-o", str(dll_path)],
            cwd=str(REPO_ROOT),
            capture_output=True,
            text=True,
            check=False,
        )
        if proc.returncode != 0:
            raise RuntimeError(f"POSIX C++20 build failed (rc={proc.returncode}): {proc.stdout}\n{proc.stderr}")
        return dll_path
    vcvars = next((p for p in VCVARS64_CANDIDATES if p.exists()), None)
    if vcvars is None:
        raise RuntimeError("VS 2022 BuildTools vcvars64.bat not found")
    obj_path = dll_path.with_suffix(".obj")
    cmd = (
        f'"{vcvars}" >nul && '
        f'cl /nologo /O2 /arch:AVX512 /fp:precise /std:c++20 /LD /W3 '
        f'"{CSRC_PATH}" /Fe:"{dll_path}" /Fo:"{obj_path}"'
    )
    proc = subprocess.run(
        ["cmd", "/c", cmd],
        cwd=str(REPO_ROOT),
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"MSVC build failed (rc={proc.returncode}): {proc.stdout}\n{proc.stderr}")
    return dll_path


class NativeCostCertCore:
    """Bound ctypes interface to the compiled C++20/AVX-512F `costcert_core.dll`."""

    def __init__(self, dll_path: Path = DEFAULT_DLL_PATH, *, auto_build: bool = True) -> None:
        if not dll_path.exists():
            if auto_build:
                build_native_dll(dll_path)
            else:
                raise FileNotFoundError(f"Native DLL not found: {dll_path}")
        self.dll_path = dll_path
        self._lib = ctypes.CDLL(str(dll_path))
        self._bind_signatures()

    def _bind_signatures(self) -> None:
        lib = self._lib
        lib.costcert_abi_version.argtypes = []
        lib.costcert_abi_version.restype = ctypes.c_int32

        lib.costcert_has_avx512f.argtypes = []
        lib.costcert_has_avx512f.restype = ctypes.c_int32

        lib.costcert_check_effect_purity.argtypes = [ctypes.c_uint8, ctypes.c_uint8]
        lib.costcert_check_effect_purity.restype = ctypes.c_int32

        lib.costcert_check_farkas_le.argtypes = [
            ctypes.c_int32,
            ctypes.c_int32,
            ctypes.POINTER(ctypes.c_int64),
            ctypes.POINTER(ctypes.c_int64),
            ctypes.POINTER(ctypes.c_int64),
            ctypes.POINTER(ctypes.c_int64),
            ctypes.c_int64,
            ctypes.c_uint8,
            ctypes.c_uint8,
            ctypes.POINTER(ctypes.c_int64),
            ctypes.POINTER(ctypes.c_int32),
        ]
        lib.costcert_check_farkas_le.restype = ctypes.c_int32

        lib.costcert_check_overshoot_affine.argtypes = [
            ctypes.c_uint64,
            ctypes.c_uint64,
            ctypes.c_uint64,
            ctypes.c_uint64,
            ctypes.c_uint32,
            ctypes.c_uint8,
            ctypes.c_uint8,
            ctypes.c_int64,
            ctypes.c_uint64,
            ctypes.c_uint64,
            ctypes.c_uint8,
            ctypes.c_uint8,
            ctypes.POINTER(ctypes.c_uint64),
            ctypes.POINTER(ctypes.c_int32),
        ]
        lib.costcert_check_overshoot_affine.restype = ctypes.c_int32

        lib.costcert_check_degree2_triangular.argtypes = [
            ctypes.c_uint64,
            ctypes.c_uint64,
            ctypes.c_uint64,
            ctypes.c_uint64,
            ctypes.c_uint8,
            ctypes.c_uint8,
            ctypes.POINTER(ctypes.c_uint64),
            ctypes.POINTER(ctypes.c_int32),
        ]
        lib.costcert_check_degree2_triangular.restype = ctypes.c_int32

        lib.costcert_check_two_phase.argtypes = [
            ctypes.c_uint64,
            ctypes.c_uint64,
            ctypes.c_uint64,
            ctypes.c_uint64,
            ctypes.c_uint64,
            ctypes.c_int64,
            ctypes.c_int64,
            ctypes.c_uint8,
            ctypes.c_int64,
            ctypes.c_int64,
            ctypes.c_uint64,
            ctypes.c_uint8,
            ctypes.c_uint8,
            ctypes.POINTER(ctypes.c_uint64),
            ctypes.POINTER(ctypes.c_int32),
        ]
        lib.costcert_check_two_phase.restype = ctypes.c_int32

        lib.costcert_check_halving_log.argtypes = [
            ctypes.c_uint64,
            ctypes.c_uint64,
            ctypes.c_uint64,
            ctypes.c_int64,
            ctypes.c_uint8,
            ctypes.c_int64,
            ctypes.c_uint64,
            ctypes.c_uint8,
            ctypes.c_uint8,
            ctypes.POINTER(ctypes.c_uint64),
            ctypes.POINTER(ctypes.c_int32),
        ]
        lib.costcert_check_halving_log.restype = ctypes.c_int32

        lib.costcert_check_corefi_pipeline.argtypes = [
            ctypes.c_int32,
            ctypes.POINTER(ctypes.c_uint64),
            ctypes.c_int32,
            ctypes.POINTER(ctypes.c_uint64),
            ctypes.POINTER(ctypes.c_uint64),
            ctypes.POINTER(ctypes.c_uint64),
            ctypes.POINTER(ctypes.c_uint64),
            ctypes.POINTER(ctypes.c_uint64),
            ctypes.POINTER(ctypes.c_uint64),
            ctypes.c_uint64,
            ctypes.c_uint8,
            ctypes.c_uint8,
            ctypes.POINTER(ctypes.c_uint64),
            ctypes.POINTER(ctypes.c_int32),
        ]
        lib.costcert_check_corefi_pipeline.restype = ctypes.c_int32

        lib.costcert_check_farkas_batch.argtypes = [
            ctypes.c_int32,
            ctypes.c_int32,
            ctypes.c_int32,
            ctypes.POINTER(ctypes.c_int64),
            ctypes.POINTER(ctypes.c_int64),
            ctypes.POINTER(ctypes.c_int64),
            ctypes.POINTER(ctypes.c_int64),
            ctypes.POINTER(ctypes.c_int64),
            ctypes.POINTER(ctypes.c_uint8),
            ctypes.POINTER(ctypes.c_uint8),
            ctypes.POINTER(ctypes.c_int32),
            ctypes.POINTER(ctypes.c_int64),
        ]
        lib.costcert_check_farkas_batch.restype = ctypes.c_int32

        lib.costcert_sha256.argtypes = [ctypes.c_char_p, ctypes.c_size_t, ctypes.c_char_p]
        lib.costcert_sha256.restype = ctypes.c_int32

    @property
    def abi_version(self) -> int:
        return int(self._lib.costcert_abi_version())

    @property
    def has_avx512f(self) -> bool:
        return bool(self._lib.costcert_has_avx512f())

    def sha256(self, data: bytes) -> str:
        buf = ctypes.create_string_buffer(65)
        ptr = ctypes.c_char_p(data) if data else ctypes.c_char_p(b"")
        rc = int(self._lib.costcert_sha256(ptr, ctypes.c_size_t(len(data)), buf))
        if rc != 0:
            raise RuntimeError(f"costcert_sha256 failed with rc={rc}")
        return buf.value.decode("ascii")

    def check_cert(self, cert: CostCert) -> CheckResult:
        digest = self.sha256(cert.canonical_bytes())
        eff = cert.effects.to_mask()
        pol = cert.policy.to_mask()
        err = ctypes.c_int32(0)
        p = cert.payload

        if isinstance(p, FarkasLinearPayload):
            n_rows = len(p.rows)
            dim = len(p.objective)
            if len(p.rhs) != n_rows or len(p.multipliers) != n_rows or any(len(r) != dim for r in p.rows):
                return CheckResult(False, 0, "INVALID_ARGS", "Farkas dimension mismatch", digest)
            flat = [v for row in p.rows for v in row]
            for val in flat + list(p.rhs) + list(p.multipliers) + list(p.objective) + [p.bound]:
                if not (INT64_MIN <= val <= INT64_MAX):
                    return CheckResult(False, 0, "OVERFLOW", "Farkas input exceeds signed 64-bit integer range", digest)
            rows_arr = (ctypes.c_int64 * max(len(flat), 1))(*flat) if flat else (ctypes.c_int64 * 1)(0)
            rhs_arr = (ctypes.c_int64 * max(n_rows, 1))(*p.rhs) if n_rows else (ctypes.c_int64 * 1)(0)
            lam_arr = (ctypes.c_int64 * max(n_rows, 1))(*p.multipliers) if n_rows else (ctypes.c_int64 * 1)(0)
            obj_arr = (ctypes.c_int64 * max(dim, 1))(*p.objective) if dim else (ctypes.c_int64 * 1)(0)
            comp = ctypes.c_int64(0)
            acc = int(
                self._lib.costcert_check_farkas_le(
                    n_rows,
                    dim,
                    rows_arr,
                    rhs_arr,
                    lam_arr,
                    obj_arr,
                    p.bound,
                    eff,
                    pol,
                    ctypes.byref(comp),
                    ctypes.byref(err),
                )
            )
            code = _ERR_NAMES.get(err.value, f"ERR_{err.value}")
            return CheckResult(bool(acc), int(comp.value), code, f"native:{code}", digest)

        if isinstance(p, OvershootAffinePayload):
            for val in (p.i0, p.n, p.stride, p.step_cost, p.break_exit_cost, p.claimed_bound):
                if not (0 <= val <= UINT64_MAX):
                    return CheckResult(False, 0, "OVERFLOW", "Overshoot field exceeds uint64", digest)
            if not (INT64_MIN <= p.break_potential <= INT64_MAX):
                return CheckResult(False, 0, "OVERFLOW", "break_potential exceeds int64", digest)
            comp_u = ctypes.c_uint64(0)
            acc = int(
                self._lib.costcert_check_overshoot_affine(
                    p.i0,
                    p.n,
                    p.stride,
                    p.step_cost,
                    p.bitwidth,
                    1 if p.is_signed else 0,
                    1 if p.early_break_possible else 0,
                    p.break_potential,
                    p.break_exit_cost,
                    p.claimed_bound,
                    eff,
                    pol,
                    ctypes.byref(comp_u),
                    ctypes.byref(err),
                )
            )
            code = _ERR_NAMES.get(err.value, f"ERR_{err.value}")
            return CheckResult(bool(acc), int(comp_u.value), code, f"native:{code}", digest)

        if isinstance(p, Degree2TriangularPayload):
            for val in (p.n, p.step_cost, p.scale, p.claimed_bound):
                if not (0 <= val <= UINT64_MAX):
                    return CheckResult(False, 0, "OVERFLOW", "Degree-2 field exceeds uint64", digest)
            comp_u = ctypes.c_uint64(0)
            acc = int(
                self._lib.costcert_check_degree2_triangular(
                    p.n,
                    p.step_cost,
                    p.scale,
                    p.claimed_bound,
                    eff,
                    pol,
                    ctypes.byref(comp_u),
                    ctypes.byref(err),
                )
            )
            code = _ERR_NAMES.get(err.value, f"ERR_{err.value}")
            return CheckResult(bool(acc), int(comp_u.value), code, f"native:{code}", digest)

        if isinstance(p, TwoPhasePayload):
            for val in (p.x0, p.limit_n, p.step_cost0, p.step_cost1, p.flip_cost, p.claimed_bound):
                if not (0 <= val <= UINT64_MAX):
                    return CheckResult(False, 0, "OVERFLOW", "2-phase field exceeds uint64", digest)
            for sval in (p.phi0_at_flip, p.phi1_at_flip, p.phi1_at_rev_flip, p.phi0_at_rev_flip):
                if not (INT64_MIN <= sval <= INT64_MAX):
                    return CheckResult(False, 0, "OVERFLOW", "2-phase potential exceeds int64", digest)
            comp_u = ctypes.c_uint64(0)
            acc = int(
                self._lib.costcert_check_two_phase(
                    p.x0,
                    p.limit_n,
                    p.step_cost0,
                    p.step_cost1,
                    p.flip_cost,
                    p.phi0_at_flip,
                    p.phi1_at_flip,
                    1 if p.reverse_flip_allowed else 0,
                    p.phi1_at_rev_flip,
                    p.phi0_at_rev_flip,
                    p.claimed_bound,
                    eff,
                    pol,
                    ctypes.byref(comp_u),
                    ctypes.byref(err),
                )
            )
            code = _ERR_NAMES.get(err.value, f"ERR_{err.value}")
            return CheckResult(bool(acc), int(comp_u.value), code, f"native:{code}", digest)

        if isinstance(p, HalvingLogPayload):
            for val in (p.v0, p.divisor, p.step_cost, p.claimed_bound):
                if not (0 <= val <= UINT64_MAX):
                    return CheckResult(False, 0, "OVERFLOW", "Halving field exceeds uint64", digest)
            for sval in (p.guard_min, p.initial_signed_val):
                if not (INT64_MIN <= sval <= INT64_MAX):
                    return CheckResult(False, 0, "OVERFLOW", "Halving signed field exceeds int64", digest)
            comp_u = ctypes.c_uint64(0)
            acc = int(
                self._lib.costcert_check_halving_log(
                    p.v0,
                    p.divisor,
                    p.step_cost,
                    p.guard_min,
                    1 if p.is_signed_shift else 0,
                    p.initial_signed_val,
                    p.claimed_bound,
                    eff,
                    pol,
                    ctypes.byref(comp_u),
                    ctypes.byref(err),
                )
            )
            code = _ERR_NAMES.get(err.value, f"ERR_{err.value}")
            return CheckResult(bool(acc), int(comp_u.value), code, f"native:{code}", digest)

        if isinstance(p, CoreFiPipelinePayload):
            n_nodes = p.num_nodes
            n_ch = len(p.channels)
            if n_nodes < 1 or len(p.node_wcets) != n_nodes or len(p.ranks) != n_nodes or len(p.latencies) != n_nodes:
                return CheckResult(False, max(p.latencies, default=0), "INVALID_ARGS", "CoreFi array length mismatch", digest)
            wcets_arr = (ctypes.c_uint64 * n_nodes)(*p.node_wcets)
            ranks_arr = (ctypes.c_uint64 * n_nodes)(*p.ranks)
            lats_arr = (ctypes.c_uint64 * n_nodes)(*p.latencies)
            src_arr = (ctypes.c_uint64 * max(n_ch, 1))(*([c.src for c in p.channels] or [0]))
            dst_arr = (ctypes.c_uint64 * max(n_ch, 1))(*([c.dst for c in p.channels] or [0]))
            cap_arr = (ctypes.c_uint64 * max(n_ch, 1))(*([c.capacity for c in p.channels] or [0]))
            cost_arr = (ctypes.c_uint64 * max(n_ch, 1))(*([c.send_cost for c in p.channels] or [0]))
            comp_u = ctypes.c_uint64(0)
            acc = int(
                self._lib.costcert_check_corefi_pipeline(
                    n_nodes,
                    wcets_arr,
                    n_ch,
                    src_arr,
                    dst_arr,
                    cap_arr,
                    cost_arr,
                    ranks_arr,
                    lats_arr,
                    p.claimed_bound,
                    eff,
                    pol,
                    ctypes.byref(comp_u),
                    ctypes.byref(err),
                )
            )
            code = _ERR_NAMES.get(err.value, f"ERR_{err.value}")
            return CheckResult(bool(acc), int(comp_u.value), code, f"native:{code}", digest)

        raise TypeError(f"Unsupported payload: {type(p).__name__}")

    def check_farkas_batch_buffers(
        self,
        batch_size: int,
        n_rows: int,
        dim: int,
        rows_buf: ctypes.Array[ctypes.c_int64],
        rhs_buf: ctypes.Array[ctypes.c_int64],
        lam_buf: ctypes.Array[ctypes.c_int64],
        obj_buf: ctypes.Array[ctypes.c_int64],
        bounds_buf: ctypes.Array[ctypes.c_int64],
        eff_buf: ctypes.Array[ctypes.c_uint8],
        pol_buf: ctypes.Array[ctypes.c_uint8],
        out_accepts: ctypes.Array[ctypes.c_int32],
        out_bounds: ctypes.Array[ctypes.c_int64],
    ) -> int:
        return int(
            self._lib.costcert_check_farkas_batch(
                batch_size,
                n_rows,
                dim,
                rows_buf,
                rhs_buf,
                lam_buf,
                obj_buf,
                bounds_buf,
                eff_buf,
                pol_buf,
                out_accepts,
                out_bounds,
            )
        )


_GLOBAL_NATIVE: NativeCostCertCore | None = None


def get_native_core() -> NativeCostCertCore:
    global _GLOBAL_NATIVE
    if _GLOBAL_NATIVE is None:
        _GLOBAL_NATIVE = NativeCostCertCore()
    return _GLOBAL_NATIVE
