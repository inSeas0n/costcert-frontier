"""4-Way Semantic-Fidelity Parity & C++20/AVX-512F Native Checker Tests."""

from __future__ import annotations

import hashlib
import os

from costcert.checker import check_cert_python
from costcert.ir import CostCert, FarkasLinearPayload
from costcert.native_bridge import get_native_core
from costcert.verify import verify_golden_sha256, verify_golden_vectors_4way


def test_4way_golden_vectors_parity_and_sha256() -> None:
    sha = verify_golden_sha256()
    assert sha["matched"] is True
    assert sha["lean_sha256"] == sha["python_sha256"] == sha["native_sha256"]

    summary = verify_golden_vectors_4way()
    assert summary["all_passed"] is True
    assert summary["vector_count"] == 20
    assert summary["mismatch_count"] == 0
    assert summary["native_abi_version"] == 100
    assert isinstance(summary["native_avx512f"], bool)
    if os.name == "nt":
        assert summary["native_avx512f"] is True


def test_native_sha256_matches_hashlib_across_block_boundaries() -> None:
    nat = get_native_core()
    samples = [
        b"",
        b"abc",
        b"a" * 55,
        b"a" * 56,
        b"a" * 64,
        b"costcert-v1.0.0-canonical-payload" * 17,
    ]
    for msg in samples:
        assert nat.sha256(msg) == hashlib.sha256(msg).hexdigest()


def test_avx512_masked_tails_and_128bit_fallback_parity() -> None:
    """Exercise non-multiple-of-8 widths (`dim % 8 != 0`) AND large int64 fallback (> 2^23)."""
    nat = get_native_core()

    for dim in (1, 3, 7, 8, 9, 13, 15, 16, 17, 20):
        n_rows = 6
        rows = tuple(tuple(((r * 5 + c * 3) % 11) - 5 for c in range(dim)) for r in range(n_rows))
        lam = tuple(r + 1 for r in range(n_rows))
        rhs = tuple(10 + r for r in range(n_rows))
        obj = tuple(sum(lam[r] * rows[r][c] for r in range(n_rows)) for c in range(dim))
        bound = sum(lam[r] * rhs[r] for r in range(n_rows))

        cert_ok = CostCert(
            payload=FarkasLinearPayload(rows=rows, rhs=rhs, multipliers=lam, objective=obj, bound=bound)
        )
        py_ok = check_cert_python(cert_ok)
        nat_ok = nat.check_cert(cert_ok)
        assert py_ok.accepted is True
        assert nat_ok.accepted is True
        assert py_ok.computed_bound == nat_ok.computed_bound == bound

        # Also test bound violation by 1
        cert_bad = CostCert(
            payload=FarkasLinearPayload(rows=rows, rhs=rhs, multipliers=lam, objective=obj, bound=bound - 1)
        )
        assert check_cert_python(cert_bad).accepted is False
        assert nat.check_cert(cert_bad).accepted is False

    # Large magnitudes (> 2^23 fast-range) that still fit safely in signed int64 (tests exact 128-bit fallback)
    big_val = 1 << 30
    cert_big = CostCert(
        payload=FarkasLinearPayload(
            rows=((big_val, -big_val), (0, big_val)),
            rhs=(10, 20),
            multipliers=(3, 2),
            objective=(3 * big_val, -big_val),
            bound=70,
        )
    )
    py_big = check_cert_python(cert_big)
    nat_big = nat.check_cert(cert_big)
    assert py_big.accepted is True
    assert nat_big.accepted is True
    assert py_big.computed_bound == nat_big.computed_bound == 70


def test_atk11_signed_64bit_overflow_rejected_fail_closed() -> None:
    """ATK-11: 2^62 * 4 == 0 mod 2^64 and INT64_MIN * (-1) must fail closed with OVERFLOW."""
    nat = get_native_core()

    cert_wrap = CostCert(
        payload=FarkasLinearPayload(
            rows=((1 << 62,),), rhs=(0,), multipliers=(4,), objective=(0,), bound=0
        )
    )
    py_res = check_cert_python(cert_wrap)
    nat_res = nat.check_cert(cert_wrap)
    assert py_res.accepted is False and py_res.error_code == "OVERFLOW"
    assert nat_res.accepted is False and nat_res.error_code == "OVERFLOW"

    cert_rhs_ovf = CostCert(
        payload=FarkasLinearPayload(
            rows=((1,),), rhs=(1 << 62,), multipliers=(4,), objective=(4,), bound=0
        )
    )
    assert check_cert_python(cert_rhs_ovf).error_code == "OVERFLOW"
    assert nat.check_cert(cert_rhs_ovf).error_code == "OVERFLOW"
