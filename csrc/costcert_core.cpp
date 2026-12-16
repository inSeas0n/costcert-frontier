/*
 * CostCert v1.0.0 — Zero-Dependency C++20/AVX-512F 128-Bit Overflow-Checked
 * Certificate Checker Implementation (`costcert_core.cpp`)
 *
 * Compiler flags (MSVC VS 2022 BuildTools):
 *   cl /nologo /O2 /arch:AVX512 /fp:precise /std:c++20 /LD /W3
 *      csrc\costcert_core.cpp /Fe:artifacts\build\costcert_core.dll
 *
 * Guarantees:
 *   - Pure AVX-512F intrinsics with masked non-multiple tails (zero AVX-512DQ-only ops)
 *   - 128-bit overflow-checked integer arithmetic (`_mul128` / `_umul128`) failing closed
 *     to REJECTED (`CC_ERR_OVERFLOW`) on any 64-bit Farkas product/accumulation overflow
 *   - 100% bit-for-bit parity with Lean 4.37.0 `CertificateCheckerAndSoundness.checkCert`
 *   - Deterministic FIPS 180-4 SHA-256 canonical hashing
 */

#define COSTCERT_BUILD_DLL
#include "costcert_core.h"

#ifdef _MSC_VER
#  pragma float_control(precise, on)
#  pragma fp_contract(off)
#  include <intrin.h>
#endif

#if defined(__AVX512F__) || (defined(_MSC_VER) && defined(__AVX512F__))
#  include <immintrin.h>
#  define CC_USE_AVX512F 1
#else
#  define CC_USE_AVX512F 0
#endif

#include <limits.h>
#include <string.h>
#include <vector>

namespace {

constexpr int64_t kFastSafeMag = (1LL << 23) - 1; /* 8,388,607 => product <= 7.03e13, 65536 sum <= 4.6e18 < 2^63 */
constexpr int32_t kFastMaxRows = 65536;

struct Int128 {
    uint64_t lo;
    int64_t hi;
};

inline bool mul_i64_checked_128(int64_t a, int64_t b, int64_t& out) {
#ifdef _MSC_VER
    int64_t hi = 0;
    int64_t lo = _mul128(a, b, &hi);
    int64_t expected_hi = (lo < 0) ? -1LL : 0LL;
    if (hi != expected_hi) {
        return false;
    }
    out = lo;
    return true;
#else
    __int128 prod = static_cast<__int128>(a) * static_cast<__int128>(b);
    if (prod < static_cast<__int128>(INT64_MIN) || prod > static_cast<__int128>(INT64_MAX)) {
        return false;
    }
    out = static_cast<int64_t>(prod);
    return true;
#endif
}

inline bool add_i64_checked(int64_t a, int64_t b, int64_t& out) {
    if ((b > 0 && a > INT64_MAX - b) || (b < 0 && a < INT64_MIN - b)) {
        return false;
    }
    out = a + b;
    return true;
}

inline bool mul_u64_checked(uint64_t a, uint64_t b, uint64_t& out) {
#ifdef _MSC_VER
    uint64_t hi = 0;
    uint64_t lo = _umul128(a, b, &hi);
    if (hi != 0) {
        return false;
    }
    out = lo;
    return true;
#else
    unsigned __int128 prod = static_cast<unsigned __int128>(a) * static_cast<unsigned __int128>(b);
    if (prod > static_cast<unsigned __int128>(UINT64_MAX)) {
        return false;
    }
    out = static_cast<uint64_t>(prod);
    return true;
#endif
}

inline bool add_u64_checked(uint64_t a, uint64_t b, uint64_t& out) {
    if (a > UINT64_MAX - b) {
        return false;
    }
    out = a + b;
    return true;
}

inline bool add_i64_u64_checked_128(int64_t a, uint64_t b, Int128& out) {
    /* Exact signed 128-bit sum: a (signed 64) + b (unsigned 64). Cannot overflow 128 bits. */
    uint64_t a_lo = static_cast<uint64_t>(a);
    int64_t a_hi = (a < 0) ? -1LL : 0LL;
    uint64_t sum_lo = a_lo + b;
    uint64_t carry = (sum_lo < a_lo) ? 1ULL : 0ULL;
    out.lo = sum_lo;
    out.hi = a_hi + static_cast<int64_t>(carry);
    return true;
}

inline bool le_i128(const Int128& a, const Int128& b) {
    if (a.hi != b.hi) {
        return a.hi < b.hi;
    }
    return a.lo <= b.lo;
}

inline bool lt_i128(const Int128& a, const Int128& b) {
    if (a.hi != b.hi) {
        return a.hi < b.hi;
    }
    return a.lo < b.lo;
}

inline Int128 from_i64(int64_t x) {
    return Int128{static_cast<uint64_t>(x), (x < 0) ? -1LL : 0LL};
}

inline Int128 add_i128(const Int128& a, const Int128& b) {
    uint64_t lo = a.lo + b.lo;
    uint64_t carry = (lo < a.lo) ? 1ULL : 0ULL;
    return Int128{lo, a.hi + b.hi + static_cast<int64_t>(carry)};
}

inline bool check_effect_purity_inline(uint8_t effects_mask, uint8_t policy_mask) {
    return ((effects_mask & policy_mask) == 0u);
}

#if CC_USE_AVX512F
/*
 * Pure AVX-512F range and non-negativity scanner with masked non-multiple tails.
 * Checks:
 *   1. All `lam[j] >= 0` (returns -1 on negative multiplier -> fail-closed immediately)
 *   2. Whether all `lam[j]`, `rhs[j]`, and `rows_flat[i]` fit within `[-kFastSafeMag, kFastSafeMag]`,
 *      enabling mathematically overflow-free 8-wide AVX-512F `VPMULDQ` accumulation.
 */
inline int scan_farkas_avx512f(
    int32_t n_rows,
    int32_t dim,
    const int64_t* rows_flat,
    const int64_t* rhs,
    const int64_t* lam
) {
    const __m512i v_zero = _mm512_setzero_si512();
    const __m512i v_pos = _mm512_set1_epi64(kFastSafeMag);
    const __m512i v_neg = _mm512_set1_epi64(-kFastSafeMag);

    bool all_safe = (n_rows <= kFastMaxRows);

    /* Scan lam (non-negative + fast-range) and rhs (fast-range) */
    int32_t j = 0;
    for (; j + 8 <= n_rows; j += 8) {
        __m512i vl = _mm512_loadu_si512(reinterpret_cast<const void*>(lam + j));
        if (_mm512_cmpgt_epi64_mask(v_zero, vl) != 0) {
            return -1; /* Negative multiplier detected */
        }
        if (all_safe) {
            __m512i vr = _mm512_loadu_si512(reinterpret_cast<const void*>(rhs + j));
            __mmask8 bad_l = _mm512_cmpgt_epi64_mask(vl, v_pos);
            __mmask8 bad_r = _mm512_cmpgt_epi64_mask(vr, v_pos) |
                             _mm512_cmpgt_epi64_mask(v_neg, vr);
            if ((bad_l | bad_r) != 0) {
                all_safe = false;
            }
        }
    }
    if (j < n_rows) {
        const __mmask8 tail = static_cast<__mmask8>((1u << (n_rows - j)) - 1u);
        __m512i vl = _mm512_maskz_loadu_epi64(tail, reinterpret_cast<const void*>(lam + j));
        if (_mm512_mask_cmpgt_epi64_mask(tail, v_zero, vl) != 0) {
            return -1;
        }
        if (all_safe) {
            __m512i vr = _mm512_maskz_loadu_epi64(tail, reinterpret_cast<const void*>(rhs + j));
            __mmask8 bad_l = _mm512_mask_cmpgt_epi64_mask(tail, vl, v_pos);
            __mmask8 bad_r = _mm512_mask_cmpgt_epi64_mask(tail, vr, v_pos) |
                             _mm512_mask_cmpgt_epi64_mask(tail, v_neg, vr);
            if ((bad_l | bad_r) != 0) {
                all_safe = false;
            }
        }
    }

    if (!all_safe) {
        return 0; /* Non-negative confirmed, fall back to exact 128-bit checked path */
    }

    /* Scan matrix rows for fast-range envelope */
    const int64_t total_elems = static_cast<int64_t>(n_rows) * static_cast<int64_t>(dim);
    int64_t idx = 0;
    for (; idx + 8 <= total_elems; idx += 8) {
        __m512i va = _mm512_loadu_si512(reinterpret_cast<const void*>(rows_flat + idx));
        __mmask8 bad = _mm512_cmpgt_epi64_mask(va, v_pos) |
                       _mm512_cmpgt_epi64_mask(v_neg, va);
        if (bad != 0) {
            return 0;
        }
    }
    if (idx < total_elems) {
        const __mmask8 tail = static_cast<__mmask8>((1u << (total_elems - idx)) - 1u);
        __m512i va = _mm512_maskz_loadu_epi64(tail, reinterpret_cast<const void*>(rows_flat + idx));
        __mmask8 bad = _mm512_mask_cmpgt_epi64_mask(tail, va, v_pos) |
                       _mm512_mask_cmpgt_epi64_mask(tail, v_neg, va);
        if (bad != 0) {
            return 0;
        }
    }

    return 1; /* Non-negative + mathematically overflow-free AVX-512F VPMULDQ fast path! */
}

/*
 * Fast-path pure AVX-512F Farkas verification (`A^T * lam == obj` and `lam · rhs <= bound`).
 * Uses strictly AVX-512F `VPMULDQ` (`_mm512_mul_epi32`) on validated 23-bit signed lanes
 * (guaranteeing exact 64-bit signed products and zero overflow across up to 65,536 rows),
 * with masked non-multiple tails and zero AVX-512DQ intrinsics.
 */
inline int32_t verify_farkas_fast_avx512f(
    int32_t n_rows,
    int32_t dim,
    const int64_t* rows_flat,
    const int64_t* rhs,
    const int64_t* lam,
    const int64_t* obj,
    int64_t bound,
    int64_t* out_computed_bound,
    int32_t* out_error_code
) {
    /* 1. Compute exact dot product `lam · rhs` using 8-wide AVX-512F VPMULDQ */
    __m512i v_dot = _mm512_setzero_si512();
    int32_t j = 0;
    for (; j + 8 <= n_rows; j += 8) {
        __m512i vl = _mm512_loadu_si512(reinterpret_cast<const void*>(lam + j));
        __m512i vr = _mm512_loadu_si512(reinterpret_cast<const void*>(rhs + j));
        __m512i vp = _mm512_mul_epi32(vl, vr);
        v_dot = _mm512_add_epi64(v_dot, vp);
    }
    if (j < n_rows) {
        const __mmask8 tail = static_cast<__mmask8>((1u << (n_rows - j)) - 1u);
        __m512i vl = _mm512_maskz_loadu_epi64(tail, reinterpret_cast<const void*>(lam + j));
        __m512i vr = _mm512_maskz_loadu_epi64(tail, reinterpret_cast<const void*>(rhs + j));
        __m512i vp = _mm512_mul_epi32(vl, vr);
        v_dot = _mm512_add_epi64(v_dot, vp);
    }
    alignas(64) int64_t lanes[8];
    _mm512_store_si512(reinterpret_cast<void*>(lanes), v_dot);
    int64_t dot_rhs = 0;
    for (int k = 0; k < 8; ++k) {
        dot_rhs += lanes[k];
    }
    if (out_computed_bound != nullptr) {
        *out_computed_bound = dot_rhs;
    }

    /* 2. Compute `A^T * lam` column-tiled in 8-wide ZMM registers & compare against `obj` */
    int32_t col = 0;
    for (; col + 8 <= dim; col += 8) {
        __m512i v_acc = _mm512_setzero_si512();
        for (int32_t r = 0; r < n_rows; ++r) {
            const int64_t lj = lam[r];
            if (lj == 0) {
                continue;
            }
            __m512i v_l = _mm512_set1_epi64(lj);
            __m512i v_row = _mm512_loadu_si512(
                reinterpret_cast<const void*>(rows_flat + static_cast<int64_t>(r) * dim + col)
            );
            v_acc = _mm512_add_epi64(v_acc, _mm512_mul_epi32(v_l, v_row));
        }
        __m512i v_obj = _mm512_loadu_si512(reinterpret_cast<const void*>(obj + col));
        if (_mm512_cmpneq_epi64_mask(v_acc, v_obj) != 0) {
            if (out_error_code != nullptr) *out_error_code = CC_ERR_FARKAS_MISMATCH;
            return 0;
        }
    }
    if (col < dim) {
        const __mmask8 tail = static_cast<__mmask8>((1u << (dim - col)) - 1u);
        __m512i v_acc = _mm512_setzero_si512();
        for (int32_t r = 0; r < n_rows; ++r) {
            const int64_t lj = lam[r];
            if (lj == 0) {
                continue;
            }
            __m512i v_l = _mm512_set1_epi64(lj);
            __m512i v_row = _mm512_maskz_loadu_epi64(
                tail,
                reinterpret_cast<const void*>(rows_flat + static_cast<int64_t>(r) * dim + col)
            );
            v_acc = _mm512_add_epi64(v_acc, _mm512_mul_epi32(v_l, v_row));
        }
        __m512i v_obj = _mm512_maskz_loadu_epi64(tail, reinterpret_cast<const void*>(obj + col));
        if (_mm512_mask_cmpneq_epi64_mask(tail, v_acc, v_obj) != 0) {
            if (out_error_code != nullptr) *out_error_code = CC_ERR_FARKAS_MISMATCH;
            return 0;
        }
    }

    if (dot_rhs > bound) {
        if (out_error_code != nullptr) *out_error_code = CC_ERR_BOUND_EXCEEDED;
        return 0;
    }

    if (out_error_code != nullptr) *out_error_code = CC_OK;
    return 1;
}
#endif /* CC_USE_AVX512F */

/*
 * Exact 128-bit overflow-checked Farkas verification path (handles arbitrary int64 inputs
 * and fails closed with CC_ERR_OVERFLOW on any 64-bit product or sum wraparound, e.g. ATK-11).
 */
int32_t verify_farkas_exact_128(
    int32_t n_rows,
    int32_t dim,
    const int64_t* rows_flat,
    const int64_t* rhs,
    const int64_t* lam,
    const int64_t* obj,
    int64_t bound,
    int64_t* out_computed_bound,
    int32_t* out_error_code
) {
    /* 1. Compute lam · rhs with strict 128-bit overflow detection */
    int64_t dot_rhs = 0;
    bool rhs_overflow = false;
    for (int32_t r = 0; r < n_rows; ++r) {
        if (lam[r] < 0) {
            if (out_error_code != nullptr) *out_error_code = CC_ERR_NEG_MULTIPLIER;
            return 0;
        }
        int64_t prod = 0;
        if (!mul_i64_checked_128(lam[r], rhs[r], prod) || !add_i64_checked(dot_rhs, prod, dot_rhs)) {
            rhs_overflow = true;
            break;
        }
    }
    if (rhs_overflow) {
        if (out_computed_bound != nullptr) *out_computed_bound = 0;
        if (out_error_code != nullptr) *out_error_code = CC_ERR_OVERFLOW;
        return 0;
    }
    if (out_computed_bound != nullptr) {
        *out_computed_bound = dot_rhs;
    }

    /* 2. Compute A^T * lam with strict 128-bit overflow detection */
    alignas(64) int64_t stack_acc[64];
    std::vector<int64_t> heap_acc;
    int64_t* acc = stack_acc;
    if (dim > 64) {
        heap_acc.assign(static_cast<size_t>(dim), 0);
        acc = heap_acc.data();
    } else if (dim > 0) {
        memset(stack_acc, 0, static_cast<size_t>(dim) * sizeof(int64_t));
    }

    for (int32_t r = 0; r < n_rows; ++r) {
        const int64_t lj = lam[r];
        if (lj == 0) {
            continue;
        }
        const int64_t* row = rows_flat + static_cast<int64_t>(r) * dim;
        for (int32_t c = 0; c < dim; ++c) {
            int64_t prod = 0;
            if (!mul_i64_checked_128(lj, row[c], prod) || !add_i64_checked(acc[c], prod, acc[c])) {
                if (out_error_code != nullptr) *out_error_code = CC_ERR_OVERFLOW;
                return 0;
            }
        }
    }

    for (int32_t c = 0; c < dim; ++c) {
        if (acc[c] != obj[c]) {
            if (out_error_code != nullptr) *out_error_code = CC_ERR_FARKAS_MISMATCH;
            return 0;
        }
    }

    if (dot_rhs > bound) {
        if (out_error_code != nullptr) *out_error_code = CC_ERR_BOUND_EXCEEDED;
        return 0;
    }

    if (out_error_code != nullptr) *out_error_code = CC_OK;
    return 1;
}

/* FIPS 180-4 SHA-256 constants & implementation */
constexpr uint32_t kSha256K[64] = {
    0x428a2f98u, 0x71374491u, 0xb5c0fbcfu, 0xe9b5dba5u,
    0x3956c25bu, 0x59f111f1u, 0x923f82a4u, 0xab1c5ed5u,
    0xd807aa98u, 0x12835b01u, 0x243185beu, 0x550c7dc3u,
    0x72be5d74u, 0x80deb1feu, 0x9bdc06a7u, 0xc19bf174u,
    0xe49b69c1u, 0xefbe4786u, 0x0fc19dc6u, 0x240ca1ccu,
    0x2de92c6fu, 0x4a7484aau, 0x5cb0a9dcu, 0x76f988dau,
    0x983e5152u, 0xa831c66du, 0xb00327c8u, 0xbf597fc7u,
    0xc6e00bf3u, 0xd5a79147u, 0x06ca6351u, 0x14292967u,
    0x27b70a85u, 0x2e1b2138u, 0x4d2c6dfcu, 0x53380d13u,
    0x650a7354u, 0x766a0abbu, 0x81c2c92eu, 0x92722c85u,
    0xa2bfe8a1u, 0xa81a664bu, 0xc24b8b70u, 0xc76c51a3u,
    0xd192e819u, 0xd6990624u, 0xf40e3585u, 0x106aa070u,
    0x19a4c116u, 0x1e376c08u, 0x2748774cu, 0x34b0bcb5u,
    0x391c0cb3u, 0x4ed8aa4au, 0x5b9cca4fu, 0x682e6ff3u,
    0x748f82eeu, 0x78a5636fu, 0x84c87814u, 0x8cc70208u,
    0x90befffau, 0xa4506cebu, 0xbef9a3f7u, 0xc67178f2u
};

inline uint32_t rotr32(uint32_t x, uint32_t n) {
    return (x >> n) | (x << (32u - n));
}

void sha256_compress(uint32_t h[8], const uint8_t block[64]) {
    uint32_t w[64];
    for (int i = 0; i < 16; ++i) {
        w[i] = (static_cast<uint32_t>(block[i * 4 + 0]) << 24) |
               (static_cast<uint32_t>(block[i * 4 + 1]) << 16) |
               (static_cast<uint32_t>(block[i * 4 + 2]) << 8)  |
               (static_cast<uint32_t>(block[i * 4 + 3]));
    }
    for (int i = 16; i < 64; ++i) {
        uint32_t s0 = rotr32(w[i - 15], 7) ^ rotr32(w[i - 15], 18) ^ (w[i - 15] >> 3);
        uint32_t s1 = rotr32(w[i - 2], 17) ^ rotr32(w[i - 2], 19) ^ (w[i - 2] >> 10);
        w[i] = w[i - 16] + s0 + w[i - 7] + s1;
    }
    uint32_t a = h[0], b = h[1], c = h[2], d = h[3];
    uint32_t e = h[4], f = h[5], g = h[6], hh = h[7];
    for (int i = 0; i < 64; ++i) {
        uint32_t s1 = rotr32(e, 6) ^ rotr32(e, 11) ^ rotr32(e, 25);
        uint32_t ch = (e & f) ^ ((~e) & g);
        uint32_t t1 = hh + s1 + ch + kSha256K[i] + w[i];
        uint32_t s0 = rotr32(a, 2) ^ rotr32(a, 13) ^ rotr32(a, 22);
        uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
        uint32_t t2 = s0 + maj;
        hh = g; g = f; f = e; e = d + t1;
        d = c; c = b; b = a; a = t1 + t2;
    }
    h[0] += a; h[1] += b; h[2] += c; h[3] += d;
    h[4] += e; h[5] += f; h[6] += g; h[7] += hh;
}

} /* anonymous namespace */

extern "C" {

COSTCERT_API int32_t costcert_abi_version(void) {
    return 100; /* v1.0.0 */
}

COSTCERT_API int32_t costcert_has_avx512f(void) {
    return CC_USE_AVX512F;
}

COSTCERT_API int32_t costcert_check_effect_purity(uint8_t effects_mask, uint8_t policy_mask) {
    return check_effect_purity_inline(effects_mask, policy_mask) ? 1 : 0;
}

COSTCERT_API int32_t costcert_check_farkas_le(
    int32_t n_rows,
    int32_t dim,
    const int64_t* rows_flat,
    const int64_t* rhs,
    const int64_t* lam,
    const int64_t* obj,
    int64_t bound,
    uint8_t effects_mask,
    uint8_t policy_mask,
    int64_t* out_computed_bound,
    int32_t* out_error_code
) {
    if (n_rows < 0 || dim < 0) {
        if (out_error_code != nullptr) *out_error_code = CC_ERR_INVALID_ARGS;
        return 0;
    }
    if ((n_rows > 0 && (rhs == nullptr || lam == nullptr)) ||
        (dim > 0 && obj == nullptr) ||
        (n_rows > 0 && dim > 0 && rows_flat == nullptr)) {
        if (out_error_code != nullptr) *out_error_code = CC_ERR_INVALID_ARGS;
        return 0;
    }
    if (!check_effect_purity_inline(effects_mask, policy_mask)) {
        /* Still compute dot_rhs when overflow-free for 4-way exactComputedBound parity */
        int64_t dot_rhs = 0;
        bool ok = true;
        for (int32_t r = 0; r < n_rows; ++r) {
            int64_t p = 0;
            if (!mul_i64_checked_128(lam[r], rhs[r], p) || !add_i64_checked(dot_rhs, p, dot_rhs)) {
                ok = false;
                break;
            }
        }
        if (out_computed_bound != nullptr) *out_computed_bound = ok ? dot_rhs : 0;
        if (out_error_code != nullptr) *out_error_code = CC_ERR_EFFECT_PURITY;
        return 0;
    }

#if CC_USE_AVX512F
    int scan = scan_farkas_avx512f(n_rows, dim, rows_flat, rhs, lam);
    if (scan < 0) {
        /* Compute dot_rhs if overflow-free for diagnostic parity */
        int64_t dot_rhs = 0;
        bool ok = true;
        for (int32_t r = 0; r < n_rows; ++r) {
            int64_t p = 0;
            if (!mul_i64_checked_128(lam[r], rhs[r], p) || !add_i64_checked(dot_rhs, p, dot_rhs)) {
                ok = false;
                break;
            }
        }
        if (out_computed_bound != nullptr) *out_computed_bound = ok ? dot_rhs : 0;
        if (out_error_code != nullptr) *out_error_code = CC_ERR_NEG_MULTIPLIER;
        return 0;
    }
    if (scan == 1) {
        return verify_farkas_fast_avx512f(
            n_rows, dim, rows_flat, rhs, lam, obj, bound, out_computed_bound, out_error_code
        );
    }
#endif

    return verify_farkas_exact_128(
        n_rows, dim, rows_flat, rhs, lam, obj, bound, out_computed_bound, out_error_code
    );
}

COSTCERT_API int32_t costcert_check_overshoot_affine(
    uint64_t i0,
    uint64_t n,
    uint64_t stride,
    uint64_t step_cost,
    uint32_t bitwidth,
    uint8_t is_signed,
    uint8_t early_break_possible,
    int64_t break_potential,
    uint64_t break_exit_cost,
    uint64_t claimed_bound,
    uint8_t effects_mask,
    uint8_t policy_mask,
    uint64_t* out_computed_bound,
    int32_t* out_error_code
) {
    /* Compute exact overshoot-safe ceiling bound first (mirrors Lean exactComputedBound) */
    uint64_t base_bound = 0;
    if (i0 < n && stride >= 1) {
        uint64_t iters = ((n - i0) - 1ULL) / stride + 1ULL;
        if (!mul_u64_checked(iters, step_cost, base_bound)) {
            if (out_computed_bound != nullptr) *out_computed_bound = 0;
            if (out_error_code != nullptr) *out_error_code = CC_ERR_OVERFLOW;
            return 0;
        }
    }
    uint64_t total_bound = base_bound;
    if (early_break_possible != 0) {
        if (!add_u64_checked(base_bound, break_exit_cost, total_bound)) {
            if (out_computed_bound != nullptr) *out_computed_bound = 0;
            if (out_error_code != nullptr) *out_error_code = CC_ERR_OVERFLOW;
            return 0;
        }
    }
    if (out_computed_bound != nullptr) {
        *out_computed_bound = total_bound;
    }

    if (!check_effect_purity_inline(effects_mask, policy_mask)) {
        if (out_error_code != nullptr) *out_error_code = CC_ERR_EFFECT_PURITY;
        return 0;
    }
    if (stride < 1 || step_cost < 1) {
        if (out_error_code != nullptr) *out_error_code = CC_ERR_INVALID_ARGS;
        return 0;
    }

    /* NO_WRAP check mirroring Lean checkNoWrap */
    if (bitwidth == 0) {
        /* Unbounded integer mode */
    } else if (bitwidth == 32) {
        uint64_t limit = (is_signed != 0) ? 0x7FFFFFFFULL : 0xFFFFFFFFULL;
        if (n > limit || stride > limit - n) {
            if (out_error_code != nullptr) *out_error_code = CC_ERR_NOWRAP_VIOLATION;
            return 0;
        }
    } else if (bitwidth == 64) {
        uint64_t limit = (is_signed != 0) ? 0x7FFFFFFFFFFFFFFFULL : 0xFFFFFFFFFFFFFFFFULL;
        if (n > limit || stride > limit - n) {
            if (out_error_code != nullptr) *out_error_code = CC_ERR_NOWRAP_VIOLATION;
            return 0;
        }
    } else {
        if (out_error_code != nullptr) *out_error_code = CC_ERR_NOWRAP_VIOLATION;
        return 0;
    }

    /* CFGKAT early-exit non-negative potential check */
    if (early_break_possible != 0 && break_potential < 0) {
        if (out_error_code != nullptr) *out_error_code = CC_ERR_NEG_BREAK_POTENTIAL;
        return 0;
    }

    if (total_bound > claimed_bound) {
        if (out_error_code != nullptr) *out_error_code = CC_ERR_BOUND_EXCEEDED;
        return 0;
    }

    if (out_error_code != nullptr) *out_error_code = CC_OK;
    return 1;
}

COSTCERT_API int32_t costcert_check_degree2_triangular(
    uint64_t n,
    uint64_t step_cost,
    uint64_t scale,
    uint64_t claimed_bound,
    uint8_t effects_mask,
    uint8_t policy_mask,
    uint64_t* out_computed_bound,
    int32_t* out_error_code
) {
    uint64_t tri_iters = 0;
    if (n >= 2) {
        uint64_t a = (n % 2 == 0) ? (n / 2) : n;
        uint64_t b = (n % 2 == 0) ? (n - 1) : ((n - 1) / 2);
        if (!mul_u64_checked(a, b, tri_iters)) {
            if (out_computed_bound != nullptr) *out_computed_bound = 0;
            if (out_error_code != nullptr) *out_error_code = CC_ERR_OVERFLOW;
            return 0;
        }
    }
    uint64_t exact_bound = 0;
    if (!mul_u64_checked(tri_iters, step_cost, exact_bound)) {
        if (out_computed_bound != nullptr) *out_computed_bound = 0;
        if (out_error_code != nullptr) *out_error_code = CC_ERR_OVERFLOW;
        return 0;
    }
    if (out_computed_bound != nullptr) {
        *out_computed_bound = exact_bound;
    }

    if (!check_effect_purity_inline(effects_mask, policy_mask)) {
        if (out_error_code != nullptr) *out_error_code = CC_ERR_EFFECT_PURITY;
        return 0;
    }
    if (scale != 2) {
        if (out_error_code != nullptr) *out_error_code = CC_ERR_BAD_SCALE;
        return 0;
    }
    if (n < 1 || step_cost < 1) {
        if (out_error_code != nullptr) *out_error_code = CC_ERR_INVALID_ARGS;
        return 0;
    }
    if (exact_bound > claimed_bound) {
        if (out_error_code != nullptr) *out_error_code = CC_ERR_BOUND_EXCEEDED;
        return 0;
    }

    if (out_error_code != nullptr) *out_error_code = CC_OK;
    return 1;
}

COSTCERT_API int32_t costcert_check_two_phase(
    uint64_t x0,
    uint64_t limit_n,
    uint64_t step_cost0,
    uint64_t step_cost1,
    uint64_t flip_cost,
    int64_t phi0_at_flip,
    int64_t phi1_at_flip,
    uint8_t reverse_flip_allowed,
    int64_t phi1_at_rev_flip,
    int64_t phi0_at_rev_flip,
    uint64_t claimed_bound,
    uint8_t effects_mask,
    uint8_t policy_mask,
    uint64_t* out_computed_bound,
    int32_t* out_error_code
) {
    uint64_t diff = (limit_n >= x0) ? (limit_n - x0) : 0ULL;
    uint64_t p0_cost = 0, p1_cost = 0, tmp = 0, exact_bound = 0;
    if (!mul_u64_checked(diff, step_cost0, p0_cost) ||
        !mul_u64_checked(limit_n, step_cost1, p1_cost) ||
        !add_u64_checked(p0_cost, flip_cost, tmp) ||
        !add_u64_checked(tmp, p1_cost, exact_bound)) {
        if (out_computed_bound != nullptr) *out_computed_bound = 0;
        if (out_error_code != nullptr) *out_error_code = CC_ERR_OVERFLOW;
        return 0;
    }
    if (out_computed_bound != nullptr) {
        *out_computed_bound = exact_bound;
    }

    if (!check_effect_purity_inline(effects_mask, policy_mask)) {
        if (out_error_code != nullptr) *out_error_code = CC_ERR_EFFECT_PURITY;
        return 0;
    }
    if (limit_n < 1 || x0 > limit_n || step_cost0 < 1 || step_cost1 < 1) {
        if (out_error_code != nullptr) *out_error_code = CC_ERR_INVALID_ARGS;
        return 0;
    }

    /* Exact 128-bit cross-phase monotonicity check mirroring Lean checkCrossPhaseMono */
    if (phi1_at_flip < 0) {
        if (out_error_code != nullptr) *out_error_code = CC_ERR_CROSS_PHASE_MONO;
        return 0;
    }
    Int128 lhs_fwd{};
    add_i64_u64_checked_128(phi1_at_flip, flip_cost, lhs_fwd);
    if (!le_i128(lhs_fwd, from_i64(phi0_at_flip))) {
        if (out_error_code != nullptr) *out_error_code = CC_ERR_CROSS_PHASE_MONO;
        return 0;
    }
    if (reverse_flip_allowed != 0) {
        if (phi0_at_rev_flip < 0) {
            if (out_error_code != nullptr) *out_error_code = CC_ERR_CROSS_PHASE_MONO;
            return 0;
        }
        Int128 lhs_rev{};
        add_i64_u64_checked_128(phi0_at_rev_flip, flip_cost, lhs_rev);
        if (!le_i128(lhs_rev, from_i64(phi1_at_rev_flip))) {
            if (out_error_code != nullptr) *out_error_code = CC_ERR_CROSS_PHASE_MONO;
            return 0;
        }
        Int128 sum_after = add_i128(from_i64(phi1_at_flip), from_i64(phi0_at_rev_flip));
        Int128 sum_before = add_i128(from_i64(phi0_at_flip), from_i64(phi1_at_rev_flip));
        if (!lt_i128(sum_after, sum_before)) {
            if (out_error_code != nullptr) *out_error_code = CC_ERR_CROSS_PHASE_MONO;
            return 0;
        }
    }

    if (exact_bound > claimed_bound) {
        if (out_error_code != nullptr) *out_error_code = CC_ERR_BOUND_EXCEEDED;
        return 0;
    }

    if (out_error_code != nullptr) *out_error_code = CC_OK;
    return 1;
}

COSTCERT_API int32_t costcert_check_halving_log(
    uint64_t v0,
    uint64_t divisor,
    uint64_t step_cost,
    int64_t guard_min,
    uint8_t is_signed_shift,
    int64_t initial_signed_val,
    uint64_t claimed_bound,
    uint8_t effects_mask,
    uint8_t policy_mask,
    uint64_t* out_computed_bound,
    int32_t* out_error_code
) {
    uint64_t steps = 0;
    if (divisor >= 2) {
        uint64_t cur = v0;
        while (cur > 0) {
            cur /= divisor;
            ++steps;
        }
    }
    uint64_t exact_bound = 0;
    if (!mul_u64_checked(steps, step_cost, exact_bound)) {
        if (out_computed_bound != nullptr) *out_computed_bound = 0;
        if (out_error_code != nullptr) *out_error_code = CC_ERR_OVERFLOW;
        return 0;
    }
    if (out_computed_bound != nullptr) {
        *out_computed_bound = exact_bound;
    }

    if (!check_effect_purity_inline(effects_mask, policy_mask)) {
        if (out_error_code != nullptr) *out_error_code = CC_ERR_EFFECT_PURITY;
        return 0;
    }
    if (divisor < 2 || guard_min < 1 || (is_signed_shift != 0 && initial_signed_val < 0)) {
        if (out_error_code != nullptr) *out_error_code = CC_ERR_HALVING_GUARD;
        return 0;
    }
    if (step_cost < 1) {
        if (out_error_code != nullptr) *out_error_code = CC_ERR_INVALID_ARGS;
        return 0;
    }
    if (exact_bound > claimed_bound) {
        if (out_error_code != nullptr) *out_error_code = CC_ERR_BOUND_EXCEEDED;
        return 0;
    }

    if (out_error_code != nullptr) *out_error_code = CC_OK;
    return 1;
}

COSTCERT_API int32_t costcert_check_corefi_pipeline(
    int32_t num_nodes,
    const uint64_t* node_wcets,
    int32_t num_channels,
    const uint64_t* ch_src,
    const uint64_t* ch_dst,
    const uint64_t* ch_cap,
    const uint64_t* ch_send_cost,
    const uint64_t* ranks,
    const uint64_t* latencies,
    uint64_t claimed_bound,
    uint8_t effects_mask,
    uint8_t policy_mask,
    uint64_t* out_computed_bound,
    int32_t* out_error_code
) {
    if (num_nodes < 1 || num_channels < 0 ||
        node_wcets == nullptr || ranks == nullptr || latencies == nullptr ||
        (num_channels > 0 && (ch_src == nullptr || ch_dst == nullptr || ch_cap == nullptr || ch_send_cost == nullptr))) {
        if (out_computed_bound != nullptr) *out_computed_bound = 0;
        if (out_error_code != nullptr) *out_error_code = CC_ERR_INVALID_ARGS;
        return 0;
    }

    uint64_t max_lat = 0;
    for (int32_t u = 0; u < num_nodes; ++u) {
        if (latencies[u] > max_lat) {
            max_lat = latencies[u];
        }
    }
    if (out_computed_bound != nullptr) {
        *out_computed_bound = max_lat;
    }

    if (!check_effect_purity_inline(effects_mask, policy_mask)) {
        if (out_error_code != nullptr) *out_error_code = CC_ERR_EFFECT_PURITY;
        return 0;
    }

    const uint64_t n_u64 = static_cast<uint64_t>(num_nodes);
    for (int32_t e = 0; e < num_channels; ++e) {
        uint64_t u = ch_src[e];
        uint64_t v = ch_dst[e];
        if (u >= n_u64 || v >= n_u64) {
            if (out_error_code != nullptr) *out_error_code = CC_ERR_INVALID_ARGS;
            return 0;
        }
        if (ch_cap[e] < 1) {
            if (out_error_code != nullptr) *out_error_code = CC_ERR_COREFI_CAPACITY;
            return 0;
        }
        if (!(ranks[u] < ranks[v])) {
            if (out_error_code != nullptr) *out_error_code = CC_ERR_COREFI_CYCLE;
            return 0;
        }
    }

    for (int32_t u = 0; u < num_nodes; ++u) {
        if (node_wcets[u] > latencies[u] || latencies[u] > claimed_bound) {
            if (out_error_code != nullptr) *out_error_code = CC_ERR_COREFI_LATENCY;
            return 0;
        }
    }

    for (int32_t e = 0; e < num_channels; ++e) {
        uint64_t u = ch_src[e];
        uint64_t v = ch_dst[e];
        uint64_t s1 = 0, s2 = 0;
        if (!add_u64_checked(latencies[u], ch_send_cost[e], s1) ||
            !add_u64_checked(s1, node_wcets[v], s2)) {
            if (out_error_code != nullptr) *out_error_code = CC_ERR_OVERFLOW;
            return 0;
        }
        if (s2 > latencies[v]) {
            if (out_error_code != nullptr) *out_error_code = CC_ERR_COREFI_LATENCY;
            return 0;
        }
    }

    if (out_error_code != nullptr) *out_error_code = CC_OK;
    return 1;
}

COSTCERT_API int32_t costcert_check_farkas_batch(
    int32_t batch_size,
    int32_t n_rows,
    int32_t dim,
    const int64_t* rows_batch,
    const int64_t* rhs_batch,
    const int64_t* lam_batch,
    const int64_t* obj_batch,
    const int64_t* bounds_batch,
    const uint8_t* effects_batch,
    const uint8_t* policy_batch,
    int32_t* out_accepts,
    int64_t* out_computed_bounds
) {
    if (batch_size < 0 || n_rows < 0 || dim < 0 || out_accepts == nullptr) {
        return CC_ERR_INVALID_ARGS;
    }
    const int64_t mat_stride = static_cast<int64_t>(n_rows) * static_cast<int64_t>(dim);
    for (int32_t b = 0; b < batch_size; ++b) {
        int32_t err = CC_OK;
        int64_t comp = 0;
        out_accepts[b] = costcert_check_farkas_le(
            n_rows,
            dim,
            rows_batch + static_cast<int64_t>(b) * mat_stride,
            rhs_batch + static_cast<int64_t>(b) * n_rows,
            lam_batch + static_cast<int64_t>(b) * n_rows,
            obj_batch + static_cast<int64_t>(b) * dim,
            bounds_batch[b],
            effects_batch[b],
            policy_batch[b],
            &comp,
            &err
        );
        if (out_computed_bounds != nullptr) {
            out_computed_bounds[b] = comp;
        }
    }
    return CC_OK;
}

COSTCERT_API int32_t costcert_sha256(
    const uint8_t* data,
    size_t len,
    char* out_hex_65
) {
    if (out_hex_65 == nullptr || (len > 0 && data == nullptr)) {
        return CC_ERR_INVALID_ARGS;
    }
    uint32_t h[8] = {
        0x6a09e667u, 0xbb67ae85u, 0x3c6ef372u, 0xa54ff53au,
        0x510e527fu, 0x9b05688cu, 0x1f83d9abu, 0x5be0cd19u
    };
    size_t offset = 0;
    while (offset + 64 <= len) {
        sha256_compress(h, data + offset);
        offset += 64;
    }
    uint8_t tail[128];
    memset(tail, 0, sizeof(tail));
    size_t rem = len - offset;
    if (rem > 0) {
        memcpy(tail, data + offset, rem);
    }
    tail[rem] = 0x80u;
    size_t pad_blocks = (rem < 56) ? 1 : 2;
    uint64_t bit_len = static_cast<uint64_t>(len) * 8ULL;
    size_t len_off = pad_blocks * 64 - 8;
    for (int i = 0; i < 8; ++i) {
        tail[len_off + i] = static_cast<uint8_t>((bit_len >> ((7 - i) * 8)) & 0xFFu);
    }
    sha256_compress(h, tail);
    if (pad_blocks == 2) {
        sha256_compress(h, tail + 64);
    }
    static constexpr char kHex[] = "0123456789abcdef";
    for (int i = 0; i < 8; ++i) {
        for (int nib = 7; nib >= 0; --nib) {
            out_hex_65[i * 8 + (7 - nib)] = kHex[(h[i] >> (nib * 4)) & 0xFu];
        }
    }
    out_hex_65[64] = '\0';
    return CC_OK;
}

} /* extern "C" */
