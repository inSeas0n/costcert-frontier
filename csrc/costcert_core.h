/*
 * CostCert v1.0.0 — Frozen C-ABI Header (`costcert_core.h`)
 * Zero-dependency C++20/AVX-512F 128-bit overflow-checked pure-integer
 * Farkas / Overshoot-Affine / Degree-2 / 2-Phase / Halving / NO_WRAP / CoreFi-DAG
 * certificate validator + canonical FIPS 180-4 SHA-256 digest.
 */

#ifndef COSTCERT_CORE_H
#define COSTCERT_CORE_H

#include <stddef.h>
#include <stdint.h>

#ifdef _WIN32
#  ifdef COSTCERT_BUILD_DLL
#    define COSTCERT_API __declspec(dllexport)
#  else
#    define COSTCERT_API __declspec(dllimport)
#  endif
#else
#  define COSTCERT_API __attribute__((visibility("default")))
#endif

#ifdef __cplusplus
extern "C" {
#endif

/* Effect bitmask flags (shared with Lean EffectFlags / EffectPolicy) */
#define CC_EFF_HEAP_ALLOC          0x01u
#define CC_EFF_THROW               0x02u
#define CC_EFF_INDIRECT_CALL       0x04u
#define CC_EFF_UNBOUNDED_RECURSION 0x08u
#define CC_EFF_ALL_STRICT          0x0Fu

/* Fail-closed error codes */
#define CC_OK                       0
#define CC_ERR_INVALID_ARGS         1
#define CC_ERR_EFFECT_PURITY        2
#define CC_ERR_NEG_MULTIPLIER       3
#define CC_ERR_FARKAS_MISMATCH      4
#define CC_ERR_BOUND_EXCEEDED       5
#define CC_ERR_OVERFLOW             6
#define CC_ERR_NOWRAP_VIOLATION     7
#define CC_ERR_NEG_BREAK_POTENTIAL  8
#define CC_ERR_BAD_SCALE            9
#define CC_ERR_CROSS_PHASE_MONO    10
#define CC_ERR_HALVING_GUARD       11
#define CC_ERR_COREFI_CYCLE        12
#define CC_ERR_COREFI_CAPACITY     13
#define CC_ERR_COREFI_LATENCY      14

COSTCERT_API int32_t costcert_abi_version(void);
COSTCERT_API int32_t costcert_has_avx512f(void);

COSTCERT_API int32_t costcert_check_effect_purity(
    uint8_t effects_mask,
    uint8_t policy_mask
);

/* Exact 128-bit overflow-checked pure-integer Farkas checker (AVX-512F accelerated) */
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
);

/* Overshoot-safe scaled strided affine + BitVec 32/64 NO_WRAP + CFGKAT early-exit checker */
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
);

/* Degree-2 lifted bilinear triangular exact potential checker */
COSTCERT_API int32_t costcert_check_degree2_triangular(
    uint64_t n,
    uint64_t step_cost,
    uint64_t scale,
    uint64_t claimed_bound,
    uint8_t effects_mask,
    uint8_t policy_mask,
    uint64_t* out_computed_bound,
    int32_t* out_error_code
);

/* 2-phase lexicographic piecewise-affine potential checker with cross-phase monotonicity */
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
);

/* Pure-integer multiplicative-halving logarithmic checker (0 floats, 0 logs) */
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
);

/* CoreFi drop-on-full bounded shared-memory ring-buffer DAG & tropical (max,+) WCET checker */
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
);

/* High-throughput batched Farkas checker (uniform shape, AVX-512F accelerated) */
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
);

/* Canonical FIPS 180-4 SHA-256 hex digest (writes 64 lowercase hex chars + NUL) */
COSTCERT_API int32_t costcert_sha256(
    const uint8_t* data,
    size_t len,
    char* out_hex_65
);

#ifdef __cplusplus
}
#endif

#endif /* COSTCERT_CORE_H */
