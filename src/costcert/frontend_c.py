"""CostCert v1.0.0 — Pure-Python C/C++ Real-Time Subset Parser & Effect Purity Gate.

Zero Clang plugin dependency (beats Law 5A1 high switching cost): parses canonical
real-time C/C++ loop patterns (overshoot-safe strided affine, degree-2 triangular nested,
2-phase mode-switching, multiplicative-halving/bit-shift, CFGKAT break/return, fixed-width
uint32_t/int32_t/uint64_t/int64_t types) and performs static Real-Time Effect Purity
auditing (`zero_alloc`, `no_throw`, `no_indirect_call`, `no_unbounded_recursion`).
"""

from __future__ import annotations

import contextlib
import hashlib
import re
from typing import Any

from costcert.ir import EffectFlags, FunctionIR, LoopSpecIR

_HEAP_ALLOC_RE = re.compile(
    r"\b(?:malloc|calloc|realloc|aligned_alloc|posix_memalign|free|operator\s+new|new\b|delete\b|"
    r"std::vector|std::string|std::map|std::unordered_map|push_back|emplace_back|strdup)\b"
)
_THROW_RE = re.compile(r"\b(?:throw|try|catch|__cxa_throw)\b")
_INDIRECT_CALL_RE = re.compile(r"\(\s*\*\s*[A-Za-z_]\w*\s*\)\s*\(")
_FN_PTR_DECL_RE = re.compile(r"\(\s*\*\s*([A-Za-z_]\w*)\s*\)\s*\(")

_FUNC_HEADER_RE = re.compile(
    r"(?:static\s+|inline\s+|const\s+|extern\s+)*"
    r"(?:unsigned\s+|signed\s+)?(?:void|int|long|short|char|float|double|bool|"
    r"uint8_t|uint16_t|uint32_t|uint64_t|int8_t|int16_t|int32_t|int64_t|size_t)\s*\*?\s+"
    r"([A-Za-z_]\w*)\s*\(([^)]*)\)\s*\{"
)

_C_KEYWORDS = frozenset(
    {
        "if",
        "else",
        "for",
        "while",
        "do",
        "switch",
        "case",
        "return",
        "break",
        "continue",
        "sizeof",
        "static_cast",
        "reinterpret_cast",
        "const_cast",
    }
)


def _strip_comments(source: str) -> str:
    no_block = re.sub(r"/\*.*?\*/", " ", source, flags=re.DOTALL)
    return re.sub(r"//[^\n]*", "", no_block)


def _infer_type_width(type_str: str, default_bitwidth: int) -> tuple[int, bool]:
    t = type_str.strip()
    if "uint32_t" in t or "unsigned int" in t or t == "unsigned":
        return 32, False
    if "int32_t" in t or t == "int" or "signed int" in t:
        return 32, True
    if "uint64_t" in t or "size_t" in t or "unsigned long long" in t:
        return 64, False
    if "int64_t" in t or "long long" in t:
        return 64, True
    return default_bitwidth, False


def _parse_int_literal(token: str, constants: dict[str, int]) -> int:
    tok = token.strip().rstrip("uUlL")
    if tok in constants:
        return constants[tok]
    if tok == "UINT32_MAX":
        return (1 << 32) - 1
    if tok == "INT32_MAX":
        return (1 << 31) - 1
    if tok == "UINT64_MAX":
        return (1 << 64) - 1
    if tok == "INT64_MAX":
        return (1 << 63) - 1
    if tok.startswith(("0x", "0X")):
        return int(tok, 16)
    return int(tok)


def _extract_brace_block(src: str, open_idx: int) -> tuple[str, int]:
    depth = 0
    for idx in range(open_idx, len(src)):
        ch = src[idx]
        if ch == "{":
            depth += 1
        elif ch == "}":
            depth -= 1
            if depth == 0:
                return src[open_idx + 1 : idx], idx + 1
    return src[open_idx + 1 :], len(src)


def _count_body_ops(body: str) -> int:
    """Count primitive real-time statement operations inside a loop body (minimum 1)."""
    # Strip control keywords and stray braces, counting meaningful assignments / operations
    stmts = [s.strip(" \t\r\n{}") for s in body.split(";")]
    ops = 0
    for s in stmts:
        if not s or s.startswith(("if", "else", "break", "continue", "return", "for", "while")):
            continue
        ops += 1
    return max(1, ops)


def _detect_early_break(body: str) -> tuple[bool, int, int]:
    """Detect CFGKAT early `break`/`return` and check explicit negative-potential annotations."""
    has_break = bool(re.search(r"\b(?:break|return)\b", body))
    if not has_break:
        return False, 0, 0
    # Check optional explicit negative-potential marker `/* @break_potential=-3 */` or `break_potential = -3`
    m_pot = re.search(r"break_potential\s*=\s*(-?\d+)", body)
    pot = int(m_pot.group(1)) if m_pot else 0
    m_cost = re.search(r"break_exit_cost\s*=\s*(\d+)", body)
    exit_cost = int(m_cost.group(1)) if m_cost else 1
    return True, pot, exit_cost


def analyze_c_effects(source: str, func_name: str, callees: tuple[str, ...]) -> EffectFlags:
    """Static Real-Time Effect Purity gate for C/C++ source."""
    clean = _strip_comments(source)
    has_heap = bool(_HEAP_ALLOC_RE.search(clean))
    has_throw = bool(_THROW_RE.search(clean))
    has_indirect = bool(_INDIRECT_CALL_RE.search(clean))

    # Also catch function-pointer parameter calls like `cb(x)` when `(*cb)` declared in signature
    if not has_indirect:
        for m in _FN_PTR_DECL_RE.finditer(clean):
            ptr_name = m.group(1)
            if re.search(rf"\b{re.escape(ptr_name)}\s*\(", clean):
                has_indirect = True
                break

    has_rec = func_name in callees
    return EffectFlags(
        has_heap_alloc=has_heap,
        has_throw=has_throw,
        has_indirect_call=has_indirect,
        has_unbounded_recursion=has_rec,
    )


def parse_c_function(
    source: str,
    *,
    constants: dict[str, int] | None = None,
    default_bitwidth: int = 32,
    step_cost_override: int | None = None,
) -> FunctionIR:
    """Parse a C/C++ real-time function into self-contained `FunctionIR`."""
    consts = dict(constants or {})
    # Keep raw source for optional @break_potential annotations, stripped source for parsing
    clean = _strip_comments(source)

    # Extract `#define NAME VAL` and `const ... NAME = VAL;`
    for m in re.finditer(r"#define\s+([A-Za-z_]\w*)\s+(-?(?:0x[0-9a-fA-F]+|\d+))[uUlL]*", clean):
        consts.setdefault(m.group(1), int(m.group(2), 0))
    for m in re.finditer(
        r"\bconst\s+(?:unsigned\s+|signed\s+)?(?:int|uint32_t|int32_t|uint64_t|int64_t|size_t)\s+"
        r"([A-Za-z_]\w*)\s*=\s*(-?(?:0x[0-9a-fA-F]+|\d+))[uUlL]*\s*;",
        clean,
    ):
        consts.setdefault(m.group(1), int(m.group(2), 0))

    m_fn = _FUNC_HEADER_RE.search(clean)
    func_name = m_fn.group(1) if m_fn else "anonymous_c_fn"
    body_start = m_fn.end() - 1 if m_fn else 0
    fn_body = _extract_brace_block(clean, body_start)[0] if m_fn else clean

    # Collect direct callees (excluding C keywords, allocators, and function header)
    callees_set: list[str] = []
    for m_call in re.finditer(r"\b([A-Za-z_]\w*)\s*\(", fn_body):
        cname = m_call.group(1)
        if cname not in _C_KEYWORDS and cname not in callees_set and not _HEAP_ALLOC_RE.fullmatch(cname):
            callees_set.append(cname)
    callees = tuple(callees_set)

    # Check effects on full source (including header for function pointer params)
    effects = analyze_c_effects(source, func_name, callees)

    # Detect local scalar initializations (e.g., `int32_t v = -1;`, `uint32_t i = 0;`)
    var_types: dict[str, tuple[int, bool]] = {}
    var_inits: dict[str, int] = {}
    for m_var in re.finditer(
        r"\b(uint32_t|int32_t|uint64_t|int64_t|size_t|unsigned\s+int|unsigned|int)\s+"
        r"([A-Za-z_]\w*)\s*=\s*(-?(?:0x[0-9a-fA-F]+|\d+|[A-Za-z_]\w*))[uUlL]*\s*;",
        fn_body,
    ):
        w, signed = _infer_type_width(m_var.group(1), default_bitwidth)
        var_types[m_var.group(2)] = (w, signed)
        with contextlib.suppress(ValueError):
            var_inits[m_var.group(2)] = _parse_int_literal(m_var.group(3), consts)
    if m_fn:
        for param in m_fn.group(2).split(","):
            mp = re.search(
                r"\b(uint32_t|int32_t|uint64_t|int64_t|size_t|unsigned\s+int|unsigned|int)\s+([A-Za-z_]\w*)\b",
                param,
            )
            if mp:
                var_types[mp.group(2)] = _infer_type_width(mp.group(1), default_bitwidth)

    loops: list[LoopSpecIR] = []

    # Pattern 1: Degree-2 Triangular Nested Loop:
    # `for (... i = 0; i < N; i++) { for (... j = 0; j < i; j++) { ... } }`
    tri_re = re.compile(
        r"for\s*\(\s*(?:(?:uint32_t|int32_t|uint64_t|int64_t|size_t|unsigned\s+int|unsigned|int)\s+)?"
        r"([A-Za-z_]\w*)\s*=\s*0[uUlL]*\s*;\s*\1\s*<\s*([A-Za-z0-9_]+)\s*;\s*(?:\+\+\1|\1\+\+|\1\s*\+=\s*1)\s*\)\s*\{?"
        r"\s*for\s*\(\s*(?:(?:uint32_t|int32_t|uint64_t|int64_t|size_t|unsigned\s+int|unsigned|int)\s+)?"
        r"([A-Za-z_]\w*)\s*=\s*0[uUlL]*\s*;\s*\3\s*<\s*\1\s*;\s*(?:\+\+\3|\3\+\+|\3\s*\+=\s*1)\s*\)\s*\{",
        flags=re.DOTALL,
    )
    matched_spans: list[tuple[int, int]] = []
    for m in tri_re.finditer(fn_body):
        n_val = _parse_int_literal(m.group(2), consts)
        inner_body, end_idx = _extract_brace_block(fn_body, m.end() - 1)
        sc = step_cost_override if step_cost_override is not None else _count_body_ops(inner_body)
        loops.append(LoopSpecIR("degree2_triangular", {"n": n_val, "step_cost": sc}))
        matched_spans.append((m.start(), end_idx))

    def _overlaps(pos: int) -> bool:
        return any(a <= pos < b for a, b in matched_spans)

    # Pattern 2: 2-Phase Mode-Switching Loop (`phase == 0` -> flip at `x == N` -> `phase == 1` descend)
    if re.search(r"\bphase\s*==\s*0\b", fn_body) and re.search(r"\bphase\s*=\s*1\b", fn_body):
        m_lim = re.search(r"\b([A-Za-z_]\w*)\s*<\s*([A-Za-z0-9_]+)", fn_body)
        lim_val = _parse_int_literal(m_lim.group(2), consts) if m_lim else consts.get("N", 10)
        x0_val = var_inits.get("x", 0)
        rev_flip = bool(re.search(r"\bphase\s*=\s*0\b", fn_body.split("phase = 1", 1)[-1]))
        sc = step_cost_override if step_cost_override is not None else 1
        loops.append(
            LoopSpecIR(
                "two_phase",
                {
                    "x0": x0_val,
                    "limit_n": lim_val,
                    "step_cost0": sc,
                    "step_cost1": sc,
                    "flip_cost": 1,
                    "reverse_flip_allowed": rev_flip,
                },
            )
        )
        matched_spans.append((0, len(fn_body)))

    # Pattern 3: Multiplicative-Halving / Bit-Shift While Loop
    # `while (v >= 1) { ... v >>= 1; }` or `while (v > 0) { v /= d; }` or buggy `while (v >= 0)` / `while (v != 0)`
    halv_re = re.compile(
        r"while\s*\(\s*([A-Za-z_]\w*)\s*(>=|>|!=)\s*(-?\d+)\s*\)\s*\{",
        flags=re.DOTALL,
    )
    for m in halv_re.finditer(fn_body):
        if _overlaps(m.start()):
            continue
        var = m.group(1)
        op = m.group(2)
        rhs_num = int(m.group(3))
        body, end_idx = _extract_brace_block(fn_body, m.end() - 1)
        m_shr = re.search(rf"\b{re.escape(var)}\s*(?:>>=\s*(\d+)|=\s*{re.escape(var)}\s*>>\s*(\d+))", body)
        m_div = re.search(rf"\b{re.escape(var)}\s*(?:/=\s*(\d+)|=\s*{re.escape(var)}\s*/\s*(\d+))", body)
        if m_shr or m_div:
            if m_shr:
                sh = int(m_shr.group(1) or m_shr.group(2))
                divisor = 1 << sh
            else:
                assert m_div is not None
                divisor = int(m_div.group(1) or m_div.group(2))
            _, is_signed = var_types.get(var, (default_bitwidth, False))
            init_signed = var_inits.get(var, consts.get(var, consts.get("N", 1024)))
            if op == ">=":
                guard_min = rhs_num
            elif op == ">":
                guard_min = rhs_num + 1
            else:
                # `v != 0`: allows negative numbers on signed types (BUG3!)
                guard_min = 0 if is_signed else 1
            sc = step_cost_override if step_cost_override is not None else _count_body_ops(body)
            loops.append(
                LoopSpecIR(
                    "halving_log",
                    {
                        "v0": max(0, init_signed),
                        "divisor": divisor,
                        "step_cost": sc,
                        "guard_min": guard_min,
                        "is_signed_shift": bool(m_shr and is_signed),
                        "initial_signed_val": init_signed,
                    },
                )
            )
            matched_spans.append((m.start(), end_idx))

    # Pattern 4: Strided Affine `for` Loop
    for_re = re.compile(
        r"for\s*\(\s*(uint32_t|int32_t|uint64_t|int64_t|size_t|unsigned\s+int|unsigned|int)?\s*"
        r"([A-Za-z_]\w*)\s*=\s*([A-Za-z0-9_]+)\s*;\s*"
        r"\2\s*(<|<=)\s*([A-Za-z0-9_]+)\s*;\s*"
        r"(?:\+\+\2|\2\+\+|\2\s*\+=\s*([A-Za-z0-9_]+)|\2\s*=\s*\2\s*\+\s*([A-Za-z0-9_]+))\s*\)\s*\{",
        flags=re.DOTALL,
    )
    for m in for_re.finditer(fn_body):
        if _overlaps(m.start()):
            continue
        type_tok = m.group(1) or ""
        var = m.group(2)
        i0_val = _parse_int_literal(m.group(3), consts)
        cmp_op = m.group(4)
        n_raw = _parse_int_literal(m.group(5), consts)
        n_val = n_raw + 1 if cmp_op == "<=" else n_raw
        stride_tok = m.group(6) or m.group(7)
        stride_val = _parse_int_literal(stride_tok, consts) if stride_tok else 1
        if type_tok:
            bw, is_signed = _infer_type_width(type_tok, default_bitwidth)
        else:
            bw, is_signed = var_types.get(var, (default_bitwidth, False))
        body, end_idx = _extract_brace_block(fn_body, m.end() - 1)
        # Check raw source around the loop body for break_potential annotations
        raw_brk, brk_pot, brk_cost = _detect_early_break(source)
        body_brk, _, _ = _detect_early_break(body)
        has_brk = body_brk
        sc = step_cost_override if step_cost_override is not None else _count_body_ops(body)
        loops.append(
            LoopSpecIR(
                "overshoot_affine",
                {
                    "i0": i0_val,
                    "n": n_val,
                    "stride": stride_val,
                    "step_cost": sc,
                    "bitwidth": bw,
                    "is_signed": is_signed,
                    "early_break_possible": has_brk and raw_brk,
                    "break_potential": brk_pot if has_brk else 0,
                    "break_exit_cost": brk_cost if has_brk else 0,
                },
            )
        )
        matched_spans.append((m.start(), end_idx))

    # Pattern 5: Strided Affine `while (i < N) { ... i += k; }`
    while_aff_re = re.compile(
        r"while\s*\(\s*([A-Za-z_]\w*)\s*(<|<=)\s*([A-Za-z0-9_]+)\s*\)\s*\{",
        flags=re.DOTALL,
    )
    for m in while_aff_re.finditer(fn_body):
        if _overlaps(m.start()):
            continue
        var = m.group(1)
        cmp_op = m.group(2)
        n_raw = _parse_int_literal(m.group(3), consts)
        n_val = n_raw + 1 if cmp_op == "<=" else n_raw
        body, end_idx = _extract_brace_block(fn_body, m.end() - 1)
        m_inc = re.search(
            rf"\b{re.escape(var)}\s*(?:\+=\s*([A-Za-z0-9_]+)|\+\+|=\s*{re.escape(var)}\s*\+\s*([A-Za-z0-9_]+))",
            body,
        )
        if m_inc:
            stride_tok = m_inc.group(1) or m_inc.group(2)
            stride_val = _parse_int_literal(stride_tok, consts) if stride_tok else 1
            bw, is_signed = var_types.get(var, (default_bitwidth, False))
            i0_val = var_inits.get(var, 0)
            body_brk, _, _ = _detect_early_break(body)
            _, brk_pot, brk_cost = _detect_early_break(source)
            sc = step_cost_override if step_cost_override is not None else _count_body_ops(body)
            loops.append(
                LoopSpecIR(
                    "overshoot_affine",
                    {
                        "i0": i0_val,
                        "n": n_val,
                        "stride": stride_val,
                        "step_cost": sc,
                        "bitwidth": bw,
                        "is_signed": is_signed,
                        "early_break_possible": body_brk,
                        "break_potential": brk_pot if body_brk else 0,
                        "break_exit_cost": brk_cost if body_brk else 0,
                    },
                )
            )
            matched_spans.append((m.start(), end_idx))

    base_ops = 0 if loops else max(1, _count_body_ops(fn_body))
    src_hash = hashlib.sha256(source.encode("utf-8")).hexdigest()
    return FunctionIR(
        name=func_name,
        language="c",
        loops=tuple(loops),
        base_ops=base_ops,
        effects=effects,
        callees=callees,
        source_sha256=src_hash,
    )


def execute_loop_ir_instrumented(
    loop: LoopSpecIR,
    *,
    fuel: int = 200_000,
    trigger_break_at: int | None = None,
) -> dict[str, Any]:
    """Live instrumented step-counter execution for 4-way semantic-fidelity verification."""
    p = loop.params
    if loop.kind == "overshoot_affine":
        i = int(p.get("i0", 0))
        n = int(p["n"])
        stride = int(p.get("stride", 1))
        step_cost = int(p.get("step_cost", 1))
        bw = int(p.get("bitwidth", 0))
        is_signed = bool(p.get("is_signed", False))
        mask = (1 << bw) - 1 if bw in (32, 64) else 0
        sign_bit = (1 << (bw - 1)) if bw in (32, 64) else 0
        cost = 0
        iters = 0
        broke = False
        while i < n:
            if iters >= fuel:
                return {"terminated": False, "observed_cost": cost, "iters": iters, "reason": "FUEL_EXHAUSTED"}
            if trigger_break_at is not None and iters == trigger_break_at:
                cost += int(p.get("break_exit_cost", 0))
                broke = True
                break
            cost += step_cost
            iters += 1
            i_next = i + stride
            if bw in (32, 64):
                i_next &= mask
                if is_signed and (i_next & sign_bit):
                    i_next -= 1 << bw
            i = i_next
        return {"terminated": True, "observed_cost": cost, "iters": iters, "early_break": broke}

    if loop.kind == "degree2_triangular":
        n = int(p["n"])
        step_cost = int(p.get("step_cost", 1))
        cost = 0
        iters = 0
        for ii in range(n):
            for _jj in range(ii):
                if iters >= fuel:
                    return {"terminated": False, "observed_cost": cost, "iters": iters, "reason": "FUEL_EXHAUSTED"}
                cost += step_cost
                iters += 1
        return {"terminated": True, "observed_cost": cost, "iters": iters}

    if loop.kind == "two_phase":
        x = int(p.get("x0", 0))
        lim = int(p["limit_n"])
        c0 = int(p.get("step_cost0", 1))
        c1 = int(p.get("step_cost1", 1))
        cflip = int(p.get("flip_cost", 0))
        rev = bool(p.get("reverse_flip_allowed", False))
        phase = 0
        cost = 0
        iters = 0
        while not (phase == 1 and x == 0):
            if iters >= fuel:
                return {"terminated": False, "observed_cost": cost, "iters": iters, "reason": "FUEL_EXHAUSTED"}
            if phase == 0:
                if x < lim:
                    x += 1
                    cost += c0
                else:
                    phase = 1
                    cost += cflip
            else:
                if x > 1 or not rev:
                    x -= 1
                    cost += c1
                else:
                    phase = 0
                    cost += cflip
            iters += 1
        return {"terminated": True, "observed_cost": cost, "iters": iters}

    if loop.kind == "halving_log":
        v = int(p.get("initial_signed_val", p["v0"]))
        divisor = int(p.get("divisor", 2))
        step_cost = int(p.get("step_cost", 1))
        guard_min = int(p.get("guard_min", 1))
        is_signed_shift = bool(p.get("is_signed_shift", False))
        cost = 0
        iters = 0
        while (v != 0 if (is_signed_shift and v < 0) else v >= guard_min):
            if iters >= fuel:
                return {"terminated": False, "observed_cost": cost, "iters": iters, "reason": "FUEL_EXHAUSTED"}
            cost += step_cost
            iters += 1
            v = (v >> 1) if (is_signed_shift and divisor == 2) else (v // divisor)
        return {"terminated": True, "observed_cost": cost, "iters": iters}

    if loop.kind == "straight_line":
        ops = max(1, int(p.get("ops", 1)))
        return {"terminated": True, "observed_cost": ops, "iters": 1}

    return {"terminated": False, "observed_cost": 0, "iters": 0, "reason": f"UNKNOWN_KIND:{loop.kind}"}
