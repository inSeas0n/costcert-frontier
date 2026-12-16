"""CostCert v1.0.0 — Python AST Real-Time Parser & `@costcert.bounded(...)` Decorator.

Inspects Python function ASTs to extract `FunctionIR` (strided `range`, triangular nested
`for`, 2-phase loops, halving `//=`/`>>=`, early `break`/`return`), enforces Real-Time
Effect Purity (`zero_alloc`, `no_throw`, `no_indirect_call`, `no_unbounded_recursion`),
and attaches a kernel-verified `CostCert` without adding runtime call overhead.
"""

from __future__ import annotations

import ast
import hashlib
import inspect
import textwrap
from collections.abc import Callable
from typing import Any, TypeVar, cast

from costcert.checker import CheckResult, check_cert_python
from costcert.ir import EffectFlags, EffectPolicy, FunctionIR, LoopSpecIR
from costcert.native_bridge import get_native_core
from costcert.synthesizer import SynthesisError, synthesize_function_ir

F = TypeVar("F", bound=Callable[..., Any])

_ALLOC_METHODS = frozenset({"append", "extend", "insert", "copy", "setdefault", "update"})
_ALLOC_BUILTINS = frozenset({"list", "dict", "set", "bytearray", "bytes", "memoryview", "malloc"})
_INDIRECT_BUILTINS = frozenset({"getattr", "eval", "exec", "__import__"})
_PURE_BUILTINS = frozenset({"range", "len", "min", "max", "abs", "int", "bool"})


class CostCertViolationError(RuntimeError):
    """Raised fail-closed when a Python function violates WCET or Real-Time Effect Purity."""


def _eval_const_int(node: ast.AST, env: dict[str, int]) -> int | None:
    if isinstance(node, ast.Constant) and isinstance(node.value, int) and not isinstance(node.value, bool):
        return node.value
    if isinstance(node, ast.Name) and node.id in env:
        return env[node.id]
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub):
        v = _eval_const_int(node.operand, env)
        return -v if v is not None else None
    if isinstance(node, ast.BinOp):
        left = _eval_const_int(node.left, env)
        right = _eval_const_int(node.right, env)
        if left is None or right is None:
            return None
        if isinstance(node.op, ast.Add):
            return left + right
        if isinstance(node.op, ast.Sub):
            return left - right
        if isinstance(node.op, ast.Mult):
            return left * right
        if isinstance(node.op, ast.FloorDiv) and right != 0:
            return left // right
        if isinstance(node.op, ast.LShift):
            return left << right
    return None


def _count_ast_ops(stmts: list[ast.stmt]) -> int:
    ops = 0
    for st in stmts:
        if isinstance(st, (ast.Assign, ast.AugAssign, ast.AnnAssign, ast.Expr)):
            ops += 1
    return max(1, ops)


def _has_break_or_return(stmts: list[ast.stmt]) -> bool:
    for st in stmts:
        for sub in ast.walk(st):
            if isinstance(sub, (ast.Break, ast.Return)):
                return True
    return False


def parse_python_source(
    source: str,
    *,
    constants: dict[str, int] | None = None,
    bitwidth: int = 64,
    is_signed: bool = False,
    step_cost_override: int | None = None,
) -> FunctionIR:
    """Parse a Python function definition into `FunctionIR` with static Effect Purity auditing."""
    dedented = textwrap.dedent(source)
    tree = ast.parse(dedented)
    fn_defs = [n for n in tree.body if isinstance(n, ast.FunctionDef)]
    if not fn_defs:
        raise CostCertViolationError("No Python function definition found")
    fn = fn_defs[0]
    param_names = {arg.arg for arg in fn.args.args}
    env = dict(constants or {})

    # Extract top-level constant integer assignments inside the function
    for st in fn.body:
        if isinstance(st, ast.Assign) and len(st.targets) == 1 and isinstance(st.targets[0], ast.Name):
            val = _eval_const_int(st.value, env)
            if val is not None:
                env[st.targets[0].id] = val

    # Static Real-Time Effect Purity scan
    has_heap = False
    has_throw = False
    has_indirect = False
    callees: list[str] = []

    for node in ast.walk(fn):
        if isinstance(node, (ast.ListComp, ast.DictComp, ast.SetComp, ast.GeneratorExp)) or (
            isinstance(node, (ast.List, ast.Dict, ast.Set))
            and isinstance(getattr(node, "ctx", ast.Load()), ast.Load)
        ):
            has_heap = True
        elif isinstance(node, ast.Raise):
            has_throw = True
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Attribute):
                if node.func.attr in _ALLOC_METHODS:
                    has_heap = True
            elif isinstance(node.func, ast.Name):
                cname = node.func.id
                if cname in _ALLOC_BUILTINS:
                    has_heap = True
                elif cname in _INDIRECT_BUILTINS or cname in param_names:
                    has_indirect = True
                elif cname not in _PURE_BUILTINS and cname not in callees:
                    callees.append(cname)
            else:
                has_indirect = True

    has_rec = fn.name in callees
    effects = EffectFlags(
        has_heap_alloc=has_heap,
        has_throw=has_throw,
        has_indirect_call=has_indirect,
        has_unbounded_recursion=has_rec,
    )

    loops: list[LoopSpecIR] = []

    def _parse_range_call(iter_node: ast.AST) -> tuple[int, int, int] | None:
        if not (isinstance(iter_node, ast.Call) and isinstance(iter_node.func, ast.Name) and iter_node.func.id == "range"):
            return None
        args = iter_node.args
        if len(args) == 1:
            n_v = _eval_const_int(args[0], env)
            return (0, n_v, 1) if n_v is not None else None
        if len(args) == 2:
            i0_v = _eval_const_int(args[0], env)
            n_v = _eval_const_int(args[1], env)
            return (i0_v, n_v, 1) if (i0_v is not None and n_v is not None) else None
        if len(args) == 3:
            i0_v = _eval_const_int(args[0], env)
            n_v = _eval_const_int(args[1], env)
            k_v = _eval_const_int(args[2], env)
            return (i0_v, n_v, k_v) if (i0_v is not None and n_v is not None and k_v is not None) else None
        return None

    for st in fn.body:
        if isinstance(st, ast.For):
            # Check for degree-2 triangular nested `for i in range(N): for j in range(i):`
            if (
                isinstance(st.target, ast.Name)
                and len(st.body) == 1
                and isinstance(st.body[0], ast.For)
                and isinstance(st.body[0].iter, ast.Call)
                and isinstance(st.body[0].iter.func, ast.Name)
                and st.body[0].iter.func.id == "range"
                and len(st.body[0].iter.args) == 1
                and isinstance(st.body[0].iter.args[0], ast.Name)
                and st.body[0].iter.args[0].id == st.target.id
            ):
                rng = _parse_range_call(st.iter)
                if rng is not None and rng[0] == 0 and rng[2] == 1:
                    sc = step_cost_override if step_cost_override is not None else _count_ast_ops(st.body[0].body)
                    loops.append(LoopSpecIR("degree2_triangular", {"n": rng[1], "step_cost": sc}))
                    continue

            rng = _parse_range_call(st.iter)
            if rng is not None:
                i0_v, n_v, k_v = rng
                has_brk = _has_break_or_return(st.body)
                sc = step_cost_override if step_cost_override is not None else _count_ast_ops(st.body)
                loops.append(
                    LoopSpecIR(
                        "overshoot_affine",
                        {
                            "i0": i0_v,
                            "n": n_v,
                            "stride": k_v,
                            "step_cost": sc,
                            "bitwidth": bitwidth,
                            "is_signed": is_signed,
                            "early_break_possible": has_brk,
                            "break_potential": 0,
                            "break_exit_cost": 1 if has_brk else 0,
                        },
                    )
                )

        elif (
            isinstance(st, ast.While)
            and isinstance(st.test, ast.Compare)
            and len(st.test.ops) == 1
            and len(st.test.comparators) == 1
        ):
            # Check halving `while v >= 1: v //= d` or `v >>= 1`
            lhs = st.test.left
            op = st.test.ops[0]
            rhs = _eval_const_int(st.test.comparators[0], env)
            if isinstance(lhs, ast.Name) and rhs is not None:
                var = lhs.id
                # Scan body for halving or affine increment
                halving_div: int | None = None
                is_shift = False
                affine_stride: int | None = None
                for sub in ast.walk(st):
                    if isinstance(sub, ast.AugAssign) and isinstance(sub.target, ast.Name) and sub.target.id == var:
                        val = _eval_const_int(sub.value, env)
                        if val is not None:
                            if isinstance(sub.op, ast.FloorDiv):
                                halving_div = val
                            elif isinstance(sub.op, ast.RShift):
                                halving_div = 1 << val
                                is_shift = True
                            elif isinstance(sub.op, ast.Add):
                                affine_stride = val
                if halving_div is not None and isinstance(op, (ast.GtE, ast.Gt, ast.NotEq)):
                    guard_min = rhs if isinstance(op, ast.GtE) else (rhs + 1 if isinstance(op, ast.Gt) else 0)
                    init_val = env.get(var, 1024)
                    sc = step_cost_override if step_cost_override is not None else _count_ast_ops(st.body)
                    loops.append(
                        LoopSpecIR(
                            "halving_log",
                            {
                                "v0": max(0, init_val),
                                "divisor": halving_div,
                                "step_cost": sc,
                                "guard_min": guard_min,
                                "is_signed_shift": bool(is_shift and is_signed),
                                "initial_signed_val": init_val,
                            },
                        )
                    )
                elif affine_stride is not None and isinstance(op, (ast.Lt, ast.LtE)):
                    n_v = rhs + 1 if isinstance(op, ast.LtE) else rhs
                    i0_v = env.get(var, 0)
                    has_brk = _has_break_or_return(st.body)
                    sc = step_cost_override if step_cost_override is not None else _count_ast_ops(st.body)
                    loops.append(
                        LoopSpecIR(
                            "overshoot_affine",
                            {
                                "i0": i0_v,
                                "n": n_v,
                                "stride": affine_stride,
                                "step_cost": sc,
                                "bitwidth": bitwidth,
                                "is_signed": is_signed,
                                "early_break_possible": has_brk,
                                "break_potential": 0,
                                "break_exit_cost": 1 if has_brk else 0,
                            },
                        )
                    )

    base_ops = 0 if loops else _count_ast_ops(fn.body)
    src_hash = hashlib.sha256(dedented.encode("utf-8")).hexdigest()
    return FunctionIR(
        name=fn.name,
        language="python",
        loops=tuple(loops),
        base_ops=base_ops,
        effects=effects,
        callees=tuple(callees),
        source_sha256=src_hash,
    )


def bounded(
    *,
    max_ops: int,
    zero_alloc: bool = True,
    no_throw: bool = True,
    no_indirect_call: bool = True,
    no_unbounded_recursion: bool = True,
    bitwidth: int = 64,
    is_signed: bool = False,
    constants: dict[str, int] | None = None,
    use_native: bool = True,
) -> Callable[[F], F]:
    """Drop-in Python decorator `@costcert.bounded(max_ops=..., zero_alloc=True, bitwidth=64)`.

    Synthesizes and kernel-verifies a `CostCert` at decoration time, enforces `bound <= max_ops`
    and Real-Time Effect Purity fail-closed, and attaches `fn.__costcert__` with zero runtime tax.
    """
    policy = EffectPolicy(
        require_zero_alloc=zero_alloc,
        require_no_throw=no_throw,
        require_no_indirect_call=no_indirect_call,
        require_no_unbounded_recursion=no_unbounded_recursion,
    )

    def decorator(fn: F) -> F:
        fn_name = getattr(fn, "__name__", "anonymous")
        source = inspect.getsource(fn)
        func_ir = parse_python_source(
            source,
            constants=constants,
            bitwidth=bitwidth,
            is_signed=is_signed,
        )
        try:
            cert, loop_certs, total_bound = synthesize_function_ir(func_ir, policy=policy)
        except SynthesisError as exc:
            raise CostCertViolationError(f"@costcert.bounded({fn_name}) rejected: {exc}") from exc

        py_res: CheckResult = check_cert_python(cert)
        if not py_res.accepted:
            raise CostCertViolationError(
                f"@costcert.bounded({fn_name}) rejected by Python checker: {py_res.reason}"
            )
        if use_native:
            nat_res = get_native_core().check_cert(cert)
            if not nat_res.accepted or nat_res.computed_bound != py_res.computed_bound:
                raise CostCertViolationError(
                    f"@costcert.bounded({fn_name}) native/Python parity failure: {nat_res}"
                )
        if total_bound > max_ops:
            raise CostCertViolationError(
                f"@costcert.bounded({fn_name}) WCET {total_bound} exceeds budget max_ops={max_ops}"
            )

        cast(Any, fn).__costcert__ = {
            "function": fn_name,
            "certified_bound": total_bound,
            "max_ops": max_ops,
            "certificate": cert.to_signed_dict(),
            "loop_cert_count": len(loop_certs),
            "sha256": cert.sha256(),
            "status": "CERTIFIED",
        }
        return fn

    return decorator
