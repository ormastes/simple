# Self-hosted compiler: a nested function cannot call itself

**Status:** VERIFICATION PENDING (P2)
**Date:** 2026-12-22

```simple
fn main():
    fn fact(n: i64) -> i64:
        if n <= 1:
            return 1
        n * fact(n - 1)
    print("{fact(5)}")
```

`simple run` on the seed prints `120`. The self-hosted compiler refuses the program:

```
HIR lowering error: unresolved name: fact at rec.spl:5:13
```

It also stops `test/01_unit/lib/common/immut/persistent_sorted_map_spec.spl` (nested `llrb_height`, lines 594-600) from compiling there.

## Measured on

- rc.78 `simple-runtime` (pure-Simple Stage 2), sha256 `737153014fed8853d82bcb003a9786ddc26317362cd1adb2531edc4f75829a08`, source `780272508af9a753f63165f34ea8ac3493682e04`, linux aarch64.
- Rust seed sha256 `cd0ff39649dd6eced845d320c41dab1f1576b504d8197a066f65cac1ee3b503b`, source `e5b03157716`.

## Cause

`fn NAME(...)` in statement position is parsed as `val NAME = <lambda>`, and a `val` name is defined only after its initializer is lowered. A nested name equal to a module function was worse: the self-call silently ran the module function.

The seed's JIT has the same gap and falls back to the interpreter, with a log line saying so.

## Fix

- The parser marks the lambda of a named nested function (`fn` and `me`); the bridge sets `Stmt.binds_named_fn`. HIR lowering then defines the name before the body and binds that same symbol. `val f = \x: f(x)` is not marked and behaves as before. `me NAME` also keeps its declared return type now.
- MIR (`mir_lowering_stmts.spl`, `lower_lambda_value_for_type`): a function that calls itself is never expanded inline. In its body the name is the environment handle the function was entered with, or its own code pointer when it captures nothing, so it is not a capture.
- HIR interpreter: the closure carries `self_name` and binds itself on each call. A local closure now wins over a module function of the same name.
- Type inference binds the name before the body.

## Evidence

`test/01_unit/compiler/mir/nested_fn_self_call_spec.spl` runs each program on the HIR interpreter and as LLVM IR built with clang, compiler source on the Rust seed. Before the fix 3 of 11 passed (`unresolved name: fact`, and `1000 | 1001` for the module-shadowing case); after it 13 of 13 (two cases added).

**Not verified:** no self-hosted binary has been built from the fixed source. rc.78 holds the old compiler. That build, with this spec and `persistent_sorted_map_spec.spl`, is what closes this record.

## Limits, each a clear compile error

- Two nested functions calling each other: `unresolved name` for the later one.
- A captured `f32`: `cannot compile nested function ...`.
- Captures together with an untyped parameter: `indirect callable lacks a proven function signature`.

## Related defect, fixed separately

A computed `f64` used in a later block lost its fraction on the LLVM backend, so a self-call such as
`f(n - 1, acc * 1.5)` beside a capture gave a wrong value. See
`selfhosted_llvm_float_truncated_across_blocks_2026-12-22`. The spec covers both together.
