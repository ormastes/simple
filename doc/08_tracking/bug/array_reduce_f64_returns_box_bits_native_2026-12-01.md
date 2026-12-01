# `[f64].reduce` returns float-box bits instead of the folded value (native, seed)

Date: 2026-12-01. Lane: Rust seed JIT and `compile --native`.
Status: fixed on `work/fix-f64-reduce-20261201` (boxed arrays).
Found on `release/1.0.0` @ `8d4ca4bdfbf` with boxed arrays; unchanged by the
packed `[f64]` lane, which is how it was found (boxed-vs-packed differential,
`doc/03_plan/compiler/native_codegen/unboxed_f64_array_storage.md` § 10).

```simple
fn main():
    var e: [f64] = [0.0, 0.5, 11.0]
    val r: f64 = e.reduce(0.0, \acc, x: acc + x)
    print(r)                                       # 0.0 / a subnormal (expected 11.5)
    print(e.reduce(0.0, \acc, x: acc + x))         # <value:0x...> on native
```

The sibling defect found in the same differential, `[f64].contains(x)` always
false, was fixed by PR #13382.

## Root causes (two, independent)

### 1. `init` crossed to the runtime raw

`arr.reduce(init, f)` lowered to `MethodCallStatic("Array.reduce", [init, f])`
with a raw scalar `init`. The codegen arg table (`instr/closures_structs.rs`)
boxes no `rt_array_reduce` argument, and the runtime hands that word to the
closure as a tagged RuntimeValue:

| call | base JIT/native | expected |
|------|-----------------|----------|
| `reduce(5.0, \acc, x: acc)` | 577164439745200128 (5.0's bits >> 3) | 5.0 |
| `reduce(1.0, \acc, x: acc * (x + 1.0))` | 1.0366e19, or 0.0 | 18.0 |
| `[i64].fold(100, \acc, x: acc - x)` | `<value:0x64>` | 94 |

An init of `0.0` worked only by accident: its raw bits read as tagged int 0.
The result side was already correct: MIR types the call from the binding and
emits `UnboxFloat` (`SIMPLE_DUMP_MIR=1`).

### 2. A lambda's dropped locals shifted every local of the enclosing function

HIR lowers a lambda with its params added to the function's locals, then
truncates them (`hir/lower/expr/control.rs`, `lower_lambda_with_param_types`).
A later local reuses the index. If no later local reaches it, the lambda's
`LocalAddr` lies past the function's local table.

The backends infer "implicit param slots" as
`max(LocalAddr index) + 1 - (params + locals)`
(`codegen::shared::implicit_local_param_slots`). One stray index therefore
made the count 1 and moved every local onto its neighbour's Cranelift
variable:

- `val s: f64 = e.reduce(0.0, \acc, x: x)` stored into the `[f64]` local's
  i64 slot. `compile_store` has no I64<-F64 arm and zero-fills, so it read
  back 0.0.
- `var n: [i64] = [1, 2, 3]` after an `[f32]` reduce landed in the f32 slot.
  `print(n)` gave 0, and `n.reduce(10, ..)` returned its init.
- `e.map(\x: x + y)` with a captured `val y = 2.0` returned `e` unchanged.

Whether the bug fires depends only on whether a later local covers the
lambda's indices. That explains every "add one more statement and it works"
observation, and why an earlier Rust JIT test that compared results with
`if s == 11.5` passed.

## Fix

- `mir/lower/lowering_expr_method.rs`: for `reduce`/`fold` with 2 args on an
  array receiver, box `init` by its static type (`box_arg_for_any_param`:
  int, float, bool and u64 are boxed; text, array and `any` stay as they are).
- `mir/lower/lowering_expr_async.rs` (`lower_lambda_expr`): after lowering
  the body, declare every `LocalAddr` index the lambda's blocks use that lies
  past the function's table. Param indices get the param type; any other
  index gets `any`. The implicit-slot count stays exact.

Nothing changed in `rt_array_reduce` or in the packed `[f64]` paths.

## Evidence (seed `f43f68c218e` base vs lane build, same per-side runtime archive)

Probes: `test/01_unit/bugs/f64_reduce_probe.spl` (typed `[f64]` literals, packed lane of #13465: `rt_typed_f64_push`) and `test/01_unit/bugs/f64_reduce_boxed_probe.spl` (every `[f64]` from `.map`, boxed). Rebased on `release/1.0.0` @ `b046e01687a` (includes #13465); base and fixed seeds and runtime archives built from the same tree.
- Base: JIT and native disagree with the interpreter on sum, product, init,
  negzero, f32, int and fold.
- Fixed: every line identical across interpreter, JIT and native, for both the packed and the boxed probe.

JIT test: `src/compiler_rust/compiler/tests/array_reduce_init_result_jit.rs`.
- Red without the init fix: `f64_reduce_sum_product_and_init` and
  `i64_reduce_and_fold_from_nonzero_init`.
- Red without the lambda-local fix: `array_local_after_f32_reduce_lambda_keeps_its_slot`
  (10 != 16).
- All 8 tests green with both fixes.

## Second item: an `any`-held NaN equal to itself (JIT/native)

```simple
fn hold(v: any) -> any:
    v
val a = hold(0.0 / 0.0)
[a, 1.0].contains(a)   # base JIT/native: true; interpreter: false
a == a                 # base JIT/native: true; interpreter: false
```

The runtime identity fast path answered "equal" for identical words before
the float rule ran: `value_eq_inner` and `rt_native_eq` in Rust,
`rt_core_eq_leaf` in C. An identical word is now unequal only when it is a
heap-boxed NaN float. Non-heap words keep the identity answer, because raw
scalars reach `rt_native_eq` too: a raw `-6` decodes as an inline NaN.

After the fix, contains, index_of, `==` and `!=` agree on interpreter, JIT
and native. `in` over a collection does not compile to native
(`[CollectionOps]`); that limit predates this change.

## Recorded, not changed: `1.0 == 1`

Safe code reaches it with no type error. `print(1.0 == 1)` and
`val a = 1.0; val b = 1; a == b` give false in the interpreter and true on the
JIT. Through `any` (`hold(1.0) == hold(1)`) both engines give false. The
owner decision is that float<->int mixing is a type error, so the fix belongs
in the type checker. Equality semantics are untouched here.
