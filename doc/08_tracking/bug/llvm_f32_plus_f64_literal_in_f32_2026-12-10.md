# Native lanes disagree with the interpreter on f32 arithmetic precision

Found reviewing `work/llvm-pow-f32-20261209` (2026-12-10). Measured on that branch's seed. P3, open.

```simple
fn main():
    val e: i32 = -2000000000
    val g: f32 = 16777216.0
    val h = e as f32
    print "{(e as f32) + 1.0} {h + 1.0} {g + 1.0} {g + 1} {(g + 1.0) as f64} {g * 1.0000001}"
```

| lane | output |
|---|---|
| interpreter | `-1999999999.0 -1999999999.0 16777217.0 16777217.0 16777217.0 16777217.6777216` |
| JIT, Cranelift native | `-1999999999.0 -1999999999.0 16777217.0 16777216.0 16777217.0 16777217.6777216` |
| LLVM native | `-2000000000.0 -2000000000.0 16777216.0 16777216.0 16777216.0 16777218.0` |

LLVM computes f32 + f64-literal in f32; the interpreter and Cranelift promote
to f64. f32 + INT (`g + 1`) is f32 on every compiled lane but f64 in the
interpreter, and `g / n` (f32 / int) is `0.4166666567325592` on JIT,
Cranelift and LLVM vs `0.4166666666666667` in the interpreter. Needs one
rule for the result type of mixed f32 arithmetic, applied to all lanes. See
also `native_f32_interpolation_widened_digits_2026-12-09.md`.

## Implementation (2026-12-11) — f32 x f64 fixed pending LLVM verification; f32 x int needs no change

**Rule (documented).** f32 x f64 is f64 in either operand order ("Float64
wins"): `test/01_unit/compiler/interpreter/f32_matrix_precision_spec.spl`
(`[f64] @ [f32] -> Float64 (Float64 wins over Float32)`, "matching scalar Mul
behaviour"), and the seed interpreter's scalar ops
(`interpreter/expr/ops.rs`: `(Float32, Float) -> Float`). An unsuffixed
float literal (`1.0`) is f64. The same spec pins int x f32 -> f32
(`[i64] @ [f32] -> Float32`), matching the interpreter's
`(Int, Float32) -> Float32` arms.

**Root cause (Rust seed).** `hir/lower/expr/operators.rs` typed a binop as its
LEFT operand when both sides were floats, so `h + 1.0` (`h: f32`) was HIR
F32 although every backend computes it in f64 (Cranelift `fpromote`, LLVM
`fmix_ext_*`). The LLVM vreg type map (`codegen/llvm/functions.rs`
`binop_result_type`) repeated the same left-operand rule. Fixed both: an
f32/f64 pair now has type F64. The pure-Simple MIR lowering already follows
the rule (`src/compiler/50.mir/_MirLoweringExpr/expr_dispatch.spl`, the
`left_f32 and (right_f64 or result_f64)` widening cast).

**f32 + int / f32 / int.** No longer split. On the current seed the interpreter
gives `g2 + 1` = `16777216.0` and `g2 / 24` = `699050.6875` (both f32, the
same as the compiled lanes and the documented int x f32 -> f32 rule). The f64 interpreter values in the
table above are not reproducible at `origin/release/1.0.0` (2026-12-11, `bin/simple.exe run`).

**Specs.** Reproducing: `test_lower_f32_plus_f64_literal_is_f64`
(`compiler/src/hir/lower/tests/expression_tests.rs`). Generalization:
`test_lower_mixed_float_width_binop_result_types` (every arithmetic op, both
orders, f64 literal on the left, unchanged f32 x f32 / f32 x int, f32-slot
binding/compound-assign still lowers) and
`llvm_binop_result_type_mixed_float_width_is_f64`
(`compiler/src/codegen/llvm/functions.rs`, `llvm` feature).

**Not run.** The `llvm`-feature test was not executed: this Windows host has
no LLVM 23 import library (`aya-llvm-sys` build.rs: `missing LLVM 23 C API
import library: C:/llvm/install\lib\libLLVM-23.dll.a`). No end-to-end LLVM
native-build of the repro program was run either. Run it on Linux with
`cargo test -p simple-compiler --features llvm --lib -- llvm_binop_result_type_mixed_float_width_is_f64`.

## Decision 13 (2026-12-23): a plain literal beside an f32 is f32

This reverses, for a literal only, the rule of 2026-12-11 above. A plain literal has no type of its own beside a typed operand: `g + 1.0`, `1.0 + g`, `g == 0.1` and `g / 24` are f32 for an f32 `g`, for `+ - * / % **` and the six comparisons, with the literal negated or in parentheses. An expression of two literals, an untyped `val K = 1.0` and a suffixed literal are f64, and f32 beside f64 still widens to f64. An integer literal that f32 cannot hold exactly is a compile error (`E-HIR-F32-LITERAL`).

Self-hosted lanes (done, `rel100-value-gaps4-c21f`):

- HIR lowering (`20.hir/hir_lowering/statements.spl`, `f32_literal_operand_v1`, called from the binary arm of `expression_core.spl`) writes the literal as a cast to f32, so MIR and both backends read one type and the widening cast of `50.mir/_MirLoweringExpr/expr_dispatch.spl` has nothing to widen. Arithmetic of two f32 operands carries the f32 type, so a literal beside the result is f32 too.
- HIR interpreter: an f32 result is rounded to f32 (`interp_round_f32_result`); before, `16777216.0f32 + 1.0f32` was 16777217. Float `%` was missing there (`invalid operands for %`) and is added.

Spec `test/01_unit/compiler/mir/f32_literal_operand_type_spec.spl`, each program on the HIR interpreter and as LLVM IR built with clang, on the Rust seed (sha256 471f3e4839dc) running `src/compiler` as source: 3 of 10 before, 10 of 10 after. Before, both lanes gave the f64 answers (-1999999999, 16777217), also for `g + 1` and `g / 24` with `g` a call result.

Rust seed (source and tests written, **not built and not run**; the seed follows with its next redeploy): `hir/lower/expr/operators.rs` casts the literal in `lower_binary`, so `binop_result_type` and the Cranelift promote path see f32 beside f32 and need no change; `interpreter/expr/ops.rs` takes a left literal as f32 when the right side turns out f32. `test_lower_f32_plus_f64_literal_is_f64` is now `test_lower_f32_plus_f64_literal_is_f32`; `test_lower_mixed_float_width_binop_result_types` keeps f64 for typed operands and expects f32 for the literal.

The implicit f64 to f32 store (`val y: f32 = <f64 expression>`) is not decided. It is not refused, but it is no longer unchanged: the interpreter now rounds such a value at the store (`interp_narrow_to_slot`, parameter binding), as native code already did (review 82, R6).

Open until the twelve examples agree on LLVM and Cranelift native binaries of a self-hosted compiler and on the redeployed seed.

### The store rule for f32 slots (2026-12-23, review 45, rel100-f32-slots-c21f)

With the literal beside an f32 read as f32, a slot that kept the f64 bits of a literal no longer compared equal to it: `val x: f32 = 0.1; x == 0.1` was false on the HIR interpreter (true on the base), and on the native lane for a field, a field assignment, an array literal, an index store, a tuple part and an optional. Rule for every lane: **a value that enters an f32 slot is the f32 value**: declaration, assignment, parameter, return, field, array (literal, push, index store), dict (literal, `d[k] = v`), tuple, optional, and the result of a compound assignment.

- Native (`50.mir/mir_lowering_stmts.spl`): the store functions of the narrow-slots change cast it. `has_narrow_integer_elements` accepts an f32, `int_slot_value_v1` ends in `f32_slot_literal_v1`, and `int_assigned_value_v1` reads the declared type of a field. Only a **plain** literal is cast (also negated): a suffixed literal and a cast have their type already, and a second cast would hide `0u8` from the byte fill; an f64 **value** stored into an f32 slot is not decided and not touched.
- HIR interpreter (`70.backend/backend`): `Value.Float` holds an f64, so `interp_narrow_to_slot` rounds a float for an f32 slot, at the sites that wrap a narrow integer, and additionally for a parameter, an assignment whose target carries no type, a push onto a declared `[f32]`, a dict literal, an optional and a compound assignment.
- HIR (`20.hir/hir_lowering/statements.spl`): the literal rule did not see the type of a tuple part (`t.0`) or of `o ?? d`, so `t.0 == 0.1` stayed an f64 comparison on both lanes; `f32_operand_type_v1` types these two for this rule only.
- A dict of f64 is not touched and stays exact.

Measured (irprobe: HIR interpreter and LLVM IR linked with the C runtime, seed 471f3e4839dc), 29 answers over these slots: base without decision 13: interpreter all right, native right only for the array literal and index store; decision 13 without the store rule: interpreter wrong for 11, native for 6; with it: all right on both lanes.

### An explicit check refused every plain literal in an f32 slot (2026-12-23)

`simple check` gave `E1003 type mismatch: expected f32, found f64` for `val x: f32 = 0.1`, and the same for an assignment, an argument, a field, a return, an array, a tuple, an optional and a dict (11 forms measured, 11 refused; `xs.push(0.5)` alone passed). Check mode adopted an unsuffixed integer literal to the declared integer type and had no arm for a float literal. It now has one (`float_literal_takes_declared` in `30.types/type_infer/inference_expr.spl`): a plain float literal, also negated, where a float or an optional float is declared, is that float; the values of a dict literal and the value of `return` the same. `val x: i32 = 0.5` stays an error. A default build was not affected (its gate keeps named classes only).

`test/01_unit/compiler/mir/f32_literal_operand_type_spec.spl`: 16 of 18 without it, 18 of 18 with it. Still refused by an explicit check, not changed here: `fn c() -> [f32]: return [0.5, 1.5]` as `[W-TYPE-ARRAY-ELEM] (return)` (silent with the literal-return repair of the array rule, another branch), and an integer literal in a float array (`[-0.5, 1]`, "expected f64, found i64").

The slot cases of that spec run on both lanes for a declaration, an assignment, a parameter, a return and a compound assignment, and on the interpreter only for a field, an array, a dict, a tuple and an optional: the clang harness of the spec links no runtime. Their native results are from the irprobe programs above. 9 of 15 without the store rule, 15 of 15 with it.

**Seed: not done.** The Rust seed keeps the f64 in a dict value and a tuple part (`{text: f32}`, `d[k] = v`, `insert`, `(f32, i64)`); lane A reverted decision 13 on the seed branch until those are written. `chk_f32` in `test/01_unit/language/dict_f64_literal_value_exact_payload_spec.spl` pins the old f64 bits and changes with that work.

## Review 82 (2026-12-24)

- D1: the result of `t.0 + 1.0` (f32 tuple part) and `(o ?? 0.5) + 1.0` (`o: f32?`) was f32 natively and f64 on the interpreter (16777216 against 16777217). The result stamp asked `binding_source_type`, the literal cast `f32_operand_type_v1`; both ask `f32_operand_type_v1` now.
- D2: `val (u, w) = t; u == 0.1` for `t: (f32, i64) = (0.1, 1)` was false on both lanes, because the store rounds and the destructured part had no type. An f32 part of a destructured tuple keeps its type now.
- Left for decision 26: `idt(h) == 0.1` through a generic `fn idt<T>` and `(if c: h else: 2.0) == 0.1` are false on the interpreter now (true before; native false before and after).
- Rows filed from the review, all the same on the base: `native_f32_field_compound_assign_gives_zero_2026-12-24`, `native_f32_field_from_f64_expr_reads_garbage_2026-12-24`, `generic_f32_instance_keeps_f64_literal_bits_2026-12-24`, `interp_literal_through_fn_f32_value_not_rounded_2026-12-24`, `native_nested_optional_f32_e_mir_type_any_2026-12-24`, `dict_var_copy_interp_copies_native_aliases_2026-12-24`.

## Review 82 round 2 and review 90 (2026-12-24)

- N1: `(d.get("k") ?? g) * 1.0` on a `Dict<text, f64>` with an f32 `g` was stamped f32 from the fallback alone. A left side of unknown type decides nothing now.
- N2: a part of a destructured part (`val (a, b) = t; val (u, w) = a`) keeps its f32 type: a part that is a tuple with an f32 in it takes the declared type too. A nested pattern `val ((u, w), b) = t` is not accepted by the lowering ("tuple destructure arity mismatch"), on both lanes, before and after.
- M1: after the merge of release with #20148 the lookup of a tuple part finds `local_tuple_types`, which held the literal's f64 for `val t: (f32, i64) = (0.1, 1)`: `t.0 == 0.1` and `t.0 + 1.0` were f64 again. The declared tuple type is recorded there now (`try_register_local_tuple_type`).
- N3: `o: f32?` beside a typed f64 fallback: `(o ?? d) * 1.0` is f64 on both lanes (decision 26). The `??` value is stamped f64 in HIR lowering; before, the interpreter was right on the base and wrong after D1, and native code cut the fallback to f32. Beside an f32 fallback or a plain literal it stays f32.

Spec: 18 of 22 before these two repairs on the merged tip, 22 of 22 after; the fixture `test/fixtures/compiler/f32_literal/coalesce.spl` is compiled, linked and run (`coalesce 2 2 2`, `tuple 1` before; `coalesce 1 2 2`, `tuple 11` after).

Audit of one-sided guesses (probe, both lanes): an `if` or `match` value with an f32 arm and an f64 arm gives the f64 value on the interpreter and loses digits natively, on release before this branch too (decision 26: first-arm type for floats). A method result, an element of an untyped list, a generic result and a part of an untyped tuple stay exact on both lanes.

## Review 95: the table of sources against uses (2026-12-24)

`test/fixtures/compiler/f32_literal/source_by_use.spl` holds ten sources of an f32 value (a literal binding, `Some(0.1)`, an empty `f32?` with a literal, an f32 and an f64 fallback, a tuple part, a field, an element, a call result, an `if` with an f32 arm and a literal arm) against eight uses (bound first, `==`, `<`, `+`, `*`, argument, return, inside text). A cell is 1 when the value behaves as the f32 value of 0.1.

The first eight columns are relative: a cell compares with `val r: f32 = 0.1` made by the same lane, so a lane that computes everything in f64 passes them. The ninth column is absolute (review 101): the value widened to f64 differs from the f64 value of 0.1 (row nil_f64: equals it).

| lane | release, all 90 | after, all 90 | release, absolute column | after, absolute column |
|---|---|---|---|---|
| interpreter | 81 | 90 | 1 of 10 | 10 of 10 |
| native | 38 | 89 | 7 of 10 | 10 of 10 |

Before the last repair (eight relative columns only): interpreter 65 of 80, native 71 of 80.

Repaired where the value enters:
- the literal fallback of an `f32?` is rounded in the `??` expression, and the `??` value carries its type (f32, or f64 beside a typed f64 fallback), so a binding from it is typed;
- the payload of `Some(0.1)` into an `f32?` is rounded in the interpreter (native code did it already);
- a plain literal arm beside f32 arms of an `if` or `match` is an f32, and the `if` value is typed f32.

Open cell (wrong on release too, row `native_f32_with_f64_join_loses_digits_2026-12-24`): natively `fn r() -> f64: (o ?? g)` with `o: f32?` and an f64 `g` returns the f32 value.

