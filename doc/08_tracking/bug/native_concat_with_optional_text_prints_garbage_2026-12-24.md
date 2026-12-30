# Native: a declared text? as an operand of + gives "(false, )" or a crash instead of an error

**Status:** FIXED (P1)

```simple
fn opt(b: bool) -> text?:
    if b: return "q"
    None
fn main():
    val w = opt(true)
    print w + "!"
```

| program, `val w = opt(true)` | interpreter | native, both trees |
|---|---|---|
| `w + "!"`, `opt(true) + "!"` | error: invalid operands for + | `(false, )!` |
| `"s" + w` | the same error | `s(false, )` |
| `w + w`; `w + "!"` with an absent `w` | the same error | crash |
| `var w`, `w += "!"` | the same error | `(false, )!` |
| `if w.is_some(): return w + "!"`, also after `w.?` and an `is_none` return | the same error | `(false, )!` |
| `var n = <i64?>`, `n += 1` | the same error | `(false, 0)` |
| `n + 1` on an `i64?` | the same error | the sum; an absent `n` stops on ef8753b3616 and counts as 0 on 0fc016da2a0 |
| `val w = d.get("k")` of a `Dict<text, text>`, then `w + "!"` | the same error | `v!`; with an absent key `!` |
| `val w = xs.last()`, `val z = w + "!"`, then a test of `w` | the same error | an address |

The exit code is 0 except for the crash.

Wanted (decision 34): the unguarded operand becomes a compile error after a count; until then both lanes open the value and stop when it is absent. The guarded operand is opened. `d.get(k)` is always a `T?` (decision 21, addition 2). The last line is decision 21 rule 3: a checked conversion at that use.

**Not this row:** `val w = xs.last()`, never tested, then `w + "!"`. That `w` is a plain text by decision 21 rule 3, and `q!` is right. Native printed an address on 0fc016da2a0 and is right on ef8753b3616.

Also open: `val w = xs.get(1)`, never tested, then `w + "!"`: native is right (`q!`), the interpreter refuses it.

## What was run

Two trees, the pure-Simple compiler run from source, its interpreter and native LLVM on linux aarch64: 0fc016da2a0 (release/1.0.0 with the join check) and ef8753b3616 (with the native half of decision 21, PR #20467).

## 2026-12-26 resolution (Lane C41, `76a52bc983`)

Resolved under Decision 34 (`a6c4eb9b26` + Lane C41 end-to-end verification and regression coverage):
- `open_operand_v1`, `open_decoded_text_v1`, and `lower_optional_compound_v1` (`src/compiler/50.mir/_MirLoweringExpr/array_accessor_plain_v1.spl`), `interp_open_operand` (`src/compiler/70.backend/backend/interpreter_optional.spl` + `interpreter_expr.spl`), and `[W-OPTION-OPERAND]` (`src/compiler/30.types/type_infer/inference_expr.spl`) open present `text?` / `i64?` / `d.get(k)` / `xs.last()` / `xs.get(1)` operands of `+` and `+=` and trap with `called on None` when absent on both native LLVM and the HIR interpreter.
- Verified every row in the table above (including `w + "!"`, `"s" + w`, `w + w`, `w += "!"`, guarded `is_some()` / `.?` / `is_none()`, `i64?` `+` / `+=`, `d.get(k)` present/conditional/absent, tested `xs.last()`, untested `xs.get(1)`, and `[W-OPTION-OPERAND]` warning emission).

Evidence:
- Reproducer: `test/01_unit/compiler/50.mir/concat_optional_text_repro_spec.spl` (2/2 PASS: HIR interpreter + native LLVM)
- Prevention: `test/01_unit/compiler/50.mir/concat_optional_text_prevention_spec.spl` (3/3 PASS: `[W-OPTION-OPERAND]` + HIR interpreter + native LLVM)
