# An unsuffixed literal beside an f32 value: interpreter uses f32, compiled code uses f64
Status: open


Found 2026-12-22. P2, open. Needs a language decision.

With `val a: f32 = 0.1`:

| expression | interpreter | strict JIT, Cranelift native, LLVM native |
|---|---|---|
| `a + 0.1` | 0.2 | 0.20000000149011612 |
| `a * 3.0` | 0.3 | 0.30000000447034836 |
| `a == 0.1` | true | false |
| `a > 0.1` | false | true |
| `a == 0.1f32` | true | true |

Each side is deliberate, and each has tests:

- The interpreter gives an unsuffixed literal the width of its `f32` neighbour
  (`interpreter/expr/ops.rs`, "An untyped float literal beside an `f32` operand").
- HIR lowering types the literal `f64`, and `f32` with `f64` gives `f64`
  (`hir/lower/expr/operators.rs`). `test_lower_f32_plus_f64_literal_is_f64` and
  `test_lower_mixed_float_width_binop_result_types` require this.

Not fixed: it changes the static type of `h + 1.0`, and with it those two tests
and every lane. Recommendation: use the interpreter's rule. `a == 0.1` being
false right after `val a: f32 = 0.1` is the surprising result, and an explicit
`0.1f64` still gives the wide form.

The last reproducer in `llvm_f32_plus_f64_literal_in_f32_2026-12-10.md`
(`(-2000000000 as f32) + 1.0`) waits for the same decision.
