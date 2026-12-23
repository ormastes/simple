# Rust seed: placeholder in a nested call inside an interpolation

- **Date:** 2026-12-23
- **Status:** CLOSED on 2026-12-24, checked with a seed built from 2d6841e1801 (evidence/rel100_c21f_seed6_rows_2026-12-24.md).
- **Severity:** P2
- **Component:** Rust seed, placeholder lambdas in interpolated text

A text with `_1` in it is a lambda when it is passed to `map`. That does not work
when `_1` is an argument of a call that is itself an argument:

    fn pad3(s: text, w: i64) -> text: "<" + s + ">"
    fn main():
        print [7].map("b:{pad3(str(_1), 5)}")

| form | seed, interpreter | seed, JIT | rc.78 |
|---|---|---|---|
| `"b:{pad3(str(_1), 5)}"` | error: semantic: expected lambda or function argument | `[]`, exit 0 | `[b:<7>]` |
| `"count:{format_zero_pad(str(_1), 5)}"` | the same error | `[]` | `[count:00007]` |
| `"a:{one(_1)}"` | `[a:<7>]` | `[a:<7>]` | `[a:<7>]` |
| `"b:{_1 + 1}"` | `[b:8]` | `[b:8]` | not run |
| `pad3(str(_1), 5)`, no text around it | `[<7>]` | `[<7>]` | `[<7>]` |

The JIT result is wrong without an error. The likely cause, not checked: the inner
call becomes the lambda, and the text around it stays a plain value.

Found because a test in `f64_contains_and_format_spec_spec.spl` had a placeholder
inside a format spec. That test was replaced. Its converted form is row 2 above, so
no test covers it now.

## Resolution (2026-12-23, source fix pending rebuilt seed deployment)

Root cause: when parsing an FString interpolation inside a higher-order call
such as `[7].map("b:{pad3(str(_1), 5)}")`, the outer parser sets
`self.ho_arg_depth = 1`, but `literals.rs` and `i18n.rs` created fresh
`Parser::new_expression(...)` sub-parsers with `ho_arg_depth = 0`, so
`postfix.rs` transformed the inner `str(_1)` into its own lambda instead of
leaving `_1` for the enclosing FString.

Fix: propagate `self.ho_arg_depth` into the FString sub-parsers in
`src/compiler_rust/parser/src/expressions/primary/literals.rs` and
`src/compiler_rust/parser/src/expressions/primary/i18n.rs`, with full-parser AST
tests in `src/compiler_rust/parser/src/expressions/placeholder.rs`. The
status was `open` until a seed with the repair was verified on the interpreter
and the JIT.
