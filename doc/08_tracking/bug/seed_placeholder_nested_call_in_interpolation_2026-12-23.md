# Rust seed: placeholder in a nested call inside an interpolation

- **Date:** 2026-12-23
- **Status:** OPEN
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
