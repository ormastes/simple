# Seed: a lambda with a declared result refuses a value that needs a conversion

**Status:** open
**Severity:** P1
**Found:** 2026-12-31, review of PR #22711 after its merge

`fn(x: i64) -> T: value` is refused with E1003 when the type of the value is not exactly `T`, although a named function
with that result takes it. The default JIT does not fall back to the interpreter at E1003, so the program stops.

| Lambda | Before #22711 | Since #22711 |
|---|---|---|
| `fn(x: i64) -> u8: 7`, also `i32`, `u64` | ran | E1003 |
| `fn(x: i64) -> f64: x` | ran | E1003 |
| `fn(x: i64) -> i64?: x`, `-> P?: P(x: x)` | ran | E1003 |
| `fn(x: i64) -> i64: panic("no")`, also `return 3` and then `panic(..)` | ran | E1003 |
| `return 9` in the body of `fn(x: i64) -> u8:` | ran | E1003 |

The seed ignored the declared result before #22711. That change compares it with the type of the value, but does not convert.

## Repair

`lambda_result_value` (`hir/lower/expr/control.rs`) brings the last value and every `return` value of a lambda to the
declared result: a cast for a number, then the lowering that a named function's last value has (optional, enum, struct).
A type that a named function does not take is still refused, and so are `nil`, a number for `bool` and a wrong payload
of an optional. A lambda whose end is never reached (`panic(..)`, `exit(..)`) keeps its declared result.

Not changed here:

- A result of `u8`, `i32` or `f32`: the JIT calls no such closure (`jit_closure_abi_supports`), so the default mode uses
  the interpreter and the strict JIT refuses.
- The interpreter keeps the value as it is: `seed_interpreter_lambda_result_not_converted_2026-12-31`.
- Named functions: `seed_named_function_result_not_converted_or_refused_2026-12-31`.
- A nested function (`fn h(x: i64) -> i64?: x` inside a function) is lowered as a lambda without a declared result
  (`Node::Function` in `stmt_lowering.rs`), so the JIT still refuses it with E1003. The same was measured on the release
  with #22711; the state before it was not measured.
- A lambda without a declared result is still judged by the type of its value: `call(\x: panic("no"))` is refused.
