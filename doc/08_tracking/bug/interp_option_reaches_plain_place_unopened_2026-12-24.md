# Interpreter: an option reaches a place declared with a plain type unopened

**Status:** VERIFICATION PENDING (P1)
**Date:** 2026-12-24

`o: i64?` is `Some(5)`. Self-hosted `run`, also with rc.78:

- `val n: i64 = o`, then `n + 1`: "invalid operands for +". Native code opens it, and stops with "unwrap called on None" on none.
- `fn back(o: i64?) -> i64: return o` hands the option on, and the caller fails or compares wrongly. A tail `o`, i32, text and a class too.

Decision 34 makes such a program a compile error (E1003), after one Phase 3 build with a counted warning. Until then every lane opens with a
stop. The interpreter now does so for an annotated binding and for the result of a function: numbers, bool, char, text, containers, classes,
structs and enums. A declared `T?`, an alias, a type parameter, a trait and `any` keep the option. `return a.pop()` and a tail `a.last()`
stop with "last on empty array" (decision 21, `interp_array_accessor_binding_stays_option_2026-12-24`).

Not part of this: arguments, fields and elements, and the compile-time refusal.

Reproducer: `test/01_unit/compiler/backend/interpreter_accessor_place_spec.spl`, group "an option at a place declared with a plain type".
