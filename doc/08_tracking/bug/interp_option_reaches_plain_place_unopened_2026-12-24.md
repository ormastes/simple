# Interpreter: an option reaches a place declared with a plain type unopened

**Status:** OPEN (P1)
**Date:** 2026-12-24

`o: i64?` is `Some(5)`. Self-hosted `run`, also with rc.78:

- `val n: i64 = o`, then `n + 1`: "invalid operands for +". Native code opens it, and stops with "unwrap called on None" on none.
- `fn back(o: i64?) -> i64: return o` hands the option on, and the caller fails or compares wrongly. A tail `o`, i32, text and a class too.

Decision 34 makes such a program a compile error (E1003), after one Phase 3 build with a counted warning. Until then every lane opens with a
stop. The interpreter now does so for an annotated binding and for the result of a function: numbers, bool, char, text, containers, classes,
structs and enums. A declared `T?`, an alias, a type parameter, a trait and `any` keep the option. `return a.pop()` and a tail `a.last()`
stop with "last on empty array" (decision 21, `interp_array_accessor_binding_stays_option_2026-12-24`).

Still silent (2026-12-25, `run` of the Stage 2 of 434c1cd960e, which has both repairs): an empty `i64?` goes on without a stop into

- an argument and a field, from every source tried, `nil` and `None`;
- an assignment and an element, from `pop`, `last` and `get`;
- an annotated binding, for a stored `nil` read with `xs[0]` or `d[k]`.

Program: `test/fixtures/repro/vpclean_s2d_a/stored_none_plain_places.spl`. The spec below checks fields and elements only with a present value.
The compile-time refusal is not part of this row.

Reproducer: `test/01_unit/compiler/backend/interpreter_accessor_place_spec.spl`, group "an option at a place declared with a plain type".
