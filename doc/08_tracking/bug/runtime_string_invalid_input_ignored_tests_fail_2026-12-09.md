# Six ignored `test_string_*_invalid` runtime tests fail when run

- **Date:** 2026-12-09
- **Status:** open (P3). The expected behaviour needs an owner decision.
- **Crate:** `simple-runtime`, file `src/compiler_rust/runtime/src/value/collection_tests.rs`
- **Found by:** the #15379/#15387 review follow-up. It was split out of
  `runtime_value_collections_lib_tests_fail_in_parallel_2026-12-09.md`.

## Symptom

Six tests are `#[ignore] // FIXABLE: Invalid input nil-return not yet
implemented`, and all six fail when run:

- `value::collections::tests::test_string_join_invalid`
- `value::collections::tests::test_string_replace_invalid`
- `value::collections::tests::test_string_split_invalid`
- `value::collections::tests::test_string_to_lower_invalid`
- `value::collections::tests::test_string_to_upper_invalid`
- `value::collections::tests::test_string_trim_invalid`

Each one passes a non-string (`RuntimeValue::from_int(42)`) and asserts that
the result is nil. For example, at `collection_tests.rs:2051`:
`assertion failed: rt_string_trim(not_a_string).is_nil()`.

## Reproduction (from `src/compiler_rust`)

```bash
cargo test -p simple-runtime --lib value::collections -- --include-ignored                    # 334 passed, 6 failed
cargo test -p simple-runtime --lib value::collections -- --include-ignored --test-threads=1   # same 6
```

Measured at `06387d1a344` (release/1.0.0) on x86_64 Linux, capped with
`systemd-run --user --scope -p MemoryMax=12G`. The failure is deterministic:
the same six fail in parallel and serially. These tests are not the
parallel-only class.

## Open question (owner)

The tests expect a non-string argument to return nil. The project rules lean
the other way: "never widen nil" and "unbound extern = error, never nil". So
the fix may be to change the expectation (raise, or a typed error) rather than
to implement the nil return. Until that is decided the tests stay ignored, and
they gate nothing.
