# Nine native specs skip when no self-hosted compiler is named

**Status:** FIXED (P3), closed 2026-12-31 (lane6-tooling-wave2, commit 699c2e6b6505). All nine specs now resolve SIMPLE_NATIVE_COMPILER -> SIMPLE_TEST_BINARY -> self_exe_path() and fail loudly with "no self-hosted compiler:" instead of silently skipping.

These specs build a native program and look at it. Without `SIMPLE_NATIVE_COMPILER` they skip, and the run is green although nothing was
built:

- `test/01_unit/compiler/50.mir/class_field_array_dict_index_read_native_spec.spl`
- `test/01_unit/runtime/native_heap_counters_growth_native_spec.spl`
- `test/01_unit/runtime/native_heap_counters_scale_native_spec.spl`
- `test/01_unit/runtime/oom_stop_native_program_prevention_spec.spl`
- `test/02_integration/compiler/backend/default_runtime_functions_native_spec.spl`
- `test/02_integration/compiler/backend/erased_byte_reader_native_spec.spl`
- `test/02_integration/compiler/backend/process_exists_native_spec.spl`
- `test/02_integration/compiler/backend/result_tuple_match_native_spec.spl`
- `test/02_integration/lib/spec_skip_after_failed_expect_spec.spl`

## Rule

A spec that cannot do its check is red and says what is missing. It takes the compiler from `SIMPLE_NATIVE_COMPILER`, then
`SIMPLE_TEST_BINARY`, then the running binary. If that is the bootstrap seed or does not start, the case fails with "no self-hosted
compiler: ... name one in SIMPLE_NATIVE_COMPILER".
