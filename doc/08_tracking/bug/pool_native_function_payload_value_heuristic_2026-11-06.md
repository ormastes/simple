# Pool native function-value decode guesses pointer vs int-tag by value

Status: closed (P1, verified on linux_aarch64 at 8aa7e4e5a4292cb0ba1258b11ebd61709bdfd7ee)
Date: 2026-11-06
Found by: similar-pattern audit for
`isolated_thread_raw_worker_argument_heuristic_flake_2026-08-12` (P0).

## Defect

Two pool entry paths decode a native Simple function value with the same
value-based rule the isolated-thread spawn used before it moved to an
explicit worker-closure kind:

- `src/runtime/runtime_pool.c` `rt_pool_native_function_payload`
- `src/runtime/runtime_thread.c` `rt_native_closure_payload`, now used only by
  `rt_pool_v1_scalar_task_create`

Rule: a word above the user-VA ceiling is read as int-tagged (`>> 3`), a
TAG_HEAP word is stripped, and any other word is used as a machine address.
Below the ceiling, an 8-aligned word is ambiguous. It can be a record address
or the int-tagged `addr << 3` of one. On a Windows heap (~2^40), the tagged
form (~2^43) stays under the 2^47 ceiling, so it is used as an address. That
is the same wrong guess the P0 fixed for thread spawn.

## Required fix

Use the explicit-kind decode that thread spawn now uses (`RT_WORKER_CLOSURE_*`
in `runtime_thread.c` and `executor.rs`). The submitter states whether the
word is a machine address or a tagged Simple value. The pool then decodes it by
that kind and never by the word's value. Pool callers (the Simple pool facade
and the C/Rust pool tests) must pass the matching kind. Add a dual-decodable
fixture that maps records at A and A << 3 (see
`executor_tests.rs` `DualDecodeFixture`) as the regression.

## Not in scope of the P0

The pool is a separate API with its own callers and tests. It was left
unchanged so that the thread-spawn ABI change stays reviewable.

## Fix (2026-11-06, work/pool-explicit-kind)

- `rt_native_function_word_decode` in `src/runtime/runtime_value.h` is the one
  pure decoder (no shared state, no probe) for thread spawn and pool submit.
- `rt_pool_state_try_submit_i64_kind_v1(state, kind, fn, input)` in
  `runtime_pool.c` and `runtime_thread.c`; the legacy
  `rt_pool_state_try_submit_i64_v1` keeps its name and means kind VALUE.
- Unknown kinds and non-INT/HEAP value tags return -3.
- Regression: `executor_tests.rs` `test_pool_legacy_value_entry_stress_dual_decodable_word`
  (1024 tasks, failed before: wrong record ran, 1001 vs 2) and
  `test_pool_explicit_kind_stress_and_rejection`; C twin in
  `rt_thread_owner_contract_selfcheck.c` (2048 tasks).

## Verification Update (2026-12-17, Carbon Wave P1-A, Linux ARM64)

- Commit `8aa7e4e5a4292cb0ba1258b11ebd61709bdfd7ee`: extracted shared `src/runtime/rt_native_code_probe_private.h` (`rt_native_address_is_code` + `rt_pool_resolve_scalar_callable_v1`) so both `rt_pool_scalar_task_create` (`src/runtime/runtime_pool.c`) and `rt_pool_v1_scalar_task_create` (`src/runtime/runtime_thread.c`) accept `RT_WORKER_CLOSURE_VALUE` bare code pointers and closure payloads via explicit kind while still returning `-3` for unknown kinds. Added `t4`/`t5` bare C fn pointer checks to `src/runtime/test/rt_pool_characterization_selfcheck.c`.
- `sh scripts/check/check-rt-thread-owner-contract.shs`: **PASS** (44 core-C objects linked).
- `sh scripts/check/check-rt-pool-characterization.shs --sanitize none|asan|tsan`: **PASS** all 3 sanitizer lanes (Lane A `6270 checks, 0 failures`; Lane B `6261 checks, 0 failures`).
- `clang` `src/runtime/test/rt_pool_closure_retain_selfcheck.c`: **SELFCHECK PASSED** (`0 failures`, `retains=2 releases=2 live=0`, `RETAIN_RC=0`, sha256 `82e9b2910db1710eba8b53e519ba52ed7030b229a14acf3de65ef5a21281e30b`).
- Stage-2 native ARM64 (`stage2-admitted-9320c88e/simple native-build`): `test/03_system/feature/usage/pool_state_i64_native_spec.spl` **1/1 PASS** (`RUN_RC=0`, sha256 `a7d5e82cc51d0a16f59d0db7d904ff0f2d3d0b64b93d3001a70fa709ed0c09a3`).
- Seed interpreter (`bin/local/simple test --no-session-daemon`): `test/01_unit/lib/nogc_async_mut/thread_pool_state_contract_spec.spl` **3/3 PASS** (`22ms`).
- Closed on reviewed `common` `one_eligible` ARM64 lane (`allowed_common_global`). Rust `cargo test -p simple-runtime` was not run in P1-A (Cargo slot owned by sibling lane) and remains an independent gate.
