# Native SSpec capsule returns zero with failed examples

**Status:** CLOSED 2026-12-25 as a duplicate of `native_sspec_four_failures_exit_zero_2026-09-29`; the repair, its evidence and the missing proof are recorded there.

A native Phase2 capsule of `test/01_unit/compiler/mir/folded_global_scalar_helper_spec.spl` was constructed with stub fallback disabled. It compiled 406 modules with zero failures in 35 seconds. Executing it printed `3 examples, 2 failures`, while returning process exit zero. The ordinary immutable-read example passed; both address-storage examples failed. Exit zero therefore does not qualify this test execution.

Evidence: `build/native_probe/traceability-release-folded-spec-pass2/spec-run.log` and `spec-run-status.txt`. Fail closed on nonzero reported failure count; do not substitute process exit alone for SSpec outcomes. No test PASS or release admission is claimed. The third focused diagnostic attempt retains assertions and only adds diagnostic output, with a hard stop afterward.
