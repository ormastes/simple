# A01 matched fixed-width recurrence acceptance

Executable: `test/05_perf/cross_language_suite/matched_lcg_u32_spec.spl`

Plan: `doc/03_plan/compiler/startup_performance/minimal_binaries_startup_runtime_performance_2026-12-01.md`, A01.

| Scenario | Step and actual assertion contract |
|---|---|
| Seed preservation | Zero iterations return 0 and 4294967295 for those seeds. |
| Wrapping boundary | Maximum u32 seed gives 1012239698 after one step and 579071060 after three; seed 1 gives 2745540835 after ten. |
| Benchmark oracle | Seed 123456789 after 10000 transitions yields 730532261. |

The executable calls `matched_lcg_u32` from the same module used by the
benchmark fixture. Correct kernel output is not a performance receipt.
The standalone RC73 interpreter control covered seed preservation at
the upper boundary, the unrelated ten-step high-bit result and the
10000-step oracle. Full SSpec execution with the rebuilt release
runner is deferred.
