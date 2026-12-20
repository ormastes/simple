# A02 matched array reduction acceptance

Executable: `test/05_perf/cross_language_suite/matched_array_u32_spec.spl`

Plan: `doc/03_plan/compiler/startup_performance/minimal_binaries_startup_runtime_performance_2026-12-01.md`, A02.

| Scenario | Step and actual assertion contract |
|---|---|
| Empty input | Generation returns a zero-length u32 array; sum, count below 2^31, and nonzero count are all zero. |
| Unsigned boundary | Array [0, 2147483647, 2147483648, 4294967295] yields sum 8589934590, count below 2^31 of 2, and nonzero count 3. |
| Deterministic prepared data | For seed 123456789, the first four elements are [920370032, 3761641487, 2252023330, 1475571481] in order. Four elements yield (8409606330, 2, 4), and 4096 elements yield (8722138007552, 2088, 4096). |

The executable calls `matched_array_u32_input` and
`matched_array_u32_reduce` directly from the benchmark kernel module.
The old RC73 diagnostic binary terminated during HIR lowering of the
standalone A02 control, before execution. Full SSpec, generated native
artifact, actual array layout and performance are deferred until an
admitted rebuilt release runner is available.
