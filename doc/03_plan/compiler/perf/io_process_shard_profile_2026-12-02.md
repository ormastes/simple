# Rank 14 IO/process shard: attribution and bounded replay

Status: historical measured work unit, **not** a file-level measurement or an accepted optimization. Source inventory revision `d41f5a6e481f9a9f269593e9a466f2bd6fdeabc5`.

The historical Phase 2 report ranks this shared MIR-to-object group at 12.331 seconds. Its retained receipt directory `release100-ladder-46301005723-r2/cache/phase2/default/hir/mir-queue-8312-0` was absent at inspection. No per-member timing or object-byte measurements can be recovered from the inspected evidence. Current source blob sizes are hypotheses only:

| Source | Git blob bytes |
|---|---:|
| `src/lib/nogc_sync_mut/io/process_ops.spl` | 211,905 |
| `src/lib/nogc_sync_mut/io_runtime.spl` | 45,888 |
| `src/lib/nogc_sync_mut/io.spl` | 6,738 |
| `src/lib/nogc_sync_mut/sffi/cli_args.spl` | 3,185 |

The first file is the largest candidate, but retained owner paths cover substantially different operations: native process observations, result decoding, cancellation and reaping, process limits, Windows executable resolution, shell arguments, and pumping byte streams. The facade is primarily imports/re-exports. Neither source size nor shared group timing identifies the expensive operations.

## Bounded replay and decision

1. Use an admitted current compiler and the existing build worker/receipt owners (`SIMPLE_COMPILER_PHASE_PROFILE=1`, `SIMPLE_FILE_WORKER_BATCH=1`), a fresh isolated diagnostic source closure, and exactly one MIR ledger per report. Use `scripts/perf/rank_native_file_receipts.spl --queue=<mir-ledger>` with the admitted runtime; retain positive source path proof and terminal receipts. Record every source/compiler/cache/backend identity. Historical shared or missing stamps remain unknown. Keep primary batched end-to-end benchmarks distinct.
2. Compare actual frontend/HIR/MIR/object intervals, excluding incomplete or attributed-to-another-source rows. Profile an existing small compiler command that invokes the relevant IO/process API only when the relevant work is identified. Compare paired warm-runtime-cache cold project, exact warm hit and a one-file edit. Capture p50/p95 and peak memory on the same workload and check complete output/status. Do not force a full compiler rebuild for this replay.
3. If one owner is attributable, optimize the proven repeated allocation or traversal only after checking all callers and invariants. The Windows command resolution and shell argument transforms cannot be removed or combined based on static repetition alone; they enforce path ordering, quoting and fail-closed behavior. Observation and pump loops must preserve retained bytes/status, ownership, output completeness, backpressure, cancellation and timeout semantics. The existing private byte-append helper has no apparent local callers, but deleting one unused helper is not evidence of a meaningful compile improvement. No source change proposed in this audit.
4. Preserve recent startup argv work and FFI signatures; do not introduce another provider or process launch route, or weaken array bounds checks. Run focused semantic controls before merging any future patch.

## Existing acceptance owners and additional targeted cases

- `test/01_unit/compiler/hir/io_runtime_facade_materialization_spec.spl` and `test/02_integration/app/io_runtime_import_spec.spl`: real facade/import materialization without broadened or duplicate dependencies.
- `test/01_unit/lib/io/process_ops_windows_cmd_spec.spl`: Windows command resolution; explicit/bare paths, PATHEXT ordering, missing command, and quoting must remain unchanged. Native Windows outcome remains unqualified if the host is unavailable.
- `test/01_unit/lib/io/process_ops_session_spec.spl`, `test/02_integration/lib/io/process_piped_env_timeout_spec.spl`, and `test/01_unit/lib/nogc_sync_mut/io/process_piped_stderr_bytes_spec.spl`: exact stdout/stderr byte sequences including non-text data, exit/status, timeout and cancellation, independent streams and ownership. Preserve the process observation receipt invariants and actual child completion evidence, not an output-only assertion.
- `test/01_unit/lib/io_runtime/process_run_raw_no_reentry_spec.spl`, `test/01_unit/lib/io_runtime/process_run_result_spec.spl`, `test/01_unit/lib/io_runtime/shell_output_host_os_no_recursion_spec.spl`: stable dispatch and result behavior; no recursion introduced by import cleanup.
- `test/01_unit/compiler/driver/cli_args_mutability_spec.spl` and `test/02_integration/runtime/cli_args_facade_termination_spec.spl`: existing argv and exit semantics.

Candidate-specific SSpec should add known nonempty output and nonzero status, bounded timeout, duplicate/empty/Unicode argument cases, and a scale curve for the exact measured helper where relevant. Compare the same byte/argument corpus across actual supported runtime families; test doubles can isolate pure logic but do not qualify platform behavior. No new spec is claimed necessary without a concrete changed contract; no existing test was rerun and no speedup is claimed here.
