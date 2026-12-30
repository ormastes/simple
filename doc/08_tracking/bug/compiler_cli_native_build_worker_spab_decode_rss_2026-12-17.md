# Compiler-CLI native-build worker reaches 5.5 GiB: `.spab` round-trip decode retains GBs per module

- **Date:** 2026-12-17
- **Status:** fix-implemented-verification-pending (source fix on
  `work/compiler-cli-worker-rss-20261217`; needs a Stage 2 rebuild to measure
  the real worker)
- **Severity:** P1 (Stage 2 native-build of the compiler CLI is OOM-killed at
  the 6 GiB tree budget; owner rule: a whole build fits 6 GB)
- **Lane:** pure-Simple Stage 2 `native-build src/app/cli/main.spl
  --entry-closure --source src --profile=dev`, aarch64 Linux
- **Binary:** `boot-s6/stage2/aarch64-unknown-linux-gnu/simple`
  (sha256 `d562b7826cb3...`, carries #17975)

## Symptom

Under `systemd-run -p MemoryMax=8G -p MemorySwapMax=0`, sampled every second:

| worker (one 64-module unit each, serial) | peak RSS |
|---|---|
| 1 | 2.69 GB |
| 2 | 3.18 GB |
| 3 | 3.85 GB (same value in two runs: deterministic) |
| 4 | 5665 MiB (5.53 GiB) |

Worker baseline is ~2.0-2.5 GB. The peaks are short spikes: worker 3 goes
1.47 -> 3.85 -> 1.54 GB within 4 s. Coordinator 0.9-1.7 GB. The tree sum
peaked at 7.6 GB in run 1 (clean), so the **tree** crosses the 6 GiB budget.
The largest single worker, 5.53 GiB, stays under 6 GiB by itself. Run 2 was
OOM-killed at 8 GB, but gdb was attached to its worker, so treat that run as
instrumented, not as a clean measurement.

The worker is **native** code (`stage2 run src/app/cli/native_build_worker.spl`
dispatches into compiled-in symbols). It is not the HIR interpreter, so
`stage2_hir_interp_retains_heap_per_expression_2026-12-16` does not apply here.

## Attribution

The method: gdb-python attached to the worker (LD_PRELOAD PR_SET_PTRACER shim),
with entry/finish breakpoints on the per-module functions. Each entry resets
`VmHWM` through `/proc/<pid>/clear_refs`, so every call reports its own peak.

Worker 4, HIR phase (`lower_streaming_hir_shard_receipt_transaction_v1`), top
calls by peak minus entry RSS:

```
flat_packed_decode_lines_v1     entry=2997 exit=5257 peak=5257 MB  (+2260 MB in 1.10 s)
flat_packed_encode_refs_v1      entry=2966 exit=5257 peak=5257 MB
frontend_spab_store_v1          entry=2966 exit=5269 peak=5269 MB
parse_full_frontend_...         entry=2931 exit=5269 peak=5269 MB
```

Across 35 decodes, growth was median 489 MB and max 2260 MB. The memory is not
freed when the call returns. It stays until the transient parse scope ends
(`driver_end_transient_parse_scope`). The call chain:

`frontend_parse_or_restore` -> `frontend_spab_store_v1` (every cache miss) ->
`flat_packed_encode_refs_v1` -> `flat_packed_decode_lines_v1` (the round-trip
check `decode(out) != lines_blob`) -> `_Render.pool`.

The blobs are 1.2-1.5 MB with 225 sections.

Three costs, each measured on the lane that built this Stage 2 (seed
`SIMPLE_BOOTSTRAP=1 SIMPLE_NATIVE_BUILD_RUST=1 native-build --backend llvm`):

1. **`val b = self.view.src` in `_Render.pool` / `_Tokens.pool`.** This
   deep-copies `SpabSourceV1.bytes` (`rt_array_copy`, seen in the Stage 2
   disassembly) once per pool section, and the copy is never freed in the
   scope. A 1 MiB array copied 200 times retained 200 MiB.
2. **`_slice` push-per-byte.** It runs once per decoded string, through
   `_txt`. It retained about 1114 B per 9-byte string; `bytes[a:b]` retains
   about 106 B.
3. **`SpabViewV1.section()`** returns a fresh struct per call. Each one
   retained about 245 B. It was called twice per string (`string_at`) and once
   per child list.

The pure-Simple native-build lane (Stage 2 building a probe) shows none of the
three: the same decode retains about 21 MB. So the defect is in seed-built
code only. A Stage 3 built by Stage 2 would not carry it.

## Fix (pure Simple, `src/compiler/10.frontend/core/flat_pool_packed_v1.spl`)

- Read `self.view.src` / `view.src` at each call; do not bind a local copy.
- `_slice` returns `bytes[at:at + len]`.
- `_Render` / `_Tokens` resolve the string and child sections once.
  `_string_in` is shared with `SpabViewV1.string_at`.

## Evidence

Probe `test/01_unit/compiler/frontend/packed_ast/spab_decode_retention_probe.spl`. It encodes N pool
sections, then runs `flat_packed_decode_lines_v1` inside
`transient_scope_begin/end` and reads `VmHWM`. It was built with the
Stage 2 seed lane above.

| input (sections, ints, strs per section) | blob | before | after |
|---|---|---|---|
| 100, 1000, 500 | 1.0 MB | 349 MB | 32 MB |
| 100, 3000, 1500 | 3.0 MB | 988 MB | 72 MB |
| 100, 1, 3000 (string-heavy) | 1.2 MB | 953 MB | 74 MB |

On the 3.0 MB input, the whole probe (encode, which includes a decode, plus a
second decode) took wall 3.7 s -> 1.25 s and max RSS 2.07 GB -> 0.25 GB.
`rt_array_copy` calls during decode fell from 211 to 10.

The pure-Simple lane (Stage 2 `stage2-s6` native-building the same probe) has
no regression. Before and after the fix, it round-trips. The 1.0 MB blob
holds 21.4 MB in both cases, with wall 1.50 s -> 1.27 s. The string-heavy
blob holds 102 MB in both cases, with wall 4.18 s -> 3.42 s.

Specs (seed runner, `SIMPLE_LIB=src`) all pass after the fix:
flat_pool_packed_v1 10/10, spab_hit_path 4/4, spab_custom_primitive_restore
4/4, spab_pack_slab_v1 4/4, parse_session_spab 2/2, frontend_cache_hit_path
4/4. spab_xref_set_once is 2/4 both with and without the fix (the same two
failures on unmodified `origin/release/1.0.0`), so the fix does not cause them.

## What remains (not fixed here)

- **MIR spike:** `lower_module_transient_scoped` of
  `lib.nogc_sync_mut.io.process_ops` took 8.8 s and added 1.2 GB.
  `rt_transient_raw_register_state` grew its table to a 256 MB calloc under
  `hir_children_of_expr` <- `rsf_has_transient_scope_control_v1` <-
  `compute_struct_return_releases_v1`. The walk runs up to 7 times per
  function (`returned_struct_free_v1.spl`: 1759, 2508, 4882, 4887, 5510,
  5530, 6612). Every child array it builds stays live until the module scope
  ends.
- **The general lane bug:** seed-built code retains every regrown array, every
  struct return and every struct-field-to-local copy born in a transient scope
  until the scope ends. This fix removes three hot sites. The emitter is
  unchanged (family: `seed_param_struct_escape_shares_array_buffer`,
  `native_array_copy_leaks_2026-10-20`).
- Each worker re-runs parse and HIR for all 1955 modules to compile 64. That is
  about 30 serial workers, each parsing 80-100 cache-missed files.
- The same files are stored again by successive workers. The cache-missed
  file sets of workers 1/2 and 2/3 overlap by 29 and 35 files, and
  `process_ops.spl` is parsed and stored in every worker. This is unexplained.
- A Stage-2-built reader rejected all 11 real cached blobs tried with
  `section 0 checksum mismatch`. Freshly encoded blobs round-trip, so the
  mismatch is in the reader or a writer/reader hash difference. This is
  unexplained.
- `spab_xref_set_once_spec` fails 2/4 on unmodified `origin/release/1.0.0`;
  this change does not cause it.
- **This fix is necessary, not shown sufficient.** After it, a worker can
  still reach roughly 2.5 GB baseline + 1.2 GB MIR spike, beside a 0.9-1.7 GB
  coordinator, which is near 6 GB. Verifying needs a Stage 2 rebuilt from this
  source, then the repro above.
- The tracked probe is
  `test/01_unit/compiler/frontend/packed_ast/spab_decode_retention_probe.spl`.

## boot-s6 campaign: `compiler_cli_build` TIMEOUT was throughput, not a hang (2026-12-17)

The run is `boot-s6/stage2-compiler-tests` with the same Stage 2 binary
(`d562b7826cb3`), `build_threads=2`, and campaign override
`SIMPLE_HIR_SHARD_WORKER_KB=13107200`. The row exited 124 at 14401 s, with the
coordinator at 1.47 GB. The coordinator's last line was
`mir_setup:enum_inventory` at 187 s. That line comes from the coordinator's own
setup. The unit workers kept going after it:

- **Progress:** 31 units picked and 29 sealed (`[mir-shard] done ... passed=64`
  each, `sealed_failed=0`). That is about 1,860 of 4,462 modules, or 42%. No
  unit failed and none was stuck.
- **Unit wall time grew steadily over the run.** Worker elapsed per unit went
  from about 470 s (closure 70 modules) to about 2,000 s (closure 481). The
  closure sizes in order were 70, 108, 87, 235, ..., 462, 481, 477. At that rate
  the remaining about 41 units need over 9 h. So `native_internal_timeout=7200`
  and `row=14400` cannot pass on this shape.
- **Where the time goes.** In one late unit, worker startup (load sources,
  parse) took about 240 s. HIR took about 1,050 s, ending at `done=546`, with
  `hir-cache hits=1876 misses=47` and `decoded_bodies_dropped=27007`. MIR plus
  native took the rest.
- **Re-parsing per unit.** `[frontend-cache] ... parses=` per unit rose from 354
  to 1,845, while `hits+misses` stayed at about 100-500. Most of those parses are
  the `[tldr-fallback] ... reason=no-summary-surface source-load=1` path: 5,634
  events over 486 distinct modules. Each unit re-parses closure modules that
  have no TLDR summary surface, and every miss pays the `.spab` round-trip
  decode described above.
- **Memory.** Workers ran at 14-18 GB each. The admission estimate
  `13107200 kB` is the campaign override, not a measurement.

What #17977 should change in boot-s7: it removes the per-section copy and the
per-string retention from that round-trip decode. Per-unit parse time and
worker RSS should both drop. It does not remove the re-parse itself.

**boot-s7 pass criterion.** Worker RSS stays at or below 6 GiB. Unit wall time
stays roughly flat as the closure grows. With 2 workers the 70 units are 35 per
worker, so the 14,400 s row timeout needs about 400 s or less per unit, and the
7,200 s native-internal timeout needs about 200 s. boot-s6 averaged about
930 s. If unit wall still tracks
`parses=`, the next fix is giving `no-summary-surface` modules a cached summary
or parse, so a unit does not re-parse its closure.

Follow-up (2026-12-17): part of the per-unit growth (225-313 s per late unit) is
the HIR typecheck tail, where every receipt re-registered the whole loaded
project. The larger part is interface HIR loads (about 520 s per worker). See
`compiler_cli_native_build_unit_reparse_2026-12-17.md`.

## 2026-12-29 Re-Verification Attempt (`MemoryMax=8G` OOM Reproduced)

- Ran the exact `blk_vpl4_spab_worker_rss` command on `linux_aarch64` (`spark-f0ce`) with Stage-2 LLVM `78be8750d44b917635d9920ec934350bc67959b6a22c00011dc2bdc6e2a508ee` at source SHA `6308d4dd1fce0e5eaeae3f575f70250297cb4635`.
- Result: **cgroup `oom-kill`** after `54m18s` (`BUILD_EXIT=-15`, `SAMPLES=3202`, `PEAK_TREE_RSS_KIB=7400100` / `7.06 GiB`, `PEAK_PROC_RSS_KIB=6519376` / `6.22 GiB`, exceeding the `5767168 KiB` single-worker cap) at `aot:lower_to_mir:module:start idx=1592 compiler.frontend._FlatAstBridge.convert_nodes`.
- Disposition: kept **`verification_pending`** with no `pass` receipt; `blk_vpl4_spab_worker_rss` remains open.
- Evidence: `doc/08_tracking/evidence/rel100_spab_8g_oom_telemetry_2026-12-29.md`.


## 2026-12-30 Lane A2 Telemetry (`spark-f0ce`, `linux_aarch64`, Stage-2 `6092edd06d1c`)

- 2026-12-30 vp-a2 (linux_aarch64 spark-f0ce, Stage-2 source_sha=6092edd06d1c694e8d178b9288e4bdf03f578e97 sha256=d431057fd662765258af06769c15ea9d96dfc078616d4f344b93b167669d4d81): HELD verification_pending. Note: rsf_body_flags_cache landed after 6092edd06d1c694e8d178b9288e4bdf03f578e97 (present at f192200e23c1). On main_and_help.spl --mode dynload --low-memory (MemoryMax=63500M, 1 active worker), single worker exceeded 5767168 KiB cap already at phase2:surface:registry:done (5861028 KiB / 5.59 GiB), hit 11469888 KiB (10.94 GiB) at pool_prefetch, 18109832 KiB (17.27 GiB) in ast_semantic_value MIR lowering, and peaked 42639388 KiB (40.66 GiB) in LLVM IR translation (stopped cleanly at 3946s). Blocker blk_vpl4_spab_worker_rss retained. Evidence: doc/08_tracking/bug/evidence/rel100_vp_a2_stage2_cli_rss_2026-12-30.md
