# Native-build unit worker: fixed cost per batch is I/O wait plus a growing MIR prescan (2026-12-23)

Bug id: `native_build_unit_worker_fixed_cost_2026-12-23`
Status: OPEN — measured and attributed; no code fix landed (see "Why no code fix landed").
Related: `mir_setup_inventory_scope_quadratic_2026-11-05.md`,
`mir_lowering_transient_scope_16m_objects_2026-11-22.md`,
`native_build_shared_hir_cache_provider_entry_vanishes_2026-12-23.md`.

Compiler `f5572d77d16b…`, source `efde393263a`, 64-unit batches, three release
tool builds running at once on one host (63 GiB RAM, one SATA SSD, ext4
`relatime`). All numbers below were read from the live workers with passive
`/proc` sampling (1 s) and from the build logs; nothing was attached or
signalled.

## 1. The "load_sources 65-150 s" bucket is the parse phase, and it is mostly waiting

`[build] ... current=X dt_ms=N` prints when X starts. `load_sources` itself is
5 s in the baseline log (`elapsed_ms=4897..5336 current=complete`); the
93-146 s is `phase=parse`, i.e. `parse_all_streaming_surfaces_in_place_impl`
(`src/compiler/80.driver/driver_source_parse_streaming.spl:157`).

One worker, timed by log-line arrival against its CPU ticks
(`/proc/PID/stat` utime+stime):

| stage | wall | CPU |
|---|---|---|
| `load_sources` (1840 files) | 25.8 s | 15.0 s |
| pre-pick (fresh flags, admitted graph, resume, pick) | 7.1 s | 0.3 s |
| TLDR plan loop (`_unit_tldr_plan_core_v1`, 465 modules) | 255 s | 41 s |

A second worker had used 22 s of CPU 155 s after start and 82 s after 511 s.
Sampled at 10-20 Hz it was off-CPU in 84-88 % of samples, in
`jbd2_log_wait_commit`, `__jbd2_log_wait_for_space`, `folio_wait_bit_common`,
`do_get_write_access`, `wait_transaction_locked` and `__wait_on_buffer`, with a
`.hirkey`, `.tldr`, `.tldrs`, `.spab.seal` or staging file open. Host I/O
pressure (`/proc/pressure/io`) was `full avg300=50`, with 4 GiB dirty and swap
exhausted. The same worker reads 20 k times and writes fewer than 300 times in
its first 155 s, so the waits are per small-file operation (ext4 journal), not
per byte.

So the wall time of this bucket is set by the number of small cache-file
operations each worker performs while three builds share one journal; the
compute part is about 40-55 s.

## 2. The frontend cache is used; the misses are first-time parses

`[frontend-cache] hits=32 misses=56 parses=247` covers the 88 files the worker
really parses: its 64 picked units (nobody parsed those before: every other
unit sees them through a TLDR summary) plus fallback imports. Over the nine
baseline workers 807 files were parsed for 576 picked units; the other 231
(29 %) are `[tldr-fallback]` imports. Of 698 fallback rows the largest groups are:
320 `class/decl-without-interface-hir` (provider `.hirkey` not published yet),
92 `summary-rejected:untyped-fn`, 59 `summary-fallback-rows`, 88 conditional
`@when/@else/@end`, 11 `init-module`, 10 `unsupported:internal_export`,
9 `stub-parse-error`. `parses` is the count of `flat_parse_module_body` calls
(`10.frontend/_FlatAstBridge/module_assembly.spl:1982`); the 159 calls beyond
the 88 files were not attributed (stub parses of summary surfaces and HIR
skeleton parses both go through it, but 457 summaries do not give 159).

Re-hashing is not the cost: the plan loop hashes each import source again
(`tldr_summary_ensure_v1`, and `unit_tldr_lookup_in_packs_v1` before it) although
`ctx.source_identities_owner` already holds that sha256
(`driver_source_pipeline_loading.spl:1594`), but a native probe measured
`sha256_text` at 25 MB/s (11.3 MB in 456 ms), so the two extra passes over
about 16 MB cost roughly 1.3 s per worker. The load-time pass itself hashes
the whole inventory in every worker (1666-1840 files, about 55-60 MB by the
32 KB mean of the probe's sample): about 2.3 s per worker at that rate.

## 3. `mir_setup:struct_prescan` grows with the build

Timed on four workers, all of the 31-50 s falls before the
`[mir-setup] surface-call-origins` line, i.e. inside the module loop,
`prescan_literal_lend_closure_v1` and the scope ends
(`driver_pipeline_lowering.spl:1772-1790`); surface rows and the FPT2 prescan
together take 0.13 s. It is CPU-bound (100 % of one core). In the two windows
sampled at 1 s, RSS rose by 1.5-1.8 GiB and fell back twice: after 18 s and
36 s for 716 modules, after 19 s and 32 s for 583 modules. That is one drop
fewer than the three scope ends a 256-module cut gives for those counts, and
the drops do not sit at 256/N of the window, so how the time divides between
the per-module work and the scope-end promotion is NOT known.

The loop visits every module in `ctx.hir_modules`
(`log_build_progress(... self.ctx.hir_modules.len() ...)`, line 1026), which
grows as the build publishes units (baseline log, one row per worker, in
build order):

| hir_modules | prescan | ms/module | HIR cache hits / misses |
|---|---|---|---|
| 176 | 4.8 s | 27 | 70 / 73 |
| 263 | 7.0 s | 26 | 130 / 61 |
| 378 | 9.0 s | 23 | 192 / 64 |
| 494 | 13.6 s | 27 | 259 / 64 |
| 437 | 19.2 s | 43 | 180 / 96 |
| 503 | 18.4 s | 36 | 287 / 32 |
| 580 | 31.4 s | 54 | 281 / 124 |
| 598 | 25.3 s | 42 | 403 / 16 |
| 716 | 36.8 s | 51 | 446 / 64 |
| 769 | 44.8 s | 58 | 476 / 54 |

The time rises from 4.8 s to 44.8 s over the build (210 s summed over these
ten workers) and is more than proportional to the module count overall, but
the module count alone does not order the rows (437 modules cost more than
494, 580 more than 598), and neither do hits or misses. The driver of the
per-module cost is unknown.

## Why no code fix landed

- Workers run as compiled code inside the compiler, no compiler rebuild was
  available, and attaching a profiler is blocked on this host. The cost in
  section 3 could not be narrowed to a statement by reading alone, and
  the candidates that could be measured with a native probe (sha256) turned
  out to be 1-2 s.
- Restricting the prescan to the modules a unit can reference would change
  which module wins a bare-name collision in the name-keyed layout maps
  (first module wins), so it is not a no-behaviour-change edit.
- The largest term, section 1, is the durability policy of the shared
  `file_atomic_write` (stage, fsync, rename) applied to rebuildable cache
  files and per-build queue files. Dropping the fsync for those is a
  crash-safety decision for the owner, not a mechanical change.

## Next steps

1. Decide whether rebuildable cache artifacts and per-build queue sidecars
   (`.hirkey`, `.tldr`, `.tldrs`, frontend `.spab.seal`) need fsync. Every
   reader already verifies a digest or a format; what a host crash may leave
   behind, and what cross-job resume then reads, is the part to check.
2. With a rebuildable compiler, time the scope ends and the five calls in
   `prescan_module_struct_names` separately (phase marks per call, summed over
   the loop) to find what the per-module cost depends on.
3. Cut the 320 `*-without-interface-hir` fallbacks by picking providers before
   their importers across batches; each fallback is a second parse and often a
   second HIR lowering of a module another unit owns.
