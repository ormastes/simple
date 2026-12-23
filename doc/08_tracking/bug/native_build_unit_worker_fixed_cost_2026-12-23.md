# Native-build unit worker: fixed cost per batch is the parse phase plus a growing MIR prescan (2026-12-23)

Bug id: `native_build_unit_worker_fixed_cost_2026-12-23`
Status: OPEN — the MIR prescan term (section 3) is fixed in source, not yet timed in a rebuilt compiler (section 4); the parse-phase terms are open.
Related: `mir_setup_inventory_scope_quadratic_2026-11-05.md`,
`mir_lowering_transient_scope_16m_objects_2026-11-22.md`,
`native_build_shared_hir_cache_provider_entry_vanishes_2026-12-23.md`.

Compiler `f5572d77d16b…`, source `efde393263a`, 64-unit batches, three release
tool builds running at once on one host (63 GiB RAM, one SATA SSD, ext4
`relatime`). All numbers below were read from the live workers with passive
`/proc` sampling (1 s) and from the build logs; nothing was attached or
signalled.

## 1. The "load_sources 65-150 s" bucket is the parse phase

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

**The wall column is contaminated and must not be used.** Between 18:05 and
18:30 two full worktree checkouts and another session's build lanes were
writing to the same disk. In that window a second worker was off-CPU in
84-88 % of samples, in `jbd2_log_wait_commit`, `__jbd2_log_wait_for_space`,
`folio_wait_bit_common`, `do_get_write_access` and `wait_transaction_locked`,
with a `.hirkey`, `.tldr`, `.tldrs` or `.spab.seal` file open, and host I/O
pressure was `full avg300=50`. Outside that window the workers are CPU-bound:
at 17:53 four workers had used 87-94 % of their elapsed time as CPU
(954 s / 835 s, 331 / 310, 186 / 161, 221 / 203), at 18:50 four had 72-97 %,
and an strace of a small cold native-build on a quieter disk showed 67 fsync
calls at 0.96 ms each, 0.064 s of 3.9 s wall.

So fsync and journal waits are a cost only under heavy disk load; they are not
the term to fix, and `file_atomic_write` stays as it is. What holds from the
table is the CPU column: about 41 s for the plan loop and 15 s for the load.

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
ten workers), more than proportionally to the module count. The module count
alone does not order the rows (437 modules cost more than 494).

## 4. Cause of section 3: a whole-table copy per registered function

The compiler that ran these builds is seed-built (package `PHASE` 2). The Rust
seed gives dicts value semantics by copying at a store from a place:
`self.f = local` calls `rt_dict_copy`
(`src/compiler_rust/compiler/src/mir/lower/lowering_stmt.rs:1161`). Binding
`var d = self.f` does not copy; the store back does.
`register_provider_callable_link_fields_v1` (`provider_metadata.spl`) did
`var t = self.callable_text_value_abi; t[k] = v; self.callable_text_value_abi = t`
for every function of every prescanned module. Two gdb samples of a small build stopped
in that copy, and `objdump` shows the call in that function.

Same statement shapes in a probe, seed JIT, one process per row:

| shape | functions | time | peak RSS |
|---|---|---|---|
| store back (old) | 5,000 | 1.9 s | 952 MiB |
| store back (old) | 10,000 | 8.5 s | 3,503 MiB |
| store through the field (new) | 10,000 | 12 ms | 92 MiB |
| store through the field (new) | 20,000 | 24 ms | 93 MiB |

Twice the functions cost four times as much before and twice as much after.
That is about 170 ns and 70 bytes per copied row, and the copies are not freed
before the enclosing scope ends. The same probe built by the self-hosted
compiler is linear in both shapes: it aliases instead of copying, so a compiler
built by itself never paid this cost.

Reasoned, not measured: 18,000 registered functions copied against a table of
half that average size are 1.6e8 rows, about 28 s, the size of the 31-45 s seen
for 580-769 modules. The effect on a real worker needs a compiler rebuild.

Also changed, same cause: the link-table store per imported extern
(`exact_extern_provenance.spl`), the signature store per extern
(`record_exact_extern_declaration_v1`), and four provider ROW loops that bound
`val m: HirModule = self.provider_method_modules[i]`. In the compiled function
that bind copies all 11 dicts and, element by element, the arrays of the
module. Probe with 200-entry modules: 20,000 binds took 807 ms and 364 MiB,
reads through the place 3 ms and no growth.

## Not done

- Restricting the prescan to the modules a unit can reference would change
  which module wins a bare-name collision in the name-keyed layout maps
  (first module wins), so it is not a no-behaviour-change edit.

## Next steps

1. (Withdrawn 2026-12-23: fsync of cache files is not a cost on an unloaded
   disk, see section 1. `file_atomic_write` is not to be weakened.)
2. After the next compiler rebuild, compare `struct_prescan` against the table
   in section 3.
3. Cut the 320 `*-without-interface-hir` fallbacks by picking providers before
   their importers across batches; each fallback is a second parse and often a
   second HIR lowering of a module another unit owns.
4. Known copies left in place (small tables, or an alias that is not provably
   safe): a lifted lambda copies about 110 lowering tables
   (`lower_lambda_value_for_type`); `lower_module_emit_fn_v1`,
   `lower_struct_type`, `lower_class_type` and `lower_static` store back one
   module's own table per declaration; `prescan_module_struct_names`,
   `prescan_module_functions_v1` and `prescan_literal_lend_closure_v1` bind
   each module once per pass, which is linear.
