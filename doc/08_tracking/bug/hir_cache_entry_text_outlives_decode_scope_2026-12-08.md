# MIR shard worker HIR load keeps ~8 MiB per module on the full CLI (2026-12-08)

Status: PARTLY FIXED. Two owners are reduced (the entry text and repeated
decoded texts). The full-CLI MIR worker still does not fit in 6 GB, or even
16 GiB. See "What still blocks 6 GB".

## Symptom

MIR shard 0/8 of the full CLI (`src/app/cli/main.spl`, 1,896 closure
modules) was replayed alone in a 16 GiB cgroup. The worker re-runs the
frontend and loads every closure module from the HIR cache, interface-only
(`hir-residency armed`, `[hir-cache] hits=1895 misses=1`). RSS climbed about
8.4 MiB per loaded module, and the run was killed at 1,818 modules, before
MIR lowering started. Earlier figures for this run in
`mir_shard_staged_batch_rss_growth_2026-12-07.md` were KiB values read as
MiB; they are corrected there.

## Vehicle

- Tree: release/1.0.0 `099747a0c47` (the tree whose SCV snapshot and caches
  the replay reads), seed runtime as hosted archive.
- Replay: argv and environment of a captured MIR worker (`SIMPLE_*`,
  `MALLOC_*`, `LLVM_*`, `SIMPLE_BOOTSTRAP=1`, `MALLOC_ARENA_MAX=2`), 16 GiB
  cgroup, swap off, `SIMPLE_PHASE_RSS=1`.
- Slope: least-squares fit of `rss_kib` over every `phase3:hir:file:start`.

## Owners (heap profile)

An `LD_PRELOAD` call-stack profiler took a dump every 30 s. Between two dumps
inside the HIR load (154 and 1,064 modules loaded; 910 modules), live heap
grew by 7,013 MiB. The profiler records 1 in 4 blocks under 64 KiB, so those
figures are scaled by 4.

| owner | MiB | per module | status |
|---|---|---|---|
| decoded symbol tables (`hc_dec_symbol_table`, `hc_dec_scope`, `hc_dec_hir_symbol` and the `HirType` trees under them) | 2,487 | 2.7 MiB | open, see below |
| entry text from `rt_file_read_text` | 1,280 | 1.4 MiB | fixed (1) |
| runtime heap-registry hash table (`hashbrown` rehash, `RawTable<(usize, ())>`) | 862 | 0.9 MiB | runtime-owned, not changed |
| raw-struct promotion copies (`rt_transient_raw_promote`) | 768 | 0.8 MiB | the promoted projection itself |
| other decoded HIR (structs, enums, variants, functions) | 693 | 0.8 MiB | projection, open |
| decoded text lines (`rt_string_split` in `FlatPoolReader.new`) | 497 | 0.55 MiB | reduced (2) |

`rt_transient_heap_promote` adopts heap objects in place, so blocks under
`hc_dec_*` are the promoted interface projection, not leaked scratch. The
projection (`hir_module_interface_only_v1`) drops function bodies but keeps
the whole `SymbolTable`.

A decode census of ten full-CLI entries, one every 190th file, ran with the
generated decoder on the seed. In the import-heavy modules, more than 90 %
of the symbol rows are declared by another module: `lib.common.format` has
1,091 rows, 1,015 foreign; `compiler.backend.linker.sym_resolver` has 1,728,
1,648 foreign. Sampled test_runner_new entries look the same.

## Why the full CLI is steeper than test_runner_new

The "745 KiB/module" test_runner_new figure is a later-half fit on another
binary. It is not comparable. On the same base binary (`45c4b5e7c0cc2de0`),
test_runner_new shard children were armed and all cache hits, and they grew
2.1 to 2.5 MiB per module over their whole HIR load. The full CLI grows
8.4 MiB. Mean entry size is 1.32 MB against 0.46 MB (2.9x). The rest is
symbol-table replicas: compiler modules import much larger surfaces.

## Fix 1: the entry text dies with the decode scope

`hir_cache_entry_read_v1` read with `rt_file_read_text`. Its result is
allocated outside the transient heap and parked in a one-entry cache that is
overwritten, never freed. Every hit therefore kept its whole entry, 1.32 MB
on average. It now reads with `rt_file_read_regular_no_follow_bounded`, an
ordinary runtime string the caller's scope owns. A symlinked or oversized
entry falls back to the old reader.

Spec: `test/01_unit/compiler/driver/hir_cache_entry_integrity_spec.spl`
covers exact bytes (CR, CRLF, no final newline), absent, directory and empty
entries, same-length replacement, a symlinked entry, no scope opened, and
registry growth. The seed registry counter reads 0, so the last case only
discriminates natively; the figures below are the native evidence.

## Fix 2: decoded texts are shared across cache entries

`hir_decode_intern_lines` already pointed repeats within one entry at that
entry's first string. Across entries, every importer still kept its own copy
of the same module names, snapshot paths and declaration keys. Over all
1,895 entries the distinct texts of 12 bytes or more come to 46.8 MiB with
headers. Counted per entry, a 190-entry sample holds 7x that.

`hir_cache_load`, the one loader that owns its decode scope, now arms a
process-wide table at scope state 0:

- A decoded line equal to a text an earlier committed load kept points at
  that string.
- After a hit is promoted, the lines first seen by that load are promoted
  while the scope is paused and join the table.
- A rejected decode commits nothing.
- Arming is refused inside any other scope; HIR shard transactions call
  `hir_cache_load_in_owned_scope` directly.
- The build session heap is on by default (`SIMPLE_BUILD_SESSION`). With a
  live session, the table, its strings and the decoded modules are all
  session-owned and die together. The table is recreated whenever the
  session id changes.

`SIMPLE_HIR_DECODE_SHARE=0` turns it off. The `[hir-cache]` summary line now
ends with `shared_text_hits=` and `shared_texts=`.

Spec: `test/01_unit/compiler/hir/hir_codec_cross_entry_share_spec.spl`
covers byte-identical re-encode, field values, an unarmed decode, a rejected
decode, a foreign scope, a session change and short lines.

A first build refused to arm whenever a session was live. Because the session
is on by default, it never armed in a real compile, and it measured
identically to fix 1 alone (2,769 / 4,972 / 7,670 MiB at 300 / 600 / 900
modules). That is why the table is tied to the session instead.

## Result

Full-CLI MIR shard 0/8 replay, 16 GiB cgroup, same tree (`099747a0c47`),
same caches and the same captured worker environment. The fix binaries carry
only the change named in each column. Run order was base, fix 1, fix 1+2
(disarmed build, stopped at 947 modules), fix 1+2, base. The repeats agree to
within 2 MiB at every mark.

RSS at `phase3:hir:file:start` (MiB):

| modules loaded | base `45c4b5e7c0cc2de0` (2 runs) | fix 1 `de33908762bad515` (2 runs) | fix 1+2 `ca3f4d54e4c24aad` |
|---|---|---|---|
| 0 (HIR start) | 1,691 / 1,692 | 1,691 / 1,691 | 1,691 |
| 300 | 3,095 / 3,095 | 2,769 / 2,769 | 2,636 |
| 600 | 5,754 / 5,753 | 4,972 / 4,972 | 4,634 |
| 900 | 8,873 / 8,875 | 7,671 / 7,670 | 6,593 |
| 1,200 | 10,966 / 10,968 | 9,319 | 8,604 |
| 1,500 | 13,000 / 13,002 | 10,922 | 10,027 |
| 1,800 | 16,267 / 16,268 | 13,832 | 12,201 |
| HIR end (1,896) | not reached | 14,631 | 12,395 |
| slope, KiB/module | 8,574 / 8,575 | 7,158 | 6,320 |
| how far | killed at 1,818 HIR modules | killed in `struct_prescan` at the cap; last phase line row 1,664 of 2,483 at 16,240 MiB | killed in `struct_prescan` at the cap; last phase line row 2,432 of 2,483 at 15,344 MiB, then 16,400 MiB with no `:done` |
| peak (`time -v`) | n/a (killed by `timeout`/cgroup) | n/a | 16,398 MiB |

Fix 1+2 cuts 4,066 MiB at 1,800 modules (25 %), 2.2 MiB per module.

- Fix 1 alone accounts for 2,435 MiB of that, 1.4 MiB per module, in line
  with the 1.32 MB mean entry.
- Fix 2 adds 1,631 MiB.
- `[hir-cache] hits=1895 misses=1 ... shared_text_hits=10807613
  shared_texts=330225`.

The table holds 330,225 strings, inside the 340,749 measured offline.
`hir_cache_load` wall time was not slower: HIR end came at +1,275 s
against +1,398 s for fix 1, on a host shared with other runs.

Byte identity: see "test_runner_new outputs".

### test_runner_new outputs

Both binaries were built from the release tip `6c1f3b09299`: base stage2
`07c21efa1f4a24a2`, fix stage2 `3e4ca6d8710d4e11` (this branch). Each
compiled the same `6c1f3b09299` tree. The run was `native-build --entry
src/app/test_runner_new/main.spl --entry-closure --mode dynload`, 8 MIR
shards, fresh caches, a 12 GB cgroup, `SIMPLE_BOOTSTRAP=1
MALLOC_ARENA_MAX=2 MALLOC_TRIM_THRESHOLD_=0`. Fix ran first, then base.

- 273 objects and 261 SMF parts are byte-identical (content-hash multisets).
- Both runs fail the final link on the same undefined `rt_font_load_bytes`
  as earlier records, so there is no linked app to compare.
- All 8 shard children print `[hir-cache] hits=261 misses=0`.
- HIR slope per shard child, whole HIR load: base 2,253 to 2,544 KiB/module,
  fix 1,475 to 1,720.
- Largest process (`time -v`): base 2,731 MiB, fix 2,544 MiB.
- Rerun with the final branch code (scalar row count, session id read through
  `transient_session_heap_id_v1`), fix stage2 `d312f0d3dec2c701`, against the
  same base outputs: 273 objects and 261 SMF parts byte-identical; every shard
  child `shared_text_hits=490500 shared_texts=48054`; HIR slope 1,443 to 1,807
  KiB/module; largest process 2,542 MiB.

## What still blocks 6 GB

No. A full-CLI MIR worker does not fit in 6 GB, and the replay still does
not reach MIR lowering in 16 GiB. In order:

1. **Interface HIR of 1,896 modules: 10.7 GB at HIR end with both fixes.**
   The remaining slope, 6.2 MiB per module (6,320 KiB) in total, is the
   interface projection plus runtime overhead. By the base profile: decoded
   symbol tables 2.7, heap-registry table 0.9 (runtime-owned), raw-struct
   promotion copies 0.8, other decoded HIR 0.8, decoded lines under 0.55;
   the rest is unattributed (the profile samples small blocks). For 6 GB at
   a 1.7 GB pre-HIR floor, the slope would have to be under 2.3 MiB per module. The next owner is
   step 2 of `doc/05_design/compiler/perf/hir_import_replica_residency_v1.md`:
   do not hold per-importer replicas of imported symbol rows in
   interface-only modules. It needs the inventory of what MIR reads through
   `provider.symbols` first: a missing replica row resolves silently, and
   byte identity on test_runner_new would not cover full-CLI-only shapes.
2. **`aot:mir_setup:struct_prescan`: +2.8 GiB over 2,432 rows** (12,501 ->
   15,344 MiB, ~1.2 MiB per row). This is where the fixed run now dies. It
   already runs in one phase scope. On test_runner_new it peaks at +620 MiB
   over 499 rows and keeps +290 MiB after `:done`, so about half of it is
   scratch held until phase end, and half is retained registries. Ending the
   phase scope every N modules would cap the scratch part. The scope end
   promotes the whole accumulated registry graph each time
   (`driver_mir_inventory_scope_end_v1`), so that trade needs measuring.
   Not changed here.
3. **The MIR stage itself** has not been measured on the full CLI. On
   test_runner_new it adds 239 to 842 MiB per 32 owned modules.
4. **The coordinator**: 6.6 GB while it supervises the HIR pool
   (`mir_shard_staged_batch_rss_growth_2026-12-07.md`).

The 9.0 GB MIR admission floor (`src/app/cli/shard_mem_clamp.spl`) is
unchanged. No cap, budget or admission price was raised.

## Follow-up 2026-12-08: imported-callable replica rows pruned

`hir_interface_symbol_prune_v1` (replica step 2, design
`doc/05_design/compiler/perf/hir_import_replica_residency_v1.md` section 4a)
drops foreign Function/Method rows that nothing retained in an
interface-only module references. Same replay, same caches:

| | base e0e482f3e37 | fix |
|---|---|---|
| KiB per module | 6,315 | 3,261 |
| RSS at HIR end | 12,309 MiB | 7,086 MiB |
| `struct_prescan` | +2.8 GiB, dies at row 2,432 | +1.4 GiB, done |
| dies in | `struct_prescan` | first claimed module's MIR lowering (8.2 -> 16.0 GiB) |

Item 2 above shrank by half without a prescan change. Item 1 is still over
the 2.3 MiB/module target. The new first blocker is MIR lowering of one
claimed module (`compiler.mir._MirLoweringExpr.switch_operators_calls`,
`lower_module_transient_scoped` over all 2,483 providers): about 8 GiB in
40 s, owner not yet attributed.

## Follow-up 2026-12-08 (2): nested scopes, binding versions, imported layouts, chunked prescan

Design section 4b. Same replay, unprofiled, order fix/base/fix:

| | base 24cdc0a68cd | fix |
|---|---|---|
| KiB per module | 3,232 | 2,038 |
| RSS at HIR end | 6,662 MiB | 4,524 MiB |
| `struct_prescan` | +1.6 GiB, 96 s | +0.3 GiB, 43 s |
| first claimed module | killed at 16 GiB | lowered; 152 and 208 claimed modules lowered in 2,700 s (two runs) |

Item 1 above now meets the 2.3 MiB/module target. Remaining owners in the
profiled base window: the persistent raw registry of promoted blocks
(`rt_persistent_raw_register`, 192 MiB per 471 modules, runtime lane), struct
/ enum / symbol decode (205 MiB), a `gimli` raw-vec growth (65 MiB, not
attributed), and the first claimed module's MIR lowering (peak 15.4 GiB,
MIR lane: `provider_metadata.build_provider_layout` /
`ensure_provider_session` registrations dominate the retained delta).
