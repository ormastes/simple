# Parse phase adds 2.7 GB to a frontend child on the full CLI (2026-12-07)

Status: OPEN, partly fixed (per-file parse scratch, 2026-12-08: see the last section; parse end growth 1956 -> 1759-1783 MiB at release `6c1f3b09299`). The input fact snapshots no longer keep their
scratch (669 -> 37 MiB on the full CLI) and the aspect registry no longer
rebuilds its path table for every file past its 1,024-path cap (parse end
growth 2133 -> 1704 MiB, see "Loop growth is allocation" below). The per-file
loop still adds about 1.1 GB and the registry freeze about 0.6 GB. See "What
remains". Target: parse end growth within 96 MiB + 220 KiB per source row
(1660 MiB on the full CLI; measured 1704). The gate budgets (240 and 390
KiB/row since 2026-12-08, 300 and 440 before) are a ratchet above that
target and may only go down.

Parent record: `hir_mir_shard_retention_symbol_tables_2026-12-07.md`
("What remains above 6 GB", item 3).

## Symptom

A MIR shard child re-runs the frontend. On the full CLI
(`src/app/cli/_CliMain/main_and_help.spl`, 4,286 parsed sources, 7,280 rows)
shard 0 grows by 2.7 GB between `phase2:parse:start` and
`phase2:parse:returned`. About 1 GB of that arrives in the last ~100 s, in
steps.

## Measurement

Route and env: the row route of the parent record (`SIMPLE_MIR_SHARDING=1
SIMPLE_MIR_SHARD_COUNT=8 SIMPLE_FILE_WORKERS=1`, 12 GB cgroup, cold caches),
`SIMPLE_PHASE_RSS=1`, seed `c688899df5f4d1b1`, cwd a clean worktree at
release/1.0.0 `145b636bf83`.

Binaries. Both are built from `145b636bf83` with the SCV incremental admission
commits reverted in the build tree only (`7a80508a29c`, `d25c0f109cd`,
`f8dfc0a9eef`): with them the coordinator reaches 12.5 GB and no shard child
starts, see `scv_incremental_admission_coordinator_rss_12gb_2026-12-07.md`
(PR #15228; fixed by #15258).
- base stage2 `f5b20c451283ae73`: that tree plus phase marks with heap counters;
- fix stage2 `94438a6ae1c9d129`: that tree plus this change.

### Attribution: full CLI, MIR shard 0

RSS in MiB at each mark. `live` and `aux` are the runtime's own counters
(`rt_heap_live_bytes`, `rt_heap_aux_live_bytes`) from the base probe build.

| mark | base RSS | base live + aux | fix RSS | step, base -> fix |
|---|---|---|---|---|
| `phase2:parse:start` | 1300 | 520 + 289 | 1300 | |
| `phase2:surface:loop:done` (4,286 parses, 16-18 min) | 2792 | 652 + 740 | 2784 | +1491 -> +1484 |
| `phase2:surface:registry:freeze:done` (inside the scope) | 4306 | 1255 + 988 | 4300 | |
| `phase2:surface:registry:done` (scope ended) | 3354 | 721 + 836 | 3348 | +562 -> +564 |
| `phase2:surface:fact_snapshots:done` | 4023 | 857 + 1270 | 3385 | +669 -> +37 |
| `phase2:parse:returned` | 4023 | | 3385 | total +2723 -> +2085 |

So the "1 GB in the last ~100 s" is two things:

1. **Registry freeze, 128 s.** `ModuleSurfaceBuilder.finish_into` resolves
   every import and export route of every surface inside one transient scope.
   It allocates 10.6 M objects and peaks 1.5 GB above the loop end. The scope
   end frees them; 562 MiB of RSS stays, of which 161 MiB is live heap.
2. **Input fact snapshots, 7 s, 669 MiB.** After the scope has ended,
   `native_module_input_fact_snapshots_v1` builds one fact set per module.
   Each imported target costs a slice digest: seed and selection dicts, the
   joined slice text and its SHA-256 byte array. None of it is freed outside a
   scope: the counters show +136 MiB of objects and +434 MiB of container
   buffers that are "live" only because nothing releases them.

The per-file loop is the rest: +1491 MiB of RSS for +583 MiB of live heap
(132 MiB of objects, 451 MiB of container buffers; about 870 retained objects
and 140 KiB per parsed file).

## Fix (this change)

- `_native_module_input_fact_set_scratch_v1`
  (`src/compiler/80.driver/cache/native_module_input_fact_snapshots.spl`):
  one transient scope per module, only the fact set is promoted. A caller's
  own scope is kept.
- `add_streaming_module_surface` digests a declaration-only module's body
  with `driver_scratch_sha256_text_v1` instead of `sha256_text`. That call
  runs after the per-file scope has ended.
- Four phase marks split phase 2 after the per-file loop:
  `phase2:surface:loop:done`, `registry:freeze:done`, `registry:done`,
  `fact_snapshots:done`.

Checks:
- Probe build (not committed), `SIMPLE_TMP_FACT_CHECK=1`: after all snapshots
  are built, every module's kept fact set is compared field by field against
  an unscoped recomputation (validity, reason, module id, every dependency id
  and digest, every resolution field and probe).
  - `test_runner_new`: `[tmp-fact-check] ok checked=522 deps=1466 probes=43872`
    (probe stage2 `b3e0592031681701`).
  - full CLI: `[tmp-fact-check] ok checked=8201 deps=44998 probes=1066274`.
- `test/01_unit/compiler/driver/native_retained_input_facts_spec.spl`: new
  example, 24 consumers importing four different items, each kept set equal to
  the direct computation. The older example "retains an exact missing-source
  refusal" fails on release/1.0.0 without this change as well
  (`expected ambiguous-dependency-source to equal missing-dependency-source`).
- `src/app/test_runner_new/main.spl`, full build, base vs fix:
  229 objects, the linked app and the 4 libs are byte-identical. Largest single
  process peak 5538 -> 5498 MiB, wall time 19:02 -> 21:00 (shared host).
Gate: `test/05_perf/compiler/driver/parse_phase_rss_budget.shs` (25 selftest
fixtures). Per process it judges two growths over `phase2:parse:start`: the
end value at `phase2:parse:returned` (96 MiB + 300 KiB per source row, 240 since
2026-12-08) and
the highest RSS of any phase-2 line up to it (96 MiB + 440 KiB per row, 390 since
2026-12-08; the
freeze peaks inside its scope). A process cut inside phase 2 FAILs when its
highest RSS is over budget. ERRORs: interleaved or overlapping children,
`ok=false`, and any phase-2 mark below the `parse:start` value (a swapped
run), and any line with `swap_kib` above 0. A log written before that field
existed is judged with a NOTE; the retracted run below is such a log and
still reads PASS.
The budgets are a ratchet at the release-tip level below and may only go down.
- full CLI, attribution base: `FAIL — 1 process(es) checked, parse-phase RSS growth 2722 MiB (7280 rows) > budget 2228 MiB`.
- full CLI, attribution fix: `PASS — ... 2084 MiB (7280 rows) <= budget 2228 MiB; highest 2999 MiB <= 3224 MiB`.
- full CLI, release tip `92d3b9aa6b5` (the fix is merged) plus the warm-ups: `PASS — ... 2140 MiB (7280 rows) <= budget 2228 MiB; highest 3151 MiB <= 3224 MiB`.
  The highest mark is `registry:freeze:done`: 4492 - 1340 MiB.
- `test_runner_new`: base 157 MiB, fix 131 MiB against 242 MiB; highest 234
  and 237 MiB against 310 MiB. Both PASS: the gate does not discriminate on
  this closure.

## What remains

Parse still adds 2084 MiB on the full CLI.

1. **Per-file loop: +1484 MiB, about 580 MiB of it live.** The live part is
   the surfaces themselves. The other ~900 MiB is resident memory with no live
   bytes behind it. The stage2 runtime uses glibc malloc; a per-file scope
   frees its scratch chunk by chunk, and the promoted survivors (about 870
   small objects per file, promoted in place) most likely stay scattered between the freed
   chunks, so the pages cannot be returned. In the runtime source at tip (the
   binaries link a frozen prebuilt runtime archive) `rt_transient_array_scope_end`
   trims only when a scope freed 16 MiB or more.
   - If that is the cause, the driver cannot fix it: promotion keeps objects where they
     were allocated. It needs the runtime to place scope allocations in their
     own region and copy survivors out, or a compacting promote.
   - One experiment, fix binary with `GLIBC_TUNABLES=glibc.malloc.mxfast=0`
     (no fastbins): loop +1342 MiB instead of +1484, parse end 3253 MiB
     instead of 3385. So fastbin scatter is about 130 MiB of it, not the bulk.
     The mechanism behind the rest is not established; the placement
     explanation above is an inference from RSS growing without live bytes.
     glibc in-use versus free bytes at `loop:done` would settle it: in-use
     near RSS means allocations the runtime counters do not track.
2. **Registry freeze: +562 MiB retained, 161 MiB of it live; 1.5 GB transient
   peak.** Same shape as item 1 inside one large scope. The freeze could run
   per surface in its own scope, in
   `src/compiler/20.hir/hir_lowering/module_surface_registry_index.spl`.
3. The frontend-cache hit path (shards 1-7, warm builds) was not measured on
   the full CLI.

## At the release tip (2026-12-08)

Stage2 `79fa8a2fa003cbe5`, built from `92d3b9aa6b5` (which contains the fix)
plus the warm-ups below, nothing reverted, same route, cold caches:

| mark | RSS MiB |
|---|---|
| `phase2:parse:start` | 1340 |
| `phase2:surface:loop:done` | 2827 |
| `phase2:surface:registry:freeze:done` (inside the scope; the highest mark) | 4492 |
| `phase2:surface:registry:done` | 3443 |
| `phase2:surface:fact_snapshots:done` | 3481 |
| `phase2:parse:returned` | 3481 |

- Parse adds 2140 MiB, in line with the attribution fix run (2084). The
  snapshot step is 38 MiB and takes 6.8 s (base 6.8 s, first fix 5.7 s).
- Follow-up in this run: the SHA-256 table is filled before the first scratch
  scope, and the registry lookup's bucket memo is built once outside any
  scope. Built inside a module scope it was rebuilt for every module.

**Retracted: "parse adds 1346 MiB, parse end 2687 MiB at the rebased head".**
That run (stage2 `883a5f5dfb3743cc`, `66301b46394` plus the fix) is not a
measurement. Its RSS fell twice by 1.2 GB in one second mid-loop and went
below its own `parse:start` value (1010 MiB at a point where 1341 MiB is the
floor); the host had 13 of 15 GiB of swap in use. Pages swapped out are not
resident, so RSS undercounted. The PR #15275 body and the 220 KiB/row budget
it shipped were based on that run; the budget is corrected here.

Closed for new logs (2026-12-08): the phase line now ends with the process's
own VmSwap, `swap_kib=<n>`, and both RSS gates (`parse_phase_rss_budget.shs`,
`prehir_floor_rss_budget.shs`) return ERROR on any non-zero value. A log
without the field is still judged, with a NOTE that swap was not checked.
Checked on `test_runner_new` shard 0 (stage2 `fde1db90f17dd00d`): all 1,126
phase lines carry `swap_kib=0`, no NOTE, pre-parse growth 113 MiB as before.

Follow-up (same day): every line reads `/proc/self/status` afresh, including
one logged while a scope is paused (`registry:freeze:done`, the in-phase
peak, used to repeat the value read before the freeze). A read without a
scope of its own leaks the status table, so at most 256 are made per
process; `test_runner_new` shard 0 makes 1 through `parse:returned`. A failed
or refused read prints `swap_kib=unknown`, and the gates ERROR on that and on
a process where only some lines carry the field.

## Loop growth is allocation, not fragmentation (2026-12-08)

"What remains" item 1 inferred that the loop's RSS grows without live bytes
because survivors sit between freed chunks. Measured, it is the other way
round: the memory is allocated and in use. The runtime counters
(`rt_heap_live_bytes`, `rt_heap_aux_live_bytes`) do not count boxed struct
values, runtime tables or strings the scope does not track.

Route, seed and pin tree as above; release/1.0.0 `099747a0c47`, base stage2
`204ed24aef50a158`. Both probes are `LD_PRELOAD` shims, not committed.

- glibc `mallinfo2` of MIR shard 0, sampled every 2 s: at 1,900 files RSS is
  1968 MiB with 1760 MiB in use in the main arena and 163 MiB mapped. In-use
  grew by 500 MiB over those files, RSS by 424. (This run was cut at 2,162
  files by a kill meant for another run.)
- Live bytes per allocating call site (malloc/free interposer, six frames).
  Live malloc bytes: 1153 MiB at `parse:start`, 2559 at `loop:done` (+1406),
  2667 at `registry:done` (+108). The traced process had 26 MiB in swap, so
  its RSS marks are not measurements; the byte counts are exact.

Loop growth by owner, MiB (a block is counted where it is allocated):

| owner | MiB | blocks |
|---|---|---|
| runtime heap-pointer sets (`register_heap_ptr`, hashbrown resize) | 293 | |
| `_aspect_declaration_begin_v2` (aspect registry) | 281 | 4.09 M |
| runtime persistent raw-block table (one block, doubles) | 256 | 1 |
| runtime transient tracking list (one block, high water) | 128 | 1 |
| `convert_flat_type` (surface types) | 77 | 1.73 M |
| `module_surface_from_owner` | 62 | 0.88 M |
| `representation_declaration_begin_v1` / `_end_v1` | 62 | 0.98 M |
| `CoreLexer.char_slice` (token interner) | 47 | 0.32 M |
| `module_surface_callable_from_header` | 27 | 0.55 M |
| `flat_ast_to_module_body` | 21 | 0.30 M |
| everything else | 152 | |

The freeze is different: live bytes grow by 108 MiB while RSS grows by about
600. That part is freed memory glibc keeps.

### The aspect registry rebuilt its path table for every file

`aspect_registry_reset_module(path)` runs at every parser init.
`_aspect_declaration_begin_v2` copied every recorded row and every path
state into a fresh array and a fresh dict before looking at the path. The
copies are born in the file's parse scope and promoted with the frontend
owners, so they become permanent; the containers they replace are permanent
too and nothing frees them. The path table is capped at 1,024 paths, so from
file 1,025 on each begin copied 1,024 states (one boxed struct each), set the
sticky overflow flag and returned: one 1,024-entry table and 1,024 blocks per file
that no reader can reach.

Fix (`src/compiler/10.frontend/aspect_registry.spl`): at the cap, a begin for
a path that has no state and no rows sets the same three flags and returns
without copying. The rebuild would have produced equal containers, and
`aspect_declaration_bytes_v2` already equals the sum it recomputes. A path
that has state or rows still takes the rebuild.

Red first, `test/02_integration/compiler/aspect_registry_path_cap_alloc_probe.spl`
(seed `c688899df5f4d1b1` native build; the seed interpreter's counters do not
move, so the spec runner cannot show the difference):
- release tip: `FAIL reason=aux-bytes-grew-22020096-over-256-begins`
  (86,016 bytes of table capacity per begin; boxed states are not in that counter);
- with the fix: `PASS late_begins=256 aux_grown=1015808 objects_grown=2050`.

Value checks: three new examples in
`test/01_unit/compiler/frontend/aspect_declaration_inventory_v2_spec.spl`
(rows and states of earlier paths survive begins past the cap; a path that
begins again at the cap still loses its rows and is admitted again; a reset
clears the overflow). 14 of 14 pass on the release tip and with the fix
(seed `c51f041049ac5486`; no self-hosted test runner is deployed on this
host).

Equivalence on the full CLI (probe stage2 `e0c4e45989e3b898`, not committed): on
every begin that takes the new return, the old rebuild was replayed into
locals and compared (rows kept, path count, byte sum):
`[tmp-aspect-check] checked=3328 bad=0 rows=0 paths=1024 bytes=185121` at the
last 256-step line, no line with `bad` above 0. This closure records no advice
rows, so the row comparison was trivially equal there.

Full CLI, MIR shard 0, both runs side by side on one host, `swap_kib=0` on
every line. RSS in MiB:

| mark | base `204ed24aef50a158` | fix `ba0214c81a120eeb` |
|---|---|---|
| `phase2:parse:start` | 1339 | 1339 |
| `phase2:surface:loop:done` | 2827 (+1487) | 2437 (+1098) |
| `phase2:surface:registry:freeze:done` (highest) | 4497 | 4098 |
| `phase2:surface:registry:done` | 3435 (+609) | 3037 (+601) |
| `phase2:parse:returned` | 3473 | 3043 |
| parse growth, end / highest | 2133 / 3157 | 1704 / 2759 |

Gate at the new budgets (240 and 390 KiB/row): base
`FAIL — ... 2133 MiB (7286 rows) > budget 1803 MiB`; fix
`PASS — ... 1704 MiB (7286 rows) <= budget 1803 MiB; highest 2759 MiB <= 2870 MiB`.
The drop (429 MiB) is larger than the 281 MiB the function allocated: the
4 M boxed states also filled the runtime's raw-block table. No profile was
taken with the fix, so that split is not measured.

### What remains after this (base profile, largest first)

Frontend and driver code:
1. `representation_frames_v1`: every file's declaration frames are promoted
   with the parser owners and dropped by the next `representation_parser_reset_v1`.
   62 MiB and about 1 M blocks.
2. Token interner: `core_token_text_intern_reset` replaces the dict after each
   scope; the dict it replaces was grown inside the scope and is never freed
   (32 MiB), and 0.32 M interned strings stay (15 MiB).
3. Other per-file "fresh container" resets, 4-10 MiB each: `reset_all_pools`,
   the claim containers of `aspect_registry_reset_module` (4 KiB per begin in
   the probe), `lexer_release_parse_source_globals`, `parser_reset_extend_enums`,
   `rt_criticality_reset_module`, `expr_reset`.
4. The first 1,024 files still rebuild the aspect path table (bounded by the
   cap; not measured apart).

Runtime (the stage2 links a prebuilt runtime; not reachable from this tree's
`.spl`): the heap-pointer sets, the raw-block table and the transient tracking
list are 677 MiB of the loop growth and are sized by block counts and by the
largest single scope; the freeze leaves about 500 MiB of freed memory resident.

Not looked at: with more than 1,024 parsed files the aspect declaration
inventory is in sticky overflow and no path is certified complete. That is
the registry's existing behaviour and is unchanged here.

## Runtime owners (a) and (b), measured (2026-12-08)

Route as above (full CLI, MIR shard 0, `swap_kib=0` on every line), tree
release/1.0.0 `5af46195328`. Stage2 binaries differ only in the runtime
archive they link (`libsimple_native_all.a`, built from this tree's
`src/compiler_rust` with the bootstrap cargo profile): base
`ee114c5285dbb958` (archive `2daa8ffab91ee9a1`), fix `d1bee03891aff803`
(archive `807ea4bee698780a`). The frozen seed archive (`e652ad86afc9eebd`,
stage2 `4200066ee8634923`) measures the same as base: parse end 3275 MiB,
growth 1933 MiB. **The gate is red at this tip before this change**:
1938 / 1976 MiB against a budget of 1803 MiB.

Probe counters (an uncommitted probe build: heap registry, session tables,
C raw-block tables and glibc `mallinfo2`, printed at scope ends) at
`loop:done` / `parse:returned`:

| table | entries | capacity | note |
|---|---|---|---|
| heap registry, 64 hashbrown shards | 10.2 M / 11.8 M | 28.5 M / 23.5 M | about 300 MiB |
| session `owned` set | 8.6 M / 10.1 M | 14.7 M | live session objects |
| session ordered list (Rust `SessionHeap.objects`) | 11.0 M at end | 16.8 M | about 10.1 M live (duplicates of `owned`, so equal to its count), about 0.9 M stale |
| C persistent raw-block table (16 B/entry) | 3.7 M / 5.3 M | 8.4 M | 128 MiB, 60 % growth load |

(a) What over-retains is one table. The session kept an ordered `Vec` of every
object it adopted beside the `owned` set. A free removed only the set
entry, and the Vec was not needed: session end can rebuild the values
from the set. It held 128 MiB mapped, 84 MiB resident, at parse end. Of
its 11.0 M entries about 10.1 M were live objects the set already
recorded and about 0.9 M were stale entries for freed objects, so most of
the saving is the removed duplicate record, not the stale entries. (An
earlier version said 10.2 M live / 0.8 M stale, which disagreed with the
10.1 M `owned` count in the row above; the live entries duplicate `owned`,
so the split is taken from that count. The unrounded probe numbers were not
kept; this is a reconciliation of rounded figures, 2026-12-09.) The
C twin (`rt_core_session_heap_objects`, `runtime_native.c`) appended one
entry per owned object and never dropped freed ones either.
- Fix, Rust: the set is the only record (`take_owned_objects` at session end).
- Fix, C: the list drops entries whose object is no longer registered before
  it grows, and grows anyway unless half the list was stale. For a malloc'd
  object it reads the registry only; for a slab float `core_float_slab_live`
  reads the slot's `kind` word (slab chunks are never unmapped). The C list
  still holds every live session object (`rt_session_heap_end` frees by one pass over it), so
  the compaction removes only stale entries. **The C side is unmeasured
  beyond the selfcheck**: no Stage 3 RSS run was made for it.
- Red first, Rust (follow-up, 2026-12-08): the first test,
  `session_keeps_no_entry_for_a_freed_object`, counted `owned.len()`, which
  is already 1 on the base, so it could not go red; it was replaced.
  `tests/session_heap_freed_object_bytes.rs` counts this thread's net heap
  bytes (counting `#[global_allocator]`) over 65,536 alloc/free cycles under
  one session after a warm-up. It catches any table that grows per freed
  object. It cannot see a stale key in an address-keyed table such as
  `owned`: freed addresses are reused, so the stale key is overwritten in
  place at no byte cost. The lib test
  `array_free_inside_session_drops_ownership` pins that case. On
  the base `88a442a1d74` (= `4c18dc23bdb^1`, detached throwaway worktree, test
  file copied in): `grew this thread's net heap by 524288 bytes (8.00
  bytes/cycle)`, FAIL. On the fix: PASS. C `rt_session_heap_selfcheck` (f)
  FAILs on the tip and passes 60/60 with the fix.
- CI (follow-up, 2026-12-09): the runtime crate sets `autotests = false`, and
  `cargo test --workspace --lib` skips `[[test]]` binaries, so until then no
  lane ran this test. The Linux leg of
  `.github/workflows/runtime-link-completeness-platforms.yml` now runs it on
  release/main pushes touching its paths (`src/compiler_rust/runtime/**`
  among them), on `ci:full` PRs and on `workflow_dispatch`. It is not a
  required check, and a newer push to the same ref cancels a running push run.
- Free order (follow-up): with the set as the only record, session-end frees
  ran in hash-set order, and ahash keys are random per process.
  `take_owned_objects` now sorts the addresses, so frees run in ascending
  address order within each registry shard (shard = fixed function of the
  address). Unit test `take_owned_objects_returns_ascending_addresses` FAILs with the sort
  removed and passes with it. Session end over 1 M live arrays
  (`session_end_sweep_timing` in `tests/session_heap_end_sweep_timing.rs`, release, 5 reps per run; base and sorted runs
  alternated, the hash-order figure is one run):
  base (insertion-ordered Vec) 137-157 ms, hash order (#15377) 373-383 ms,
  sorted 135-176 ms (median ~138 ms). Hash order
  was a 2.7x slowdown of the sweep; sorting removes it. In this bench
  insertion order is close to address order, so base is a best case for it.
  The sort cost: the first figure here (~10 ms) sorted the addresses in
  allocation order, which is already close to ascending. Session end sorts
  hash-set order, so the bench now shuffles first (deterministic
  Fisher-Yates). Re-measured 2026-12-09 at `06387d1a344`, release, 9 reps,
  host load ~50 on 20 cores: 1 M shuffled addresses sort in 11.4-17.2 ms
  (median ~14 ms). Session end in the same runs: 150-194 ms, higher than the
  figures above because the host was loaded; not a like-for-like A/B.

The other tables hold live entries. The registry's capacity comes from
churn, not from a peak. hashbrown leaves tombstones; when it runs out of
room with more than half its capacity in items, it doubles instead of
rehashing in place, so about 160 K items per shard end up in 512 K buckets.
Shrinking it at a scope end would be undone by the next file's churn, so
that is not done here.

(b) Freed memory is fragmented and the trim is already in place. The
freeze scope end frees 833 MiB (runtime counters) and calls
`malloc_trim(0)` (RSS 4041 -> 3219 MiB in the probe run). `malloc_info`
just after that trim (probe stage2 `e0353bc45c7acc3f`): 1085 MiB free
in the unsorted bin, in 640,319 chunks of 33 B to 23.9 MB (mean 1.7 KB);
arena 3483 MiB, mmap 213 MiB, so about 619 MiB of free memory stays
resident. `malloc_trim` already releases every whole free page, so what
stays is sub-page holes between surviving objects, which are promoted in
place. Returning it would need scope allocations in their own region with
survivors copied out. That is not cheap, and it is not done here.

Before/after, full CLI shard 0, alternated base1, fix1, fix2, base2, RSS MiB:

| mark | base1 | fix1 | fix2 | base2 |
|---|---|---|---|---|
| `parse:start` | 1328 | 1302 | 1302 | 1341 |
| `loop:done` | 2421 | 2223 | 2352 | 2429 |
| `registry:freeze:done` | 4082 | 3987 | 4022 | 4100 |
| `registry:done` | 3269 | 3173 | 3201 | 3289 |
| `fact_snapshots:done` | 3267 | 3168 | 3196 | 3318 |
| `parse:returned` | 3267 | 3168 | 3196 | 3318 |
| growth (gate) | 1938 | 1866 | 1894 | 1976 |

Means: parse end 3293 -> 3182 MiB (-110), highest mark 4091 -> 4005 MiB
(-87), gate growth 1957 -> 1880 MiB (-77). Still above the 1803 MiB
budget. The loop's wall time was 1088/1125 s base and 868/1137 s fix (a
shared host), so no slowdown is visible.

The Rust change reaches Stage 2 only through the runtime archive a stage2
links, i.e. a seed redeploy or bootstrap; the numbers above are measured
that way (a stage2 relinked against the rebuilt archive). The C change
reaches the core-C runtime (Stage 3+) and is not part of that archive.

Output identity, `src/app/test_runner_new/main.spl`, same route, base vs
fix stage2: all 230 objects, the 4 unit libraries and all 261 SMF parts
are byte-identical as content (object file names carry the producer
identity, which differs). This doc records no HIR-header comparison. The header
(`hir_cache_header` in `src/compiler/80.driver/driver_hir_cache.spl`) folds
`_hir_cache_identity_scope()`. When `frontend_parse_cache_scope()`
(`src/compiler/10.frontend/frontend_parse_cache.spl`) is non-empty, that is
the scope: the published `SIMPLE_FRONTEND_CACHE_SCOPE` plus the
`SIMPLE_HIR_CFG_SELECT` flag. When it is empty (`SIMPLE_FRONTEND_CACHE=0`, or
no published scope), the scope falls back to `hir_cache_identity_scope_v1`
(`driver_cache_scope_policy_v1.spl`): the raw published scope when
`SIMPLE_FRONTEND_CACHE=0`, else empty. The published scope
(`native_build_cache_scope_key`, `driver_build/incremental.spl`) folds the
`SIMPLE_CACHE_SCOPE` lane, backend, cpu, target features, opt level, compiler
identity, provider and optimizer identities and the cfg guard context; with
`SIMPLE_MIR_SELECTIVE=1` it appends `;mir-selective-object-owner-v1=` and the
framed `SIMPLE_MIR_SELECTIVE_OBJECT_CONTEXT`. The
publishers (`native_build_main.spl`, `driver_source_parse_support.spl`) pass
`native_build_frontend_identity()` as the compiler identity:
`frontend-exe=<executable + dynlib-closure hash>;sources=<frontend source
fingerprint>`, or an `uncacheable-<pid>-<time>` token when
the executable cannot be hashed or its dynamic-library closure is unavailable. Between these two stage2s the executable hash differs, which
alone changes every header; that it is the *only* differing term is not
established: this doc does not record the `SIMPLE_CACHE_SCOPE` lane or the environment of the two runs
(follow-up review, 2026-12-08). Both runs then fail the final link identically
(`undefined symbol: rt_font_load_bytes`), which does not depend on this change.
Parse growth on that closure: 683 -> 676 MiB at `parse:returned`.

## Per-file parse scratch (2026-12-08)

Items 1-4 of "What remains" (frontend side):

- Registry module resets (`aspect_registry`, `effect_registry`,
  `layer_eq_registry`, `rt_criticality_registry`) no longer rebuild their
  claim containers when the path has no claim, and the aspect declaration
  begin updates the path table in place when the path has no rows. That
  includes a known path at the 1,024 cap: the old rebuild dropped it and
  re-admitted it at 1,023 others, so it stays admitted with a pending state and
  `aspect_declaration_bytes_v2` is recomputed the same way. While an owner
  snapshot may hold the live containers (`*_owner_snapshot_v1` /
  `*_owner_restore_v1` set an `*_owners_borrowed_v1` flag) every reset still
  replaces the containers before any write.
- The token interner takes a dictionary born in the running scope
  (`core_token_text_intern_begin_source`, from `lex_init_with_path`).
  Replaced 2026-12-09 by an owner check on every interned lookup; see
  "Interner owner follow-ups (2026-12-09)".
- The streaming surface loop releases the representation frames
  (`representation_parser_release_frames_v1`) and the flat declaration pools'
  contents (`decl_pools_release_parse_scratch_v1`) inside the scope, before
  the owner promotion.

`rt_transient_heap_promote` walks persistent arrays and dicts, so a
scope-born value written into a process-lived container is kept by the next
promotion.

Probes (seed `c688899df5f4d1b1` native build):
- `test/02_integration/compiler/parse_scope_scratch_alloc_probe.spl`: release
  `5af46195328` `FAIL reason=aux-bytes-grew files=64 kept_aux=7627264 ...
  released_aux=7988224 released_objects=68610`; fix `PASS files=64
  kept_aux=4187904 kept_objects=67330 released_aux=1188864 released_objects=13570`.
- `test/02_integration/compiler/aspect_registry_path_cap_alloc_probe.spl`:
  release `5af46195328` `FAIL reason=aux-bytes-grew-1015808-over-256-begins`;
  fix `PASS ... known_aux_grown=0 known_objects_grown=258`. It now also checks
  that claims declared inside a scope into the process-lived containers survive
  64 churn scopes (aspect and effect registries), that a re-parse drops only
  its own claim, and that a reset under a borrowed snapshot leaves the snapshot
  unchanged. With the borrowed flag ignored it fails
  `reason=borrow-snapshot-claims-mutated`.
- Value specs: `test/01_unit/compiler/frontend/aspect_declaration_inventory_v2_spec.spl`
  (19 of 19), `test/01_unit/compiler/frontend/parse_scratch_scope_owner_spec.spl` (4 of 4 at #15422, 5 of 5 with the scope-identity example below).

Equivalence on the full CLI (probe stage2 `93fff7121366d9d8`, not committed):
every aspect begin replays the old rebuild into locals and compares rows kept,
path count, byte sum, flags and every other path's state:
`[tmp-aspect-check] checked=4352 bad=0 known=28 borrowed=0 had_rows=0
paths=1024 bytes=189239 overflow=true`, no line with `bad` above 0. 28 begins
were for a known path (the in-place cap path runs); no begin was borrowed and
no path had rows, so those branches are covered by the probe only.

Full CLI, MIR shard 0, seed `c688899df5f4d1b1`, pin tree `5af46195328`, run in
the order base, fix, fix, base, one at a time, `swap_kib=0` on every line.
Base stage2 `4623a1b3cae562d3` (release `6c1f3b09299`), fix stage2
`a2d586db160e1ffb` (same tree plus the change). RSS growth over
`phase2:parse:start`, MiB:

| mark | base B3 | fix F3 | fix F4 | base B4 |
|---|---|---|---|---|
| `surface:loop:done` | 1097 | 842 | 828 | 1097 |
| `registry:freeze:done` (highest) | 2775 | 2515 | 2502 | 2775 |
| `registry:done` | 1960 | 1763 | 1754 | 1960 |
| `parse:returned` (end) | 1956 | 1759 | 1783 | 1956 |

The base fails the 240 KiB/row end budget on its own (1956 > 1803 MiB): at
`6c1f3b09299` the step from `loop:done` to `registry:done` is 864 MiB, against
601 in the path-cap fix run on `099747a0c47`; the loop itself matches (1097
against 1098). What owns that step's growth is not attributed. The fix takes
the end to 1759-1783 MiB (PASS, 20 MiB under the budget) and the highest mark
to 2502-2515. The high budget goes down from 390 to 360 KiB/row (2657 MiB);
the end budget stays at 240. Target 220 (1660 MiB) is not reached.

## Registry freeze: what pins the freed memory (2026-12-08)

Runtime owner (b) above said the ~619 MiB of freed memory left resident after the
freeze scope is sub-page holes between promoted survivors, so returning it
needs a scope region with survivors copied out. Measured, most of it is
pinned by something else: small objects born while the scope is **paused**.
No fix lands with this section; it records the mechanism and the designs.

Route as in "Runtime owners (a) and (b)": full CLI, MIR shard 0, tree
release/1.0.0 `5af46195328`, stage2 `d1bee03891aff803`. Its runtime archive
carries #15377. Later runtime changes (#15379 and the other session-heap edits to
`value/collections.rs` up to `24cdc0a68cd`) are not in it.
`module_surface_registry.spl` and `driver_source_parse_streaming.spl` are
unchanged from `5af46195328` to `24cdc0a68cd`.

Probe: an `LD_PRELOAD` shim, not committed.
- It tags every allocation made after `phase2:surface:loop:done`.
- It records whether the calling thread's transient scope was running. It
  reads the C raw-scope flags `rt_transient_raw_active` and `_paused`. These
  are static thread-locals in the non-PIE stage2's `.tbss` (symtab offsets
  0x11320/0x11330), read at `tpidr_el0` + the TCB (16 B, aligned to the
  `PT_TLS` alignment) + the offset. The read was checked against a synthetic
  binary with known `__thread` flags. There is no resume, so a scope runs,
  then pauses, then ends.
- At the phase marks it walks the glibc main heap chunk by chunk, uses
  `mincore` to find resident pages, and charges each resident page's free bytes
  to the live chunks on that page.

One run per row; page size 4 KiB. Values are truncated to whole MiB, so the
three parts below (274 + 375 + 37 = 686) differ from the 687 total by rounding.

| `registry:done` (after the scope-end trim) | MiB |
|---|---|
| main heap resident | 3005 |
| resident free, pages pinned only by freeze-born chunks | 687 |
| of which pinned only by chunks born while the scope **ran** (promoted survivors) | 274 |
| of which pinned only by chunks born while it was **paused** or outside it | 375 |
| of which pinned by both | 37 |
| resident free pinned by pre-freeze chunks | 2 |
| freeze-born live bytes: running-born / other | 180 / 24 |

At `loop:done` only 84 MiB of free memory is resident: the per-file loop
leaves free memory in 15 K large chunks that are trimmed, not in holes. At
`registry:freeze:done` (scope paused, nothing freed yet) 7 MiB is free in
253,669 chunks, about 28 B each, spread across the scope's pages.

**Mechanism.** Mid-scope frees leave about 253 K small holes, one in nearly every page
the scope touched. After the pause, `module_surfaces_promote_reason` builds
promote-root carriers. While the scope is paused and a build session heap is
live (`build-session: id=1` in this run's log), `track_transient_heap` hands
new objects to the session (`allocation_uses_session_v1`). The carriers
therefore live until session end. Without a live session they would be
untracked, which means permanent. glibc serves these small requests from
the holes. At scope end everything else on those pages is freed, and one carrier
per page keeps the page resident.

**What-if, measured.** The same shim served every allocation of 512 B or less
made while the scope was paused from its own mmap pool instead of glibc
(free is a no-op there, realloc copies out):

| mark | glibc | paused-born pool | delta |
|---|---|---|---|
| `registry:done` heap resident | 3005 | 2582 | -423 |
| `registry:done` resident free, paused-pinned + both | 412 | 0 | |
| `parse:returned` heap resident | 3033 | 2617 | -416 |
| `parse:returned` resident free, run-only | 229 | 251 | |

The table counts **main-heap resident memory only. -423 MiB is not a net RSS
saving.** The pool sits outside the heap and is not in these rows. Its free is
a no-op and every block carries a 96 B probe header, so by `registry:done` it
had bumped through 247 MiB (340 MiB by `parse:returned`). Neither its resident
size nor process RSS was recorded. A real allocator would reuse freed blocks;
the live payload was 12 MiB.

The pool ended with 392,294 live blocks, 12 MiB in total (354,787 of them 32 B
or less), out of 2.54 M paused-born allocations.

**Attribution: 45 % measured, the rest inferred.** Only the top 15 stacks were
printed. Every one starts in `module_surface_manifest_roots_v1` (8 stacks) or
`module_surface_promote_fields` (7 stacks), in
`20.hir/hir_lowering/module_surface_registry.spl`, called from
`module_surfaces_promote_reason`. Those 15 stacks hold 176 K of the 392 K
blocks (45 %). The remaining 55 % is **inferred** from the code to come from
the same carriers, not measured.

The carriers, per surface (x 4,292 surfaces):
- `promote_fields`: 43 direct `fields.push(ModuleSurfaceRoot.X(...))`
  shells, plus one loop push (`for root in module_surface_manifest_roots_v1(...):
  fields.push(root)`) that copies the manifest roots' shells into `fields`.
  (Corrected 2026-12-09: this said 44 direct shells.)
- `manifest_roots_v1`: 4 base roots, plus one `Texts([...])` per read, plus
  `ManifestPolicy` + `Texts([...])` + 10 `Texts(values)` per policy. Every
  literal `Texts([a, ...])` also allocates a fresh list.
- **The outer arrays.** `module_surface_promote_fields` ends with
  `rt_transient_heap_promote(fields)` (line 653) and never frees `fields`. Its
  copy of `manifest_roots_v1`'s array is not freed either. Only two functions
  in the file call `rt_array_free`: `module_surface_promote_roots`, the
  registry-level path, on its outer array only, and
  `module_surface_promote_scope_sentinel`, on its own probe array. Neither
  frees a per-surface carrier. So each surface also leaves its
  outer `[ModuleSurfaceRoot]` arrays and their data buffers behind as
  paused-born survivors, beside the enum shells and fresh lists inside them.

One surviving carrier pins its page, so a fix has to cover every carrier site,
not just the largest.

**Fix A (owning lane: HIR lowering / parse registry, not the runtime).** Stop
the carriers outliving the promote. Two options:
1. Promote each root value directly inside the existing promote-share window,
   instead of wrapping it in a `ModuleSurfaceRoot` shell. Nothing is then
   allocated while the scope is paused. Costs:
   - **The promote call count rises.** `module_surface_promote_fields`
     deliberately makes one batched promote per surface. Linux S3-1, recorded in
     its docstring, was a 45-minute stall at ~46 GB RSS that the batching fixed.
     Option 1 goes back to 48 or more calls per surface, plus one per text for
     every `Texts([...])` list.
   - **The pinning spec must change.**
     `test/01_unit/compiler/hir/module_surface_promote_field_batching_spec.spl`
     pins the batching.
   - **The failure signal is lost.** The carrier's promote verdict is the only
     one this path gives: promoting a field that is already retained yields no
     verdict (see that function's docstring).

   Possibly, the per-call O(N) cost behind S3-1 is now deferred to one compaction at
   scope end (`rt_transient_array_scope_end`, `value/collections.rs` ~4330,
   BSM P0). That is not verified, and it does not restore the lost verdict.
2. Keep the carriers, and after the promote succeeds free everything the
   function allocated itself, never the payloads:
   - the enum shells;
   - the fresh `Texts([...])` lists;
   - the outer `[ModuleSurfaceRoot]` arrays and their data buffers. This
     includes `fields` in `module_surface_promote_fields`, which is never freed
     today.

   No enum-shell free extern exists today (only `rt_array_free` /
   `rt_object_free`), so this needs a new runtime entry. `rt_array_free_deep`
   is not one: it refuses the whole call when an element is an enum (or a
   dict, tuple, object, closure or foreign pointer), freeing nothing, so it
   cannot reclaim an array of `ModuleSurfaceRoot` shells. The new entry also frees objects
   the session owns, and the session must drop them, as it does for
   `rt_array_free` since #15377. Option 2 keeps the batching and the verdict.

The file's own docstrings record promote changes there going red on other
lanes and at Stage 3 (C runtime), so either option needs that lane's
verification. **Expected gain: at most the measured ~416-423 MiB of main-heap
resident at `registry:done`/`parse:returned`. That is an upper bound:** the
what-if pooled every paused-born allocation of 512 B or less, not only these
carriers. It is also main-heap only, not net RSS (see above), and it needs
every carrier site covered.

**Fix B (runtime, not built).** The runtime could serve allocations of 512 B or
less, made while this thread's scope is paused, from a separate size-class pool. That
is the what-if above made real. It was not built because it is much larger than fix A:
- `track_transient_heap` runs after allocation, so the pool would need a
  `#[global_allocator]` that reads a const thread-local flag.
- Every free path (`free_transient_heap` / `dealloc_erased_transient` call
  `std::alloc::dealloc` directly, the foreign-untrack inbox frees from other
  threads, session end) would need address-range routing.
- The pool needs reuse and page release, and lockless cross-thread frees.
- It needs a C-runtime twin for Stage 3+.
- It works around ~390 K objects that should not outlive the promote.

**Residual: ~229-274 MiB pinned by promoted survivors.** These are
running-born objects reachable from the retained registry, promoted in place.
Returning their pages needs a moving promote. The current contract rules that
out: `rt_transient_heap_promote` returns `bool`, callers keep the original
pointer, and persistent containers may hold scope-born children with no write
barrier. A region per scope without moving does not help, because survivors
and garbage are interleaved inside the same scope allocations.

Not measured:
- What frees the 253 K small holes in the middle of the freeze (the holes the
  carriers fill).
- Fix A itself: no stage2 with it was built.
- Its time cost.
- This tip's numbers: the run is on `5af46195328`.

### Review follow-ups to #15422 (2026-12-08)

- The token interner records its dictionary's owner as the running scope's
  identity (`rt_transient_array_scope_identity_v1`, never reissued; 0 for a
  process-lived dictionary), not as a bool. With the bool, a lexer in a later
  scope kept the dictionary of an earlier scope that had already ended and
  freed it. A paused scope counts as 0: its allocations are process-lived.
  New example in `parse_scratch_scope_owner_spec.spl`, "never hands a later
  scope the dictionary of an earlier scope": with the bool comparison it FAILs
  (`expected 11 to equal 12`), with the identity it PASSes (5 of 5, seed
  `c51f041049ac5486`).
  **Corrected 2026-12-09:** owner 0 is not process-lived. With a live build
  session, an allocation made outside a running scope (none, or paused)
  belongs to the session and is freed at `rt_session_heap_end`. The owner is
  now the allocator's signed owner key; see "Interner owner follow-ups
  (2026-12-09)" below.
- `decl_pools_release_parse_scratch_v1`'s comment no longer claims more than it
  does: a nil pool gets a fresh `[]`, a native out-of-range read may return 0
  instead of failing, and `module_decl_slots` and the declaration environment
  mirror are not cleared.
- The gate selftest pins the 360 KiB/row high budget with the path-cap fix
  run (end +1,704 MiB, peak +2,759 MiB at 7,286 rows): FAIL at 360 (2,657
  MiB), PASS at 390 (2,870 MiB), so restoring 390 fails the selftest
  (checked). The fix fixture is the tighter run F4 (end +1,783 MiB).
- Native run of the interner change, same route, 35-character pin path:
  stage2 `9bc69429db3cfc9d` (`6c1f3b09299` + #15422 + this change; the
  release tip and `6da7310af59` do not build with seed `c688899df5f4d1b1`)
  against base `e01369285938728b` (`6c1f3b09299` + #15422). `parse:returned
  ok=true errors=0` in both; parse end +1521 against +1522 MiB, highest +2503
  against +2505 MiB. Gate PASS on both (1803 / 2657 MiB budgets).
  These native numbers are for stage2s built from `6c1f3b09299` plus the
  patches named, not for the release tip, and each figure is a single run.

## The 601 -> 864 MiB `loop:done` -> `registry:done` step is the checkout path, not a commit (2026-12-08)

The "At the release tip" runs (B3/B4 at `6c1f3b09299`, the runtime-owner
runs at `5af46195328`) measured the step from `surface:loop:done` to
`surface:registry:done` at 838-863 MiB, against 601-610 in the path-cap runs
on `099747a0c47`. The loop itself was the same (about +1097 MiB), and so was
the freeze peak (about +2755 MiB). Only the RSS left after the freeze scope ended
differed. Bisected on the same route (full CLI, MIR shard 0, seed
`c688899df5f4d1b1`, frozen archive `e652ad86afc9eebd`, cold caches,
`swap_kib=0`), the cause is the pin checkout path (five paths measured, not monotonic in length; see below):

| stage2 | built from | pin checkout (path length) | step MiB | parse end MiB |
|---|---|---|---|---|
| `ba0214c81a120eeb` | `099747a0c47` + path-cap fix | `simple-preg-pin-5af4` (35) | 611 | 1715 |
| `8f137a71fe0c75cc` | `e5a1695909d` | same | 609 | 1708 |
| `f7f6daf1bf2480b6` | `5af46195328` | same | 609 | 1714 |
| `4623a1b3cae562d3` (B3 itself) | `6c1f3b09299` | same | 614 | 1716 |
| `f7f6daf1bf2480b6` | `5af46195328` | `simple-parse-frontend-pin` (40) | **856** | **1950** |

Every pin was a detached worktree at `5af46195328` under `/home/yoon/dev/`.
The `f7f6daf1bf2480b6` short-path row ran with one untracked probe spec
(`test/02_integration/compiler/preg_tb_probe.spl`) in the pin, outside the
entry closure (rows stayed 7286); the other short-path rows ran on a clean pin. The good path-cap runs used `simple-parse-frag-pin` (36
characters). The bad runs used `simple-parse-runtime-pin` (39) and
`simple-parse-frontend-pin` (40). The same binary on the same tree moves 247
MiB, from 1714 to 1950 at parse end, when only the checkout path changes (35 to
40 characters). The B3 binary that read 863 reads 614 from the shorter
path. Variants of `5af46195328`'s `text_bytes.spl` change built and measured
before the control was run (reverted, probe stubbed, probe traced) all read
609-611. They are not evidence: the clean build reads the same.

Mechanism (not measured apart, inferred from "Registry freeze: what pins the
freed memory" above): every source path, and the SCV snapshot path built from
the checkout root, is a string in the surfaces and in the freeze's paused-born
promote carriers. A different root length moves many of these strings into
other malloc size classes, so the holes the freeze scope leaves are filled and
pinned differently, and the trim after the scope returns less.

Consequences:
- No commit between `099747a0c47` and `6c1f3b09299` regressed parse. The
  per-row budgets were not raised.
- An RSS figure for this gate depends on the checkout path, by about 250 MiB
  on the full CLI. A before/after pair is only comparable from the same path,
  and a record should state it. The 1956 -> 1759/1783 MiB pair in "Per-file
  parse scratch" used one pin path for both sides, so its delta stands. Its
  absolute values are the long-path ones.
- The path sensitivity itself is the pinned-hole problem of the freeze. Fix A
  there (free the promote carriers and wrappers) should shrink it. That is not
  done in this change.
- The effect is not monotonic in length. Stage2 `e01369285938728b`
  (`6c1f3b09299` + #15422) on the same tree: parse end +1522 MiB (step 675)
  from the 35-character pin and +1378 MiB (step 514) from a 52-character one
  (`simple-preg-pin-5af4-longer-path-probe`). The same change measured from a
  40-character pin read +1759 / +1783 (F3, F4). So one build swings about
  400 MiB at parse end with the checkout path alone. The 20 MiB margin of
  F4 under the end budget is a property of that path, not of the build.
  The `e01369285938728b` figures are single runs of a stage2 built from
  `6c1f3b09299` plus #15422, not of the release tip.

## Interner owner follow-ups (2026-12-09)

Fable post-merge review of #15422 / #15526.

- **Owner key.** The interner records its dictionary's owner as the
  allocator's signed owner key, `allocation_owner_key_v1()` (new scalar form
  of `allocation_owner_identity_v1()`: 0 process, +id transient scope, -id
  build session; ids never reissued). The scope identity with 0 for none or
  paused was wrong under a live build session: `track_transient_heap` gives
  every allocation outside a running scope to the session, which frees it at
  `rt_session_heap_end`, so an owner-0 dictionary could be reused after its
  session ended. An invalid key skips interning; reset records the current
  owner.
- **Check per lookup.** The owner check moved into `CoreLexer.char_slice`'s
  interned branch (`core_token_text_intern_claim_v1`), so direct
  `make_core_lexer` users (`core_reference_tokens_v1`, `outline_lexer`,
  `lexer.spl`, `run_commands`, `sprof`) can no longer insert into a freed
  table, and an owner change inside one lexer's life is caught.
  `core_token_text_intern_begin_source` and its `lex_init_with_path` call are
  deleted.
- **Scope ends.** `module_assembly.spl`'s own streaming scope end now calls
  `core_token_text_intern_reset()`. The other scope ends that do not reset
  (driver resolver scratch, alias ownership scratch, worker admitted-graph
  scope, cache-blob serialization) were not shown to run no lexer (only read,
  not traced by caller); the per-lookup check covers them regardless.
- Red/green: `test/01_unit/compiler/frontend/token_intern_owner_lifetime_spec.spl`
  (scope end, session end, reset under a session, same owner keeps its table,
  paused scope, session allocation window inside a scope) fails 6 of 6 on
  base `e29f4077340` (e.g. `expected 0 to equal -1`, `expected 10 to equal 4`)
  and passes 6 of 6 with the change (seed interpreter `c51f041049ac5486`).
  `parse_scratch_scope_owner_spec.spl` now uses real scopes instead of fake
  ids 7/11/12 (5 of 5).
- Byte identity. Base stage2 `07f901c6431300e9` (`e29f4077340`) and fix
  stage2 `a4db34879455f3eb` (same tree plus this change), both
  `--full-bootstrap --stop-after-stage2` from seed inputs of the same tree,
  aarch64. Each compiled the same pinned `e29f4077340` tree
  (`native-build --target aarch64-unknown-linux-gnu --backend llvm
  --runtime-bundle core-c-bootstrap --entry-closure --mode dynload
  src/app/test_runner_new/main.spl`, `SIMPLE_FILE_WORKERS=0`, 8 MIR shards,
  fresh cache at one path). 233 of 233 objects and the linked binary are
  byte-identical. The one SMF part differs in 2 bytes, trailer `platform` /
  `arch`, which also differ between two base runs:
  `smf_trailer_platform_arch_nondeterministic_2026-12-09.md`.
- Parse RSS, same binaries, one checkout
  (`/home/yoon/dev/simple-lexer-intern-base-20261209`, 48 characters), runs
  base, fix, fix, base, `swap_kib=0`:
  - `test_runner_new` (505 rows, gate PASS on all four): parse end growth
    base 114,096 / 114,436 KiB, fix 114,108 / 114,620 KiB; highest base
    220,880 / 220,988, fix 220,880 / 220,936. Parse wall time base 32.65 /
    33.05 s, fix 33.35 / 33.77 s (+2 %, the per-lookup owner call is the
    likely cost; not measured apart).
  - Full CLI: phase 2 not reached, so the parse-phase gate could not judge
    it. On the `e29f4077340` pin all four runs stop in phase 1 on the same
    parse error (`src/lib/gc_async_mut/ui/gui_content_renderer.spl:1384:25:
    expected ), got Ident`), base and fix alike. On a `5af46195328` pin (the
    record's tree, before that file changed; 51-character path
    `/home/yoon/dev/simple-lexer-intern-pin-5af46195328`) all four are
    OOM-killed by the 12 GB cgroup right after
    `phase1:load_sources:interface_index:done`, base and fix alike: the
    `SIMPLE_FILE_WORKERS=0` route keeps the whole program in one process.
    The cap was not raised.
  - Phase 1, full CLI. `e29f4077340` pin: peak base 847,472 / 847,548 KiB,
    fix 848,740 / 849,876 KiB. The ~2 MiB difference is a constant offset
    from the first phase line to file 4,346 of 4,347, not per-file growth,
    and it does not reproduce on the `5af46195328` pin:
    `interface_index:done` base 838,264 / 839,976 KiB, fix 839,856 /
    838,716 KiB.
  - Route: the default per-file worker pool could not run with these
    stage2s. `native-build --entry <file> ...` (and the positional form)
    failed in every worker child with `ERROR: file not found: --entry` /
    `--target` and `Core commands unavailable: generated CLI surface is
    stale`, base and fix alike, so all runs above used
    `SIMPLE_FILE_WORKERS=0`. Their figures are not comparable with this
    record's earlier per-file-route figures.
  - Seed interpreter, lexing an unchanged 165,680-token file 10 times
    (`core_reference_tokens_v1`): base 14.32 / 13.81 s, fix 14.24 / 13.87 s.
- `parse_phase_rss_budget.shs`: `--checkout <dir>` puts `[checkout path
  length <n>: <dir>]` on the PASS/FAIL line (`[... unrecorded]` and a NOTE
  without it); `--compare <base.log> <dir> <fix.log> <dir>` is an ERROR when
  the lengths differ. Budgets unchanged; selftest 43 fixtures.

## Fix A: promote carriers freed after the registry freeze (2026-12-09)

PR #15544 (merged at `540a580cf64`) added `rt_enum_box_free` (Rust + C) and
frees each module-surface promote carrier (enum shells, `FreshTexts` lists,
outer array) right after the one batched promote. As merged it saved nothing:
the free loop's `case _: ()` arm lowered to `rt_tuple_new(0)`, a new
session-owned object per freed shell
(`unit_match_arm_allocates_tuple_2026-12-09.md`). Follow-up: both arms yield a
bool; the loop's disassembly then has no allocator call.

Measured on full-CLI shard 0, seed `c688899df5f4d1b1`, one rebuilt
`libsimple_native_all.a` for both sides, stage2 from `6c1f3b09299` + #15422
(the seed cannot build the release tip: 3 frontend failures on base), entry
`src/app/cli/main.spl`, pin `5af46195328`. Counted runs, in order: B35, then
B40 F40 F35 B35 B40 F40 (one F35, two of each other cell). Every fix run used
the corrected-loop stage2 (`8e7c955a`); two earlier fix runs, at 35 and 40
characters, used the `case _: ()` stage2 (`6f58d003`) and are not in the
table. MiB, RSS / `[heap]` Rss at `parse:done`:

| checkout | base | fix | change |
|---|---|---|---|
| 35 chars | 1500 / 1447, 1512 / 1446 | 1438 / 1360 | -68 / -87 |
| 40 chars | 1650 / 1581, 1647 / 1578 | 1460 / 1383, 1453 / 1384 | -192 / -196 |

At `registry:done` the 40-char drop is the same (1587 -> 1390). The fix at 40
characters reads below base at 35. Freeze wall time unchanged (44-54 s both
sides). Saving is about half the ~420 MiB upper bound above.

Post-merge review follow-up (2026-12-09):

- The loop freed a `FreshTexts` list before its shell, then ignored a refused
  shell free. On the C runtime, with no session live and the scope paused,
  `rt_enum_new` interns the shell, so `rt_enum_box_free` refuses it (0) and
  the shell outlived a freed list. A later list at the recycled address got
  that shell back, which an open share window had already committed, so the
  new list was not walked. The loop now frees the shell first and frees the
  list only when the result is exactly 1 (the bootstrap weak stub returns 3).
  A live build session (production) and the Rust runtime (never interns) were
  not affected. Pinned by section 7 of
  `src/runtime/test/rt_enum_release_fresh_selfcheck.c` and the shape check in
  `module_surface_promote_carrier_free_spec.spl`.
- The spec now checks that every `FreshTexts(` constructor wraps a `[` list
  literal; a retained list tagged `FreshTexts` would be freed under its owner.
- The Rust `rt_enum_box_free` erases with `unregister_heap_ptr_checked_typed`
  (registration and header type checked under one shard lock).
- Open: the frozen seed archive
  (`src/compiler_rust/target/bootstrap/libsimple_native_all.a`, 2026-11-05)
  and the deployed seed lack `rt_enum_box_free`. A stage2 link against them
  fails, or with `SIMPLE_BOOTSTRAP=1` it gets a weak stub that returns 3 (no
  shell or list is freed). Remedy: rebuild the provider with
  `sh scripts/bootstrap/build-coherent-frozen-provider.shs <frozen-provider-dir>
  <derived-provider-dir> <cargo-target-dir>`, or redeploy the seed.

Byte identity, `native-build src/app/test_runner_new/main.spl` with the base
and fix stage2: all 534 cached artifacts (273 objects, 261 SMF parts) have
identical content hashes. Both runs stop at the final link on the same
pre-existing `rt_font_load_bytes` undefined symbol.

### Interner owner fast path (2026-12-09, after #15609)

- Seed JIT: `rt_allocation_owner_identity_v1` was missing from
  `runtime_symbols.rs` and `runtime_sffi.rs`, so every interned token on the
  seed left JIT through `[engine-demotion] reason=hybrid-interp-splice
  detail=rt_allocation_owner_identity_v1`. Registered next to
  `rt_transient_array_scope_identity_v1`. Same tree, two seeds (only those
  two lines differ): a 200k-call loop prints the demotion line on the base
  seed and not on the fix seed; lexing 165,680 tokens x10 through
  `core_reference_tokens_v1` the same (base 5.10 / 5.61 s, fix 4.85 /
  5.01 s, under a concurrent Stage 2 build).
- Hot path: `char_slice` now does one `allocation_owner_key_v1()` (which
  calls the extern directly; `allocation_owner_encoded_v1` is gone) and one
  compare against a tag, `key + 2^33`. The range check runs only on a
  mismatch, in `core_token_text_intern_claim_v1`, which always takes a fresh
  dictionary. Tag 0 means no owner: the initial value and what a zeroed
  global reads as, so the first lookup always claims instead of trusting
  the module-init `{}` as process-owned. The runtime read stays on every
  lookup: the hit path reads the table first, and module_assembly reaches
  scope externs directly, so a Simple-side generation counter would miss
  owner changes.
- Not freed: a replaced dictionary. A process-owned table dropped when a
  scope or session starts lexing (lexing while a scope is paused) is never
  reclaimed, one table per episode. There is no dictionary free in Simple
  to call (`rt_array_free` is arrays only); left as a known leak.
- Native parse time, `test_runner_new` on the `e29f4077340` pin (48-character
  path), gate PASS on all 14 runs. B = #15609 stage2 `a4db3487`, F = this
  fix `f205cb17`, P = before #15609 `07f901c6`; run order B F P F B P F B,
  then F B B F F B:
  - B: 34.27, 34.50, 33.65, 53.46, 40.66, 34.27 s (median 34.39)
  - F: 36.01, 33.71, 33.64, 36.08, 39.72, 35.11 s (median 35.56)
  - P: 34.72, 34.41 s
  - Host load average was ~20 on 20 cores from other sessions during the
    second batch (the 53 s and 40 s runs). The spread inside each side is
    larger than any difference between them, so neither the earlier +2 %
    nor a removal of it is shown. Filed:
    `lexer_intern_owner_parse_time_unresolved_2026-12-09.md`.
