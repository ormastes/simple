# Parse phase adds 2.7 GB to a frontend child on the full CLI (2026-12-07)

Status: OPEN, partly fixed. The input fact snapshots no longer keep their
scratch (669 -> 37 MiB on the full CLI). The per-file loop and the registry
freeze still add about 2.1 GB; most of that is not live heap. See "What
remains". Target: parse end growth within 96 MiB + 220 KiB per source row
(1660 MiB on the full CLI; measured 2140). The gate budgets (300 and 440
KiB/row) are a ratchet above that target and may only go down.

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
end value at `phase2:parse:returned` (96 MiB + 300 KiB per source row) and
the highest RSS of any phase-2 line up to it (96 MiB + 440 KiB per row; the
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
