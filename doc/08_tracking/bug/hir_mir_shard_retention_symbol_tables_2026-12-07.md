# MIR shard HIR retention: bodies halved, symbol tables remain (2026-12-07)

Status: PARTLY FIXED. Interface-only HIR residency is now the default in every
MIR shard worker. The per-module HIR slope roughly halves. It is still linear
in module count, so the 6 GB build-tree target is NOT reached; see
"What remains". The frontend floor before HIR fell from 6.4 GB to 4.0 GB at
parse end on the full CLI; see "Pre-HIR floor".

## Symptom

R10 run 6 (`compiler_cli_build` row, full CLI, 4,275 modules) ran HIR serially
in MIR shard 0. That child grew ~4 MB per HIR module and reached 20.8 GB at
1,828 modules. Every MIR shard child re-runs the frontend and holds the HIR of
every closure module. Bodies were included because
`SIMPLE_MIR_SHARD_INTERFACE_HIR` was opt-in and the row never set it.

## Measurement

Method:
- `SIMPLE_PHASE_RSS=1`, read from the `rss_kib` of `phase3:hir:file:start`.
- One process per `phase1:load_sources:seeded` line. Shard children run one at a
  time.
- Least-squares slope over the later half of each process's modules.

Route: the row env, `SIMPLE_MIR_SHARDING=1 SIMPLE_MIR_SHARD_COUNT=8
SIMPLE_FILE_WORKERS=1`, 12 GB cgroup, cold caches, cwd pinned at
`90be48998a8`. Seed `c688899df5f4d1b1`.

Binaries:
- base stage2 `319a8bba5961da1f` (release `90be48998a8`);
- fix stage2 `7c7efe774490ecec` (same tree plus this change).

### `src/app/test_runner_new/main.spl` (260 modules, 8 shard children)

| | arm off (base default) | arm on |
|---|---|---|
| shard 0 (cold lowering) | 2104 KiB/module | 1003 KiB/module |
| shards 1-7 (cache hits) | 2080-2086 | 1217-1226 |
| HIR end, shard 1 | 1233 MiB | 1055 MiB |
| per-child peak (MIR phase dominates) | 2470-5898 MiB | 2293-5830 MiB |
| wall time | 19:13 | 18:48 |
| 229 module objects, linked app, 4 libs | reference | byte-identical |

### Full CLI, `src/app/cli/_CliMain/main_and_help.spl` (4,275 modules), shard 0, stopped after ~1,100 HIR modules

| | arm off | arm on |
|---|---|---|
| HIR modules 500..end, slope | ~4 MB/module (R10 run 6, other binary; same-binary run not completed) | 2023 KiB/module |
| arm decision | n/a | `hir-residency armed` (no nogc-strict / aspect refusal on this closure) |

The full-CLI arm-on slope (2023 KiB/module) FAILs the 1600 KiB/module
`--phase-log` budget. The gate passes only on the 260-module closure.

Floor of the same child before HIR (arm on, base binary):
- `bulk:done` 1723 MiB;
- `owner_copy:done` 2747 MiB;
- `fingerprint:start` 3943 MiB;
- `parse:returned` 6531 MiB, after 21 min of parse.

So the child is above 6 GB before its first HIR module.

## Where the remaining slope goes (arm on)

Probe build, not committed. It logged per interface-only cache load:
- `rt_heap_registry_count` and `rt_heap_aux_live_bytes` deltas across the
  decode scope;
- RSS;
- symbol, scope and function counts of the projection.

On the 260-module closure:
- **Per load:** 2,177 retained heap objects, 131 KB of container buffers, and
  982 KiB of RSS on average. The average projection has 155 symbols,
  113 scopes and 20 functions.
- **What drives it:** retained objects track the symbol count (r=0.98, ~13.5
  objects per symbol). The interface projection empties ordinary function
  bodies, but it keeps the whole `SymbolTable`. Each symbol carries its name
  text, `HirType`, `Span` and optional boxes.
  - The 2026-11-14 encoded-field attribution in
    `doc/05_design/compiler/perf/hir_import_replica_residency_v1.md` breaks the
    table down: 33 % imported-symbol rows (per-importer replicas), 8 % symbol
    indexes, 7 % locals.
  - So the bulk is import replicas, not body locals.
- **Cold lowering costs the same:** ~1.0-1.2 MiB per module. In
  `lower_streaming_surface_source`, ~27 MiB of scratch per module is freed at
  scope end and ~1.2 MiB survives.

## Fix (this change)

`mir_shard_interface_hir_flag_v1`: in a MIR shard worker, an unset
`SIMPLE_MIR_SHARD_INTERFACE_HIR` now means on, and `=0` opts out.
- Non-shard processes decide only when the flag is set explicitly.
- The per-file `SIMPLE_FILE_WORKER_INTERFACE_HIR` arm is opt-in, but
  TLDR-import units already default on (`unit_tldr_imports_enabled_v1(true)`).
- Set-but-empty counts as unset, so it arms:
  `scripts/bootstrap/resume-stage3-from-admitted.sh` forwards
  `SIMPLE_MIR_SHARD_INTERFACE_HIR="${SIMPLE_MIR_SHARD_INTERFACE_HIR:-}"`, and its
  shard children arm unless the caller sets `=0`.
- Follow-up (Fable review): the arm also refuses `hir-cache-off` and
  `shard-queue-missing`, and the cold path drops bodies only after its cache
  store succeeded (else it keeps the full module and notes kind `full`).
- The weave-violation message now says `=0` instead of "unset".

Why it is safe to default:
- **Byte-identical output.** The arm-off and arm-on runs above produced the
  same 229 objects (same cache keys, same bytes), the same linked binary and
  the same 4 shared libraries. This closes the object-identity question that
  `doc/05_design/compiler/perf/mir_shard_hir_residency_v1.md` left open.
- **Arms on the full CLI closure.** No `nogc-strict-module` or
  `aspect-advice` refusal. This covers the HIR load only: the run stopped
  at ~1,100 of 4,275 HIR modules, so no claim-time body reload, post-HIR weave
  guard or object on the full CLI was exercised.

Gate: `test/05_perf/compiler/hir/hir_rss_slope_budget.shs --phase-log <log>`
(budget 1600 KiB/module, 8 selftest fixtures added).
- base: `FAIL — 8 process(es) checked, steepest HIR RSS slope 2104 KiB/module`
- arm on: `PASS — 8 process(es) checked, steepest HIR RSS slope 1226 KiB/module`
- fix binary `7c7efe774490ecec`, no env: `PASS — 8 process(es) checked, steepest HIR RSS slope 1229 KiB/module`. All 229 objects have identical contents; their cache keys differ only by compiler identity. The linked app and 4 libs are byte-identical to base. Wall time 17:55 vs 19:13.

## HIR loop scratch (follow-up, same day)

The retained HIR loop computes a cache key and a parser binding for every
module and asks `hir_cache_enabled` before every load. Those steps ran outside
any transient scope, so their scratch was never freed.

Probe build (not committed): `rt_heap_registry_count`,
`rt_heap_aux_live_bytes` and RSS logged at 10 (base) or 18 (fix) points per
module. Means over the
later 130 of 260 modules of MIR shard 1 (every load a cache hit),
`test_runner_new`:

| per module | base probe `66e6e0538b033f46` | fix probe `3c5854bb67a9777a` |
|---|---|---|
| parser binding (`hir_cache_parser_binding_v1`) | 178 objects, 28 KB buffers | 28 objects, 0.4 KB |
| cache key and loop head | 469 objects, 38 KB | 93 objects, 1.2 KB |
| cache load (decode scope; the base figure includes the unscoped `hir_cache_enabled`) | 2,568 objects, 162 KB | 2,358 objects, 138 KB |
| hit branch (`lowering.begin_module` is 92 objects of it) | 95 objects, 20 KB | 103 objects, 20 KB |
| everything else in the loop | 39 objects, 1.4 KB | 39 objects, 1.4 KB |
| **total, shard 1** | **3,349 objects, 249 KB** | **2,621 objects, 161 KB** |

Each probe point costs 2 objects itself (10 points in the base probe, 18 in
the fix probe); net of that the totals are 3,329 and 2,585 objects.

What the unscoped scratch was:
- `sosix_env_get_nullable` admits key and value through byte arrays. Per
  module: 2 reads for the header identity in the binding, 3 before every load
  (`hir_cache_enabled`), 8 in the key (`_hir_cache_env_switches`,
  `SIMPLE_HIR_CFG_SELECT`).
- `sha256_text` widens its input to a `[u8]`: 2 digests in the binding, 3-4 in
  the key, plus the concatenated pre-images.

Fix (`driver_hir_cache.spl`), leaves only, same value in every case:
- `hir_cache_sha256_scratch_v1(parts)`: join and digest in a scratch scope,
  promote the 64-character digest. Used by the key, the library-mode key, the
  strip digest and the parser binding.
- `sha256_text` is called once outside scratch before the first digesting
  scope (`_hir_cache_scratch_sha256_warm_up_v1`, also ahead of
  `_hir_cache_thir_source_digest`). Its pure-Simple fallback fills a
  process-wide round-constant table on first use; filled inside a scope, the
  table would be freed while its ready flag stays set. Added after review;
  the binaries measured below predate it.
- `hir_cache_env_scratch_v1` / `hir_cache_env_is_scratch_v1`: the read runs in
  scratch; the second keeps nothing.
- `_hir_cache_identity_scope` returns a non-empty frontend scope before the
  two environment reads `hir_cache_identity_scope_v1` would ignore.
- `_hir_cache_env_switches` builds its text in scratch after resolving
  `required_init_check_mode_v1` (a memoised reader) outside it.
- A helper falls back to the plain call when a scope is already active or
  refuses, so nothing changes inside the decode scope or a HIR shard
  transaction. The key function as a whole is not scoped: it writes
  `hir_source_text_hash_cache`.

Measured on `test_runner_new`, same route and env as above, source closure
pinned at `ef9d37bf43a`, seed `c688899df5f4d1b1`. Both stage2 binaries are
release `145b636bf83` with PR #15228 reversed, because a stage2 of the plain
tip never reaches a shard child
(`scv_incremental_admission_coordinator_rss_12gb_2026-12-07.md`):
- base `a818fdce54b2e630`;
- fix `ec272f04173dd488` (same tree plus this change).

| | base | fix |
|---|---|---|
| gate slope (later-half fit), shard 0 | 1063 KiB/module | 552 |
| gate slope, shards 1-7 | 1615-1642 | 709-745 |
| HIR phase growth, shard 0 / shards 1-7 | 421 / 382-383 MiB | 394 / 270-274 MiB |
| HIR end, shard 0 / shards 1-7 | 1043 / 967 MiB | 991 / 845-852 MiB |
| peak at HIR end, shard 0 / shards 1-7 | 1350 / 967 MiB | 1244 / 856-863 MiB |
| largest single process peak (`time -v`) | 5532 MiB | 5464 MiB |
| wall time | 17:55 | 17:50 |
| 229 objects, linked app, 4 libs | reference | byte-identical contents |

Gate, budget unchanged at 1600 KiB/module:
- base: `FAIL — 8 process(es) checked, steepest HIR RSS slope 1642 KiB/module (260 modules) > budget 1600 KiB/module`
- fix: `PASS — 8 process(es) checked, steepest HIR RSS slope 745 KiB/module (260 modules) <= budget 1600 KiB/module`

Reading the three numbers together:
- Retained objects per module (later half, probe builds): shard 0 (cold
  lowering) 3,863 -> 3,127 with container bytes 281 -> 194 KiB; shard 1
  (cache hits) 3,349 -> 2,621 with 243 -> 157 KiB. That is 19-22 % fewer
  objects.
- HIR phase growth falls 29 % in the cache-hit shards and 6 % in shard 0,
  where cold lowering dominates.
- The later-half slope falls 55 %, more than the objects or the growth. Why
  is not established. One reading: early modules leave freed decode scratch
  that later survivors now fill, where leaked scratch filled it before.
- `MALLOC_MMAP_THRESHOLD_=65536` on the base probe left HIR end unchanged
  (964 vs 964 MiB) and moved the later-half slope from 1636 to 1492
  KiB/module. So the slope is sensitive to allocator layout at equal growth;
  read it together with growth and HIR-end RSS.

Not fixed here:
- **Interface projections: 2,358 objects per module, 90 % of what is left.**
  This is item 1 below (symbol rows, scopes).
- `HirLowering.begin_module` allocates about 40 fresh empty containers per
  module, also on a cache hit that lowers nothing: 92 objects per module.
- The full CLI was not re-measured with this change.
- Both binaries above carry PR #15228 reversed and compile the `ef9d37bf43a`
  closure; nothing was measured on a stage2 of the plain release tip. The
  committed source differs from `ec272f04173dd488` by one comment.

## What remains above 6 GB

1. **Interface HIR is still linear.**
   - Measured slope: ~1.1 MiB per module on stdlib-sized modules and ~2.0 MiB
     on the full CLI, driven by symbol tables.
   - Next step: steps 2-4 of `hir_import_replica_residency_v1.md`. Stop
     holding per-importer replicas of imported symbol rows in interface-only
     modules; the declaring module's interface already holds those rows.
   - Prove it the same way, with byte-identical objects across all 8 shards.
   - A truly flat slope needs lazy interface loads, where MIR provider reads
     fetch a module's interface from the HIR cache on demand instead of
     holding every module.
2. **Claimed bodies stay resident.**
   - The claim-time reload (`hir_cache_reload_body_v1`) promotes the full
     module and is never freed: ~1/8 of the closure per shard.
   - Next step: release it after that module's MIR is produced.
3. **Frontend floor before HIR** on the full CLI: 6.4 GB at parse end, then
   4.0 GB (see "Pre-HIR floor" below), now 3.5 GB (3481 MiB) at release
   `92d3b9aa6b5`, which contains the parse fix.
   - parse: +2.7 GB, 19 min, when 4.0 GB was measured; now +2.1 GB.
     Attributed in `parse_phase_rss_growth_2026-12-07.md`: per-file loop
     1.5 GB, registry freeze 0.6 GB, input fact snapshots 0.7 GB (fixed).
     A 2687 MiB reading at an intermediate head was taken while the host
     swapped and is retracted there.
   - phase 1: +0.9 GB, of which the alias walk in shard 0 is 354 MiB.
4. **MIR phase peak.** On the 260-module closure, one shard child peaks at
   5.5 GB during MIR while its HIR end is 0.9-1.0 GB. That is not yet
   attributed.
5. **Alias walk in the first MIR shard child**: 354 MiB and 25 s. Shards 1-7
   now replay the first child's index (see below).

## Pre-HIR floor (follow-up, same day)

Release `ef9d37bf43a`, seed `c688899df5f4d1b1`, same route and env as above.
- base stage2 `177170526665e423`;
- fix stage2 `98c8e97cf4578c3b` (same tree plus this change). `parse:returned`
  was measured on `68e25ab903e4c3f6`, the same patch before two review fixes
  (digest table warm-up, scratch begin no longer panics); every other number
  was re-measured on the final binary.

### Attribution: full CLI (4,278 selected sources, 7,271 rows), MIR shard 0

RSS in MiB at each phase mark. The marks `visibility_evidence:done` and
`interface_index:done` are new; the base columns for them come from a base
build with only the marks added (`aad6f638c937af6e`).

| mark | base | fix | step, base -> fix |
|---|---|---|---|
| `load_sources:start` | 360 | 360 | |
| `seeded` (frozen read + digest check) | 1133 | 585 | +773 -> +225 |
| `bulk:done` (alias walk) | 1723 | 939 | +590 -> +354 |
| `owner_copy:done` | 2739 | 1036 | +1016 -> +97 |
| `visibility_evidence:done` | 2859 | 1118 | +119 -> +82 |
| `interface_index:done` | 3934 | 1285 | +1075 -> +167 |
| `parse:start` | 3943 | 1294 | +9 -> +9 |
| `parse:returned` | 6446 | 4012 | +2503 -> +2718 |

So the "+1.2 GB, unattributed" was the whole-inventory source interface index
(1,075 MiB) plus manifest evidence (119 MiB). Total source text is ~96 MiB over
the 7,271 rows, so none of these steps is source text held twice. They are
scratch that the no-GC runtime never frees outside a transient scope:

1. **Interface index, 1,075 MiB.** `native_interface_decls_v1` splits each body
   into lines, trims and re-joins them and digests every declaration. Fix: one
   scratch scope per source; only the fact (names, tokens, digests) is
   promoted.
2. **Whole-body SHA-256, ~580 MiB per pass.** `sha256_text` widens the text to
   a `[u8]` (about 9.6 retained KiB per source KiB). It ran once per source in
   the frozen-source check (`seeded`), again in the owner copy, and once more
   per declaration block in the index. Fix: `driver_scratch_sha256_text_v1`
   digests in scratch and promotes the 64-byte digest. The alias index stamp
   uses it too.
3. **SCV snapshot env read, 231 MiB in the owner copy.**
   `_driver_physical_source_key` re-reads `SIMPLE_SCV_SNAPSHOT_ROOT` on every
   call, also on a cache hit. `sosix_env_get_nullable` admits the key and the
   value as UTF-8 through byte arrays: ~31 KiB retained per call with this
   ~190-byte value, 7,271 calls. Fix: the read runs in scratch and keeps the
   text only when the root changed. The alias walk makes the same lookups,
   which is why it fell from 590 to 354 MiB.

The owner copy's own duplicate (owner texts beside the `SourceFile` bodies,
which are blanked later but never freed) is what remains of that step: under
100 MiB.

Probe evidence (probe builds, not committed): per-row RSS deltas inside the
owner copy summed to 579 MiB for the digest and 231 MiB for the physical key.
Every one of the 4,278 scoped facts was compared field by field against an
unscoped recomputation after the whole index was built
(`[tmp-fact-check] ok checked=4278`, probe stage2 `9ec06e46b885838b`).

### Alias walk shared between MIR shard children

`preclosed_alias_index_queue_v1` picks the HIR queue and falls back to
`SIMPLE_MIR_SHARD_QUEUE`. The first shard child publishes
`<mir-queue>/preclosed_alias.idx`; the others replay it. The coordinator does
not run phase 1, so it has no walk to hand over: shard 0 still walks.

On `test_runner_new` (8 children): 1 `index miss ... published=true`, then
7 `index hit ... resolutions=0`. `seeded -> bulk:done` in shards 1-7 fell from
34 MiB and 1.1-1.3 s to 2 MiB and about 50 ms.

### `src/app/test_runner_new/main.spl` (499 rows, 8 shard children), full build

| | base | fix |
|---|---|---|
| `parse:start`, shard 0 / shards 1-7 | 603 / 603 MiB | 461 / 421-423 MiB |
| `parse:returned`, shard 0 / shards 1-7 | 789 / 752 MiB | 585 / 570 MiB |
| HIR end, shard 0 / shard 1 | 1133 / 1052 MiB | 997 / 884 MiB |
| largest single process peak (`time -v`) | 5938 MiB | 5529 MiB |
| wall time | 17:44 | 16:50 |
| 229 objects, linked app, 4 libs | reference | byte-identical contents |

Both builds are cold (fresh cache directories). Warm-cache reuse was not run.

Gates (`test/05_perf/compiler/driver/`):
- `prehir_floor_rss_budget.shs` (new, 21 selftest fixtures). Budget per
  process: 96 MiB + 150 KiB per source row, between `load_sources:start` and
  `parse:start`. A process that never reaches `parse:start` FAILs when its
  phase-1 RSS is already over budget, also when it stops before
  `load_sources:done`. Phase lines carry no process id, so two
  different lines for one mark inside a process (interleaved children) are an
  ERROR.
  - full CLI: base `FAIL — 1 process(es) checked, pre-parse RSS growth 3582 MiB (7271 rows) > budget 1161 MiB`,
    fix `PASS — ... 933 MiB (7271 rows) <= budget 1161 MiB`;
  - `test_runner_new`: base `FAIL — 8 process(es) checked, pre-parse RSS growth 254 MiB (499 rows) > budget 169 MiB`,
    fix `PASS — ... 112 MiB (499 rows) <= budget 169 MiB`.
- `preclosed_alias_walk_rss_budget.shs`: default budget tightened from 1024 to
  512 MiB. Full CLI: base `FAIL — ... 589 MiB`, fix `PASS — ... 354 MiB`.

### Known side effects

- **The HIR slope gate now FAILs on the 260-module closure.**
  `hir_rss_slope_budget.shs --phase-log` (later-half fit, budget 1600
  KiB/module, unchanged):

  | | shard 0 | shards 1-7 | verdict |
  |---|---|---|---|
  | base | 985 | 1219-1248 | PASS |
  | fix | 1079 | 1613-1639 | FAIL |
  | fix, `SIMPLE_PRECLOSED_ALIAS_INDEX=0` | 1064 | 1597-1619 | FAIL |

  - RSS is lower at every module index. Shard 1 at modules 1 / 130 / 260:
    757 / 941 / 1052 MiB on base, 575 / 724 / 884 MiB with the fix.
  - The HIR phase as a whole grows a little more: 295 -> 309 MiB in shards
    1-7, 340 -> 391 MiB in shard 0.
  - The index-off control rules out the alias replay: every child walks there
    and the slope is the same.
  - **Retention per module did not change.** Probe builds (not committed)
    printed `rt_heap_registry_count` and `rt_heap_aux_live_bytes` on every
    phase line (base `46e95604f3e0e5dd`, fix `86c6bf5c51f332cd`):

    | HIR phase | base | fix |
    |---|---|---|
    | heap objects added, modules 1 -> 260, shard 0 / shard 1 | 976,600 / 818,897 | 976,600 / 818,897 |
    | later half, objects per module, shard 0 / shard 1 | 3852 / 3334 | 3852 / 3334 |
    | later half, container KiB per module, shard 0 / shard 1 | 281 / 243 | 281 / 243 |
    | heap objects at module 260, shard 0 / shard 1 | 3,628,358 / 3,476,554 | 3,279,010 / 3,005,779 |
    | container bytes at module 260, shard 0 / shard 1 | 329 / 314 MiB | 241 / 222 MiB |

    The fix holds 349,348 (shard 0) and 470,775 (shard 1) fewer objects at
    every module and adds exactly as many per module as base. Only the RSS
    layout moved: the same allocations reach fresh pages later in the phase.
    The slope gate measures RSS, so it stays red; its budget is unchanged.
- **Parse grows more on the full CLI**: +2503 MiB on base, +2718 MiB with
  the fix. Sampled once a second, the two curves cross several times and the
  difference appears in steps, not per file. Not attributed. Net at parse end
  is still -2434 MiB.
- Both parse runs add about 1 GB in their last ~100 s. That step is a lead
  for the parse floor.

### Leads, not fixed here

- `sosix_env_get_nullable` retains tens of KiB per call everywhere, not only
  in the physical-key lookup. A scratch scope inside the getter would cover
  every caller; it changes `src/lib`, which every tool reads as source.
- `sha256_text` has the same shape for every other caller.
- Manifest evidence: 82 MiB for 7,271 rows.

## Follow-up 2026-12-15: per-file unit arm is logged, default made explicit

The per-file unit interface-only arm
(`src/compiler/80.driver/driver_hir_pipeline_lowering.spl`) used to decide only
when a flag resolved non-empty AND keep-full rows were recorded
(`driver_source_parse_streaming.spl`, `file_worker_unit_keep_full_record_v1`).
Otherwise it stayed off with no line, so a unit could hold full HIR for its whole
closure (~2-3 MiB per closure module) and nothing said so.

Change:
- `file_worker_unit_interface_hir_default_v1(raw_flag, unit_active, unit_tldr_on)`
  names the default: `explicit` (env wins), `default-tldr-unit` (on, unchanged),
  `default-closure-walk` (off), `default-not-unit` (off).
- Every per-file unit child now prints `[file-worker] hir-residency
  armed|refused reason=<r> flag_source=<s> keep_full_rows=<n>`. A unit with no
  keep-full rows now prints `refused reason=no-targets` instead of nothing; it
  does not latch the arm (as before). A non-unit process (the parent, MIR shard
  children) decides only when a flag is set AND it recorded keep-full rows, as
  before, so a build-wide export of either flag prints no extra line there.
- The flag value is kept verbatim (`FileWorkerUnitIfaceDefaultV1{flag, source}`),
  so only an exact `1` arms; `1 ` (cmd.exe `set X=1 && ...`) refuses `flag-off`.
  Review fix (Fable, PR #17509): the first revision joined flag and source with
  a space and split it, which armed on `1 `.

Not changed: the closure-walk route (`SIMPLE_UNIT_TLDR_IMPORTS=0`) stays opt-in
(`SIMPLE_FILE_WORKER_INTERFACE_HIR=1`). Its selection rule and refusals are the
same as the TLDR route's. But no object byte-identity run exists for it; the
identity proof above covers the MIR shard arm only. Enabling it by default needs
a rebuilt compiler and an arm-off/arm-on unit build with identical objects.

Checks (Windows, seed `bin/simple.exe`):
- `hir_rss_slope_budget.shs --selftest`: `selftest PASS — 17 fixture(s)`, exit 0.
- `test/01_unit/compiler/driver/mir_shard_hir_residency_spec.spl` (one new `it`):
  not executed. The seed exits 1 before running any example, for reasons in
  untouched files. Under `test`, it hits an unknown decorator
  `@representation_boundary` in `test_runner_client.spl`. Under `run`, it hits a
  parse error in `20.hir/hir_lowering/required_field_init_v1.spl:135`.
  Peak 229-248 MiB.
