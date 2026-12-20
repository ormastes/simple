# compiler_cli_build matrix row: 263 full-frontend unit passes for one build, never fits any budget (2026-11-28)

- **Status:** root cause identified; mitigation shipped (adaptive unit batch cap
  16 -> 64); structural fix still open (shared/warm frontend across unit
  children — see "Options" below and
  `file_worker_batch_setup_dominates_self_build_2026-11-24.md`). Coordinator
  linear RSS leak (~2 GB/h while waiting): ~89 % of it removed 2026-12-05, see the last
  section.
- **Area:** stage2/stage3 compiler-test matrix row `compiler_cli_build`;
  pure-Simple `native-build` per-file unit lane (`SIMPLE_FILE_WORKERS=1`,
  the default route).
- **Symptom:** the row has never completed within budget in any bootstrap
  lane: v6 ~18 h, v7c TIMEOUT at 6 h, v7i TIMEOUT at 12 h
  (`task=compiler_cli_build|result=TIMEOUT|status=124|elapsed_seconds=43205|max_rss_kib=2158716`;
  the low max_rss is the row wrapper — unit children do the work).

## Verdict up front

Not a cache-invalidation defect and not a retry loop. Every repeated
full-unit pass is one **per-file unit child process** doing its designed
job: the default per-file lane builds the full CLI as ~263 sequential
child processes, each of which re-runs the *entire* frontend over the
7,192-file / 4,207-module unit and then lowers **16 modules**. ~90-95% of
every child is setup. The HIR cache works (hits climb across children and
are never invalidated); the cost the cache cannot remove is the per-child
whole-inventory walk itself.

## Measured evidence

Logs: `build/bootstrap/pinned-src/pinned-<id>/.simple/storage/build/bootstrap/stage2-compiler-tests/aarch64-unknown-linux-gnu/verification/logs/compiler_cli_build.log`
(one per lane, 82-100 MB each; counted with grep, never read whole).

Across all five preserved lanes (aarch64-unknown-linux-gnu):

| pinned src | unit children started | `[mir-shard] done` | modules lowered (sum claimed) | unit total | workers | batch |
|---|---|---|---|---|---|---|
| e803fa9762cd | 61 | 56 | 911 | 4,159 | 2 | 16 |
| 06ba866385d5 | 52 | 51 | 836 | 4,163 | 1 | 16 |
| 3dd00937c329 | 56 | 53 | 857 | 4,203 | 2 | 16 |
| 967f9178950e | 62 | 58 | 941 | 4,204 | 2 | 16 |
| f43f68c218ef (v7i, 12 h) | 63 | 61 | 989 | 4,207 | 2 | 16 |

Every lane dies at 20-24% of the modules. v7i rate: 61 finished children
in 43,205 s -> 4,207 modules / 16 per child = **263 children needed** ->
projection **~52 h** against a 12 h budget.

Per-child budget (v7i log, child elapsed_ms stamps; two workers interleave
one log, so stamps are per-process and were attributed per child):

- `phase=load_sources` re-reads **all 7,192 files, every child**:
  98-133 s (63/63 children, `cached=0` — source loading has no cache).
- `phase=hir` iterates **all 4,207 module rows, every child**
  (`unit_kind=modules total=4207`): 150-470+ s. HIR cache hits climb
  across children (cached=99 at child ~3 -> 1,400+ late in the lane) yet
  per-child HIR time does not drop — the walk, TLDR fallback parses and
  cache decode dominate, matching the cost model in
  `file_worker_batch_setup_dominates_self_build_2026-11-24.md`.
- TLDR fallbacks per child: ~180 modules re-parsed from source
  (lane totals: 11,388 `no-summary-surface`, 5,860 `multiline-string`,
  2,809 `no-sidecar`, 2,343 `class-without-interface-hir` fallback
  events). One recurring per-child summary-parse failure:
  `compiler/hir/hir_lowering/_Items/module_tldr_registration.spl line
  13:8: expected ), got Ident ...` in all 63 children (276 log lines) —
  cosmetic here (falls back to source load) but it is a TLDR-parser
  grammar gap worth its own look.
- Useful work per child: MIR lowering + codegen of 16 modules ≈ 30-60 s
  (`native_staged batch-1/batch-2`, `[codegen] 7/7 elapsed_s=13..19`).
- Child total: ~400-900 s (first child 801 s: 123 s load + 650 s
  parse/HIR + 28 s codegen). **~90-95% setup**, confirming the
  2026-11-24 doc's 95% figure at 2.6x the closure size.

## Mechanism (why the row does this)

1. The row runs `native-build --entry src/app/cli/_CliMain/main_and_help.spl
   --source src/{compiler,app,lib,os,plugins,compositions/...} --threads N`
   under `SIMPLE_BOOTSTRAP_STAGE3=1 SIMPLE_MIR_SHARDING=1`
   (`bootstrap-phase-verification.shs:1086-1132`). Route markers:
   `[stage3-route] per-file worker pool + per-module link`
   (`bootstrap_main.spl:690`).
2. The per-file pool is the **default build mode** (user build policy
   2026-11-04/05, `NATIVE_PER_FILE_PIPELINE_DEFAULT_V1 = "1"`,
   `native_file_worker_v1.spl:61`). Worker count is memory-clamped to 2
   here (`[file-worker] workers=2`; script requests
   `build_threads(4)/2` per tool row because compiler_cli_build and
   test_runner_build run concurrently,
   `bootstrap-phase-verification.shs:2692`).
3. Each worker loops `NativeFileUnitProcessInvokerV1.run_unit`
   (`native_build_main.spl:3668`): spawn ONE child per batch; the child
   picks its batch deps-first (`[file-worker] unit picked=16`,
   `driver_source_parse_streaming.spl:228`), builds HIR, lowers MIR,
   emits objects, seals the ledger, exits.
4. Batch size: `SIMPLE_FILE_WORKER_BATCH` is unset in the row, so the
   adaptive plan applies: `closure/(workers*4)` = 4207/8 = 525, **clamped
   to `NATIVE_FILE_WORKER_ADAPTIVE_BATCH_MAX_V1 = 16`**
   (`native_file_worker_v1.spl:272,283-290`). The "/4 rounds per worker"
   formula exists precisely to amortize per-child setup; the 16 clamp
   (written when per-child setup was believed cheap, "safely under
   3 GiB") destroys that amortization for any closure over 128 modules:
   263 children x ~450-550 s fixed setup each.
5. Nothing is shared between children: the `+fork-m<N>` owner suffix is
   only a name — no fork from a warm parent, so phase 1 (load_sources of
   7,192 files), the whole-inventory HIR walk, and the TLDR fallback
   parses repeat in full every time (root causes 1-3 in the 2026-11-24
   doc, unchanged).

So: by design, with a design parameter (16) that is pathological for the
largest unit in the repo. 63 children x ~485 s mean / 2 workers is
exactly the observed 12 h; 263 children is the projected ~52 h.

## Fix shipped with this record

`NATIVE_FILE_WORKER_ADAPTIVE_BATCH_MAX_V1`: 16 -> 64
(`src/compiler/80.driver/driver_build/native_file_worker_v1.spl`), spec
expectations updated
(`test/01_unit/app/cli/build_parallel_perf_mem_regression_spec.spl`).
The low-memory host cap (<= 24 GiB -> batch 4) is unchanged, as is the
explicit `SIMPLE_FILE_WORKER_BATCH` override.

Why 64 is defensible without a fresh measurement:

- Batch granularity is dropped from the native cache environment
  identity, so this changes scheduling only, not objects.
- Per-unit RSS is driven by the import-closure HIR decode, not the batch:
  the 2026-11-24 doc measured 6.6 GB at closure 462 and ~10 GB on late
  `compiler.mir` units at batch **8**; P4-v8 measured batch-32 units at
  7.8-9.6 GiB peak on a 24 GiB host (`p4_unit_whole_inventory_interface_
  index_2026-11-25.md`). The batch adds only the MIR/object residency of
  48 extra modules; sibling lanes already run 200
  (`NATIVE_MIR_FORK_BATCH_DEFAULT_V1`) to 263 (old shard claim cap
  ceil(4207/16)) modules per lowering process.
- The row's RSS watchdog stays authoritative and fails closed.

Expected effect (cost model, not measurement): 263 -> 66 children;
per child ~450-550 s fixed + ~64 x 2-3 s ≈ 620-750 s; 66 x ~685 s /
2 workers ≈ **6.3 h** — fits the 12 h row budget with margin, borderline
for a 6 h budget. Residual risk: unmeasured child RSS at batch 64 on the
aarch64 lane host; if the guard trips, set `SIMPLE_FILE_WORKER_BATCH=32`
for the tool rows (fits the P4-v8 measured envelope, ~10 h projected) —
that knob exists and needs no code change.

## Options still open (structural, ranked as in the 2026-11-24 doc)

1. Prove the PM3/TLDR route end-to-end and remove the remaining
   whole-closure HIR decode (options 1-2 there): attacks the ~450 s
   per-child fixed cost itself; needed to get the row comfortably under
   6 h and to stop paying 263x load_sources.
2. Warm parent, fork per round (option 4 there): phase 1 once per
   worker, ~44-133 s saved per child.
3. More workers for the tool rows: the host had 63 GiB free with a 39 GiB
   effective tree budget; `--threads` 2 per row is a script split, not a
   host limit.

## Verification status

- Log analysis only: counts and timings above are grep/awk measurements
  over the five preserved lane logs; no bootstrap lane was run for this
  record (a lane was live on the host).
- The constant change is covered by the updated unit spec; no full
  native-build was run (forbidden while the lane is active). The next
  bootstrap lane is the end-to-end check: success = `compiler_cli_build`
  PASS inside its timeout with ~66 unit children in the row log.

## Update 2026-12-04: why each child re-parses its import closure

The repeated "full pass" per child is mostly the **TLDR fallback**: a unit
child parses from source every import whose summary yields no surface, and
`fallbacks` tracks the closure size (v-f3cf lane: 686 of 693, 740 of 750).
Load + parse + HIR averaged 110 + 149 + 143 s per child against 89 s of
MIR + codegen (179 children, batch 16).

Gates that reject a summary, weighted by fallback events (today's R9
`test_runner_build`, 77 failing modules):

| gate | modules | note |
|---|---|---|
| non-extern `fn` without `->` | 52 | by design: untyped returns are inferred from the body (`declaration_lowering.spl` ~411), which a summary does not carry |
| summary unreadable (byte/char count mix) | 9 | **fixed here** |
| `fallback|` rows (unsupported/conditional/reexport) | 11 | by design |
| extern-only `fn` without `->` | 5 | safe to admit (bodyless extern = Unit, `module_callable_types.spl` ~623); not changed here |

**Fixed defect:** `module_tldr_sections_render_v1` wrote each record count as
`body.len()` (code points) while `module_tldr_sections_parse_v1` slices by
byte offset, and `tldr_summary_parse_v1` compared byte `consumed` with
`body.len()`. Any summary or companion whose rendered body had non-ASCII text
never parsed: `tldr_summary_ensure_v1` re-produced it on every call, returned
nil, and every unit child fell back to parsing that module's source (e.g.
`compiler.hir.hir_definitions`, imported by most compiler modules: 97 of 179
children in the v-f3cf lane). Measured on today's R9 cache: 55 of 1,140
`full-cli` and 11 of 251 `test-runner` summaries fail the byte parse. Counts
are now byte widths (companion files shared the bug and are fixed too); seed
probe (`bin/local/simple` sha256 1d9d1ae141b9cf55, `scratchpad/probe/ensure_probe.spl`)
on `hir_definitions`: 0/5 -> 5/5 summaries
read back, 99 -> 20 ms for 5 warm `ensure` calls.

Expected row effect: small (about 7% of no-summary fallback events in both
lanes measured). The ranked next levers are the untyped-`fn` gate (needs a
summary-side return contract, a design change), admitting extern-only
no-arrow summaries, and a warm parent per worker (load_sources once).

## Update 2026-12-04 (later): load_sources is already shared; MIR regressed

**Extern-only no-arrow summaries are admitted** (PR #14214): a sig starting
with `extern fn ` or `pub extern fn ` without `->` no longer refuses the
summary (bodyless extern = Unit). 10 R9 `full-cli` summaries were blocked only
by such rows. Non-extern untyped fns are still refused (owner call, unchanged).

**The "re-load all sources per child" premise is stale.** `a0f12d15c9c`
(`perf(driver): share the preclosed alias walk across unit children`,
`driver_preclosed_alias_index_v1.spl`) already persists the alias walk; every
child after the first logs `[preclosed-alias] index hit rows=4375`. Measured
`phase=load_sources` per child (grep over row logs):

| lane | alias index hits | children | mean | median |
|---|---|---|---|---|
| pinned-f43f68c218ef (11-27) | 0 | 63 | 114 s | 110 s |
| pinned-7e773bd04faf (11-29) | 0 | 53 | 101 s | 100 s |
| pinned-f3cf72db4299 (11-29) | 0 | 179 | 110 s | 101 s |
| R9 (12-04, batch 64) | 7 of 8 | 8 | 12-14 s warm (64 s cold first) | |

A warm parent or persisted source index would now save at most ~12 s x ~66
children ~= 13 min, so it was not built (byte-identity risk for no gain).

**Where an R9 child goes now** (batch 64, 1 worker, children 5-8):
load 12-14 s, parse/TLDR fallback 90 s, HIR ~100 s, MIR + codegen ~520 s;
child total ~720 s. The HIR cache works: after child 4, children lower only
7-18 modules (`[hir-shard] done lowered=14 claimed=64`, `hits=531..575`).
The dominant term is **per-module MIR lowering**: 196 `[mir-slow]` events
(>= 2 s) over 232 modules in children 5-8 (snapshot at child 8 start; child 8
later added more), median 7.8 s, p10 6.5 s, sum 1,644 s; codegen of an
8-module batch is only 3-6 s. Per child there is also ~25 s of
`mir_setup:enum_inventory` (twice the `load_sources` residual).

**This looks like a MIR regression since November, not a design floor.**
In the November lanes 10-19% of lowered modules crossed the 2 s
`[mir-slow]` threshold (f43f68c218ef, batch 16: 96 slow of ~976, median
2.65 s; f3cf72db4299, batch 16: ~16%, median 2.70 s; 7e773bd04faf, batch 64
like R9: 641 slow, ~19%, median 3.29 s); in R9 84% do, median 7.8 s. On the
modules that are slow in both, R9 is ~2x slower: 71 shared modules 596 s vs
309 s (f3cf72db4299), 44 shared 415 s vs 195 s (f43f68c218ef), 40 shared
398 s vs 171 s (7e773bd04faf, same batch size, 2.3x). The host load was 5-7
on 20 cores, so not contention. Unknowns: R9 runs the row with
`--backend=llvm --low-memory`; the November command line was not recovered
from the logs, and the compiler under test differs (R9 pins 53a2456158e8).
Next step: bisect `lower_module_transient_scoped` cost between the Nov pins
and 53a2456158e8 on one module (e.g. `compiler.frontend.core.error`, 6.3 s in
R9), seed-side, before any structural change.

**Worker degradation.** The row runs 1 serial worker:
`pool admits 0 worker(s) under the tree headroom (hir_workers=0
mir_workers=2); raw free memory covers one worker + coordinator`
(`native_build_main.spl:2450`, policy `file_worker_pool_refusal.spl:517`).
Warm children report ~9.5 GiB (`[mir] rss_mib=9537`), but child 1 peaked at
16.3 GiB and November children reached 18-19 GiB, against the row's tree
watchdog cap `--max-rss-kib=25158508` (24 GiB). Two workers at those peaks
would exceed the cap, so the serial degradation is justified as configured;
raising it needs a larger cap or lower per-child peak, not a policy flip.

**Projection** (R9 inventory 4,269 modules / 64 = ~67 children, 1 worker):
measured children so far run 640-950 s (child 8: ~950 s), so the row needs
**~12-17.5 h**, still a lower bound (late `compiler.mir` units are heavier,
2026-11-24 doc). R9's row timeout is **72,000 s (20 h)**
(`run-process-group-timeout.shs ... 72000`): it should fit, with little
margin at the upper end. Restoring November MIR speed (~2x) would take
~250-450 s off each child (~5-8 h off the row at 1 worker).

**Unrelated finding:** `module_surface_from_tldr_spec.spl` case
`treats cfg-attributed declarations exactly like the source surface` fails on
the seed (sha256 1d9d1ae141b9cf55) before and after #14214: summary-built
surfaces order `callable_names` by name (`[helper, scale]`), source-built ones
by position (`[scale, helper]`). Semantic hashes and digests agree, so the
order is not part of the identity, but the spec asserts it.

## 2026-12-04: R9 per-module MIR cost not reproduced; environmental cause suspected

R9's `compiler_cli_build` row lowered child-5+ modules in 6-20 s each, and its
campaign died at `rss-cap-exceeded cap_kib=25158508 peak_kib=30932884`. This
probe asked two questions: is there a fixed-cost regression in MIR lowering
between 7e773bd04faf and aa8d60bc6de8, and does it explain the memory growth?

Method: the R9 frontend binary itself, sha256 `a044af0f55459bfb...`, run on
R9's source at 53a2456158e8 from a read-only worktree. The row was driven the
same way as R9's (`main_and_help.spl` unit children, file workers, a 24G
scope). `SIMPLE_MIR_SECTION_PROFILE_FILE` was rotated per child. The probe
was then repeated with R9's inert knobs: tree budget 25158508, HIR/parse
worker KB, `FAIL_FAST=0`, `STAGE4=0`, ABI policy, CC and target.

- **Setup is reproduced exactly.** Each child loaded the same HIR closure as
  R9 (218/349/368/852/881). `mir_setup:enum_inventory` took 5.0/6.9/7.8/24.2/
  20.5 s in the probe against 5.0/7.2/9.5/21.6/25.0 s in R9.
- **Per-module MIR is not.** In child 5 the same modules took 4-14x less
  time in the probe:

  | module | R9 `[mir-slow]` (ms) | probe, profiled (ms) | probe, inert knobs (ms) |
  |---|---|---|---|
  | `unit_literal_check` | 7006 | 516 | 476 |
  | `unsigned_integer_literals` | 6972 | 486 | 476 |
  | `match_type_pattern` | 7007 | 654 | 474 |
  | `primary_expr` | 9802 | 2392 | 1686 |

  Across the 55 modules from all R9 children that R9 took 6 s or more on (and the probe profiled), R9 adds a nearly
  constant 6.6 s per module. The inert knobs did not reproduce it: child 5 in
  that run produced 2 `[mir-slow]` lines of 6 s or more; R9 child 5 had 58 `[mir-slow]` lines (>= 2 s), none under 6 s.
- **The R9 per-child pattern is not a function of the code.**
  - Child 9 (986 HIR modules) had only 8 slow modules, mean 3.0 s.
  - Child 14 (1347 HIR modules) had only 4.
  - Children 10-13 and 15 averaged 17-20 s per `[mir-slow]` module (`[mir-slow]` = 2 s or more).

  The slowdown does not track closure size and only loosely tracks run time (children 9 and 14 are exceptions). The host was swapping
  (15 GB swap, 6 GB used, `pswpout` 7.8e8). A concurrent 27 GB `native-build`
  lane was also running. Memory pressure, meaning swap and major faults, is
  the leading suspect but is unverified, because R9 is no longer live and
  its `/proc` could not be sampled.
- **Memory growth is closure size, not accumulation.**
  - Within a child, live heap stays flat at about 1.25-1.64 GB in the probe's
    profile.
  - Child RSS follows the HIR closure: R9's `rss_mib` was 9.7 GB at 881
    modules and 12.9 GB at 1486.
  - The 30.9 GB campaign peak is consistent with two concurrent compiler jobs
    (`compiler_jobs=2`) plus the coordinator (coordinator RSS not measured), not state carried from
    child to child.
- **A real but secondary cost.** `s3_promote_owner` grows within a child, from
  about 0.3 to 1.2 s on an 852-module closure. It is not the row's culprit and
  was not changed here.

No MIR code change is warranted by this evidence; no window commit is named.
Next check: sample a live slow child's `/proc/<pid>/stat` (utime vs stime,
majflt) and the host's swap/PSI while the row runs.

## 2026-12-05: the coordinator DOES carry state — it leaks while it waits

The "not state carried from child to child" line above (PR #14246) holds for
the unit children; it is wrong for the coordinator. R9 run3 sampled every
process of the row once a minute (`ps` RSS, 60 s):

- The long-lived coordinator `compiler.snapshot native-build --entry ...`
  (Stage 2 sha `a044af0f5545`, pid 3467755, 5 h) grew **linearly**: 0.5 ->
  1.6 -> 2.6 -> 3.8 -> 4.9 -> 6.4 -> 7.4 -> 8.6 -> 9.6 -> 11.8 -> 12.6 GB at
  30-minute steps. Minute-to-minute the growth is 34,120 KB per sample with
  almost no jitter (~570 KB/s, ~2.05 GB/h) — per second of waiting, not per
  child. Its only direct child is one long-lived `--file-worker` (~0.2-0.3 GB);
  the 22 sampled unit children hang off that worker.
- CPU 0.6-0.8 % (utime+stime ~1,500 ticks / 30 min): the coordinator is only
  polling `run_ledger_shards`' slot pool.
- Ten net steps of +0.1-0.8 GB (sum ~2.9 GB) sit on top of the linear term,
  each followed by flat samples; two coincide with a unit-child start, the
  rest do not, and they grow with run time (0.30, 0.40, 0.56, 0.80 GB). Not
  attributed; the shape fits a doubling table of immortal allocations
  (`rt_core_register_scoped_immortal`), which stops growing with the leak.

### Root cause

Nothing a natively compiled Simple process allocates outside a transient
scope is reclaimed. The slot pool's loop allocates on every poll round:

| what (per call) | where | native bytes leaked | rate |
|---|---|---|---|
| live host probe: `host_limits_cache_reset_v1` + `host_limit_i64` (re-read and re-parse of `config/host/host_config.sdn` + host + user docs), `host_capacity_probe_v1` (`/proc` + cgroup reads), `host_commit_avail_kib`, `/proc/<pid>/status` of each worker | `run_ledger_shards`, once per `SHARD_POOL_HEADROOM_PROBE_MS` (1 s, cede456debf) | **476,041 B / probe** | ~476 KB/s |
| fresh `ready_flags` / `ready_codes` / `ready_deadlines` arrays | every ~10 ms round | 335 B / round | ~30 KB/s |

Measured with a natively compiled harness built by the same Stage 2 compiler
(`a044af0f5545`, harness sha `b2a7032aa65c`), 2,000 probes / 20,000 rounds
against one live child. 476 KB/s + ~90 rounds/s x 335 B ≈ 506 KB/s
reconstructs ~89 % of the observed 570 KB/s. Component split (same harness
family): host-limits lookup with cache reset 190 KB, capacity probe 251 KB,
commit headroom 20 KB, one `/proc/<pid>/status` read 19 KB.

### Fix

- `shard_pool_live_probe_v1` (`src/app/cli/shard_pool_live_probe_v1.spl`)
  returns the probe's scalars; `run_ledger_shards` runs it, plus the worker
  `/proc/<pid>/status` peak, inside a transient scope and copies the scalars
  out before `transient_scope_end` reclaims everything. The probe writes no
  global: host limits come from the new `host_limit_i64_fresh_v1`, which reads
  the documents fresh (same answer as reset + lookup) without writing the
  `host_limits` document cache — a cached text written inside the scope would
  dangle after it. The scope is not opened under the `hir-shard` label (that
  pool ticks in-process HIR owners and the scope owner is process-global). If
  the scope cannot be opened or closed, the probe still runs and the pool
  prints one `live host probe ran without a transient scope` line — look for
  it in the next row log; its absence is the in-situ proof the scope engaged.
- The `ready_*` arrays live across rounds and are reset in place; they are
  rebuilt only when the live-slot count changes.

| harness mode | before | after |
|---|---|---|
| live probe | 476,041 B / probe | 118 B / probe (the `live_private` footprint array) |
| poll round | 335 B / round | 0 B / round |

This removes the measured ~89 % of the linear term. The remaining ~64 KB/s
(~230 MB/h) of the linear term and the step term (~0.6 GB/h in run3) are not
attributed, so "flat" is not claimed. With `SIMPLE_HOST_MAX_THREADS=1000000`
pinned, both probe modes accumulate the same 2,001 x 1,000,000 over 2,001
probes, i.e. the fresh lookup answers correctly across 2,000 scope cycles; the
round harness returns the identical accumulator in both modes. End-to-end
proof (coordinator RSS across a real row, identical objects) needs a
redeployed Stage 2 compiler and was not run here.

Spec: `test/01_unit/app/cli/shard_pool_live_probe_spec.spl` (fresh lookup ==
cached lookup, probe fields, scope pairing) — red before (unresolved
imports), green after (6/6).

### Residual after the probe fix (2026-12-05, second pass)

A second native harness (same Stage 2 `a044af0f5545`, harness sha
`6c2f517a4548`) runs the post-fix slot-pool round body for 120 s against one
live child: the scoped probe every 1 s, the estimate/window arithmetic, the
`ready_*` reset, a 10 ms `process_wait`. With a child whose peak stays flat it
grows 52 KB in 120 s (~0.4 KB/s): the round body and the scoped probe are
clean. The remaining sites, each measured on its own (200,000 or 2,000 calls):

| what (per call) | where | native bytes leaked |
|---|---|---|
| `native_build_peak_record_write_v1` (read old record, format path + value, atomic write) | every probe while the child's VmHWM keeps rising, any label except `hir-shard` | **19,449 B / write** |
| `shard_pool_admitted_peer_count_v1` + `env_set("SIMPLE_NATIVE_FILE_WORKERS", "{n}")` | every ~10 ms round, `mir-shard` only | 170 B / round (116 B is the count array) |
| `shard_commit_live_footprint_v1` (fresh `live_private`) | every probe | 116 B / probe |
| est/window/cap arithmetic, `time_now_monotonic_ms`, `process_wait` (10 ms) | every round | 0 |

A worker's VmHWM rises by some KiB on most probes while it grows, so the peak
record was rewritten about once a second: ~19 KB/s on the `file-worker`
coordinator. On a `mir-shard` pool the peer recount adds ~17 KB/s more.

Fix (`run_ledger_shards`): the peak record write runs inside its own transient
scope (only the bool crosses the end; not under `hir-shard`, same rule as the
probe); the peer count is recomputed and the variable re-exported only when
`dynamic_window`, the admit headroom or the estimate changes, and `env_set`
runs only when the count changes; `live_private` is refilled in place from
the new `shard_commit_live_per_worker_kib_v1` when its length matches.

| harness loop, 120 s, child peak rising | before | after |
|---|---|---|
| `file-worker` shape | 18.1 KB/s (2,524 -> 4,696 KiB) | 0.3 KB/s (2,504 -> 2,540) |
| `mir-shard` shape | 37.0 KB/s (2,608 -> 7,048 KiB) | 0.4 KB/s (2,568 -> 2,616) |

The peak record file reads back the same value with and without the scope
(1119 in both runs). Spec: `shard_commit_admission_spec.spl` gains two
examples for `shard_commit_live_per_worker_kib_v1` — red before (2 of 17
failed, missing function), green after (17/17); `shard_pool_live_probe_spec`
6/6, `native_build_worker_launch_guard_spec` 3/3.

Not attributed, stated rather than closed: of the ~64 KB/s the first pass left
over, ~19 KB/s is the peak record write above, if the R9 file worker's VmHWM
rose every second (run3 logged only `ps` RSS, so this is not proven). The
rest, and the step term, are not reproduced by the harness. The step term
still fits the runtime's immortal pointer registry
(`rt_core_register_immortal_ptr`, `runtime_native.c`): every unscoped
allocation is registered there and the table doubles with the leaked object
count, so it should shrink with the linear term. Next check: a coordinator
RSS trace on a real row with a compiler that carries both fixes.

### Watchdog over-count (measured, guard not changed)

The row was killed by the process-tree RSS guard at `peak_kib=45326808`
(cap 41943040, `observation_selected_count=8`) while the scope's cgroup
`memory.peak` was 34.5 GB. The guard sums `/proc/<pid>/stat` RSS (field 24)
of every member at the same instant
(`scripts/resource/process-tree-rss-watchdog.pl`, linux-proc backend), so a
page mapped by several members is counted once per member. Fixtures (1 GiB
each, `MemoryMax=8G` scope):

| fixture | tree RSS sum | PSS sum | cgroup current |
|---|---|---|---|
| parent + 2 forked children sharing COW anon | 3,147,876 KiB | 1,048,730 | 1,058,256 |
| 3 exec'd processes mapping one cached file | 3,150,172 | 1,048,947 | 10,168 |
| 3 processes, private anon | 3,150,276 | 3,146,120 | 3,155,996 |

In run3's 60 s samples the tree sum never exceeded cgroup `memory.current`
(ratio max 1.00, median 0.91); the 10.8 GB gap appeared within the last
minute, while the unit child was in `mir_setup:struct_prescan`. Candidates,
not attributed: (a) a `fork()` of the ~17-20 GB unit child (fork paths exist
in `src/runtime/runtime_fork.c`) whose COW pages count twice; (b) file pages
mapped by several members or charged to another cgroup (the file-map fixture
shows the same gap, and PSS would not close it against the cgroup figure);
(c) members outside the scope's cgroup. The separating datum is per-pid
RssAnon/RssFile and the member list at the peak, which no sampler recorded.
PSS is also expensive: one `smaps_rollup` read of an 8 GiB process costs
~56 ms (vs 0.007 ms for `stat`), ~200 ms for a 13 GB + 17 GB tree against the
guard's <= 100 ms interval. Guard left unchanged.

## 2026-12-07: the row no longer runs unit children; HIR warm-up was refused

**Route.** `bootstrap_main.spl` was retired in `a6d7d7489b9` (2026-12-06), and
it was the only caller of `native_build_focused_capsule_shards_v1`, the one
entry to the per-file unit pool (`run_file_worker_pool_v1`). On release head
nothing calls it (`/usr/bin/grep -rn` over `src` and `test`). The `--entry`
row therefore runs the two-pass route in `run_native_build_worker_inner`:
HIR warm-up pool, then `run_mir_shards`. The live R10 run 6 row log
(pin `6c450209c1a`, which contains `a6d7d7489b9`) shows `[mir-shard] shards=8
parallel=1` and no `[file-worker]` line. The 64-module unit batch and the
per-child figures above no longer describe this row.

**Gate mismatch.** The row environment still carries `SIMPLE_FILE_WORKERS=1`.
`worker_hir_environment_value_error_v1` refused any value but `0` ("a HIR
profile worker belongs to the two-pass route; the per-file unit lane never
comes through this profile", `9014869320d`, 2026-11-12, re-pinned
`87b653f559c`). That was right while `=1` meant the pool, which returned
before the HIR pass. After `a6d7d7489b9` it refuses the route that actually
runs: the log shows `[hir-shard] WARNING: HIR warm-up pool refused before any
worker started (HIR profile requires SIMPLE_FILE_WORKERS=0)`, so MIR shard 0
(`SIMPLE_MIR_SHARD_OWNER=0/8@0`) lowered all 4,275 modules from scratch
(`cached=0`). Sampled RSS: 19.0 GB at 1,754 modules, 20.8 GB at 1,828
(49 min).

**Fix.**
- The profile admits `SIMPLE_FILE_WORKERS` `0` or `1` (anything else is still
  refused). The value is copied to the worker unchanged, so HIR workers and
  the MIR shards that read their cache entries see the same value.
- `native_build_unit_pool_selected_v1` (coordinator worker pricing and
  peak-record labels) now follows `native_unit_pool_pricing_selected_v1`,
  true only while `run_file_worker_pool_v1` runs. Before, `=1` alone priced a
  whole-inventory HIR warm-up worker at the unit price (6.3 GB vs 9 GB) and
  ignored its `hir-shard` peak history, which would over-admit as soon as the
  gate opened.

**Identity (argued, not measured).** The admitted path is the established
`SIMPLE_FILE_WORKERS=0` two-pass route: warm-up workers fill the HIR cache and
MIR shards load from it, as shards 1-7 of this row already did from shard 0's
stores. No reachable reader of `SIMPLE_FILE_WORKERS` in a HIR worker selects
behaviour from the value: `file_fiber_run_v1` has no product caller, and the
pool entry is dead. The value is in `NATIVE_BUILD_MODULE_EXTRA_SEMANTIC_FIELDS_V1`,
and it is identical between the warm-up worker and the MIR shard workers.

**Expected effect (not measured).** A HIR worker keeps every lowered module
resident (`lowered_by_surface`, `phase_hir_modules`). At `threads=1`, the
row's admission under its explicit 30 GiB `SIMPLE_HIR_SHARD_WORKER_KB`, the
cold whole-inventory peak moves from MIR shard 0 into the warm-up worker. It
does not disappear, and shard 0 adds one cache-load pass. The row peak drops
only by shard 0's MIR/codegen increment on top of cold HIR, and only 2+ HIR
workers would split the cold work. Behaviour change: an admitted pool whose
worker fails is fatal (`HIR aggregate failure`), where the refusal fell back
to serial HIR. The admission runs in the compiled coordinator, so a row sees
this only through a Stage 2 built from it.

**Wider admission change (review finding).** `NATIVE_PER_FILE_PIPELINE_DEFAULT_V1`
is `"1"`, so before this fix an *unset* `SIMPLE_FILE_WORKERS` also counted as
"unit pool selected" on the coordinator route. Every default two-pass build
priced HIR warm-up workers at the unit price, and read only `file-worker` peak
records for HIR and MIR admission; that route writes none of those, so it fell
back to the static defaults. Now those builds use the whole-inventory HIR
budget and their own `hir-shard` / `mir-shard` peak history. That includes
the MIR shard admission of this row (no `SIMPLE_MIR_SHARD_WORKER_KB` is set),
so admitted HIR/MIR parallelism can drop where real peaks exceed the static
default. That direction is fail-closed. It changes worker counts only, never
the shard count (`SIMPLE_MIR_SHARD_COUNT`) and never object bytes.

Specs: `worker_hir_profile_v1_spec` (pins flipped, new row-env-shape example)
red 50/53 -> green 53/53; `native_file_worker_v1_spec` (new pricing predicate)
red 16/17 -> green 17/17, plus a wiring pin (red 17/18 with the `= true` line removed, green 18/18). `native_build_shard_admission_spec` fails 1/11 on
the base too (`val requested_parse_shards = ...` text pin absent on base).
