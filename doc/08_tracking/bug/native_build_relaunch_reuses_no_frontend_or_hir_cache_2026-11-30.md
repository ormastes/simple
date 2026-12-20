# A relaunched Stage 4 native-build reused neither the frontend nor the HIR cache

- **Date:** 2026-11-30
- **Status:** HIR half fixed in source (cause: storage-cap eviction of the running build's own entries; keys do not change). Frontend half: cause not established. Not yet in a deployed compiler; lane workaround below.
- **Area:** compiler driver caches (`src/compiler/80.driver/driver_hir_cache.spl`, frontend artifact cache, `cache_dir_evict.spl`)
- **Producer:** P3a `build/phase3-a/simple`, sha256 `480241e1fa8d…` (dynlib), built from `be698e8279c`
- **Build:** Stage 4 release CLI, `--entry src/app/cli/main.spl --entry-closure --mode dynload`, 4225 HIR modules

## Observation

Run A (03:32) finished parse and HIR for all 4225 modules with
`SIMPLE_FRONTEND_CACHE=1 SIMPLE_HIR_CACHE=1` and left 531 MB of frontend
artifacts and 905 MB of HIR entries in its cache directory. Its MIR worker was
then killed by a host-wide OOM during `mir_setup`.

Run B (08:24) used the same cache directory, source tree, producer and command
line. It repeated everything:

- parse took about 30 minutes again (`phase=hir` started at
  `elapsed_ms=1786844`);
- every HIR progress line reports `cached=0`;
- at 133 HIR modules done, the HIR cache held 2656 entries dated from run A
  and 133 new ones;
- the frontend artifact directory held 0 files older than run B and 5562 new
  ones.

The cost is the whole front half, about 110 minutes, on every relaunch.

## What this does and does not show

Review of this record counted 4224 HIR entries stored by run A; 2656 files
dated from run A were present when run B was inspected, and no frontend
artifact older than run B was. Cache eviction (`cache_dir_evict.spl`) is
therefore a candidate, and "0 frontend files older than run B" does not
prove that run B computed new frontend keys.

The directory sizes point the other way for HIR, without settling it: the
HIR cache measured 905 MB right after run A and 943 MB with the 2656 old
plus 133 new entries, so the 2656 old files still account for about
905 MB. The frontend directory was 531 MB after run A and 540 MB (5562
files) in run B; its file count after run A was not recorded, so a
rewrite in place under the same names cannot be told from eviction.

The headers of old and new `.hir` files are byte-identical. An earlier
version of this record concluded here that the HIR key had changed for the
133 modules, because new entries sat beside unhit old ones. That inference
was wrong: see Root cause.

## What was the same and what differed

| Input | Run A | Run B |
|---|---|---|
| SCV snapshot revision | `scv-revision-v2-407319c7fc6b…` | same |
| Producer binary | `480241e1…` | same |
| Source worktree | `be698e8279c` + lane patch | same, no edits |
| `--cache-dir`, `SIMPLE_CACHE_SCOPE=stage4`, cache env | same | same |
| `SIMPLE_MIR_FORK_WORKERS/BATCH/CHILD_KB` | `2` / `24` / `3000000` | unset |
| `cache/hir/mir-shard.*.peak_kib` | absent | written by run A, moved away before run B |
| Closure request digest | `581e61bc…` | `a3edc6db…` |

None of the three differences is an input of either key. The HIR key is
`hir_cache_key` (`driver_hir_cache.spl:461-480`; its environment switches are
at `:363-380`), and the frontend scope
(`driver_build/incremental.spl:978-999, 1064-1090`) has none of them either.

## Remaining candidates

- the HIR closure digest (`driver_hir_cache.spl:293-352`);
- the path digest part of the key;
- the target part of the key;
- eviction of run A's entries between the runs (`cache_dir_evict.spl`).

## Root cause (2026-11-30)

HIR: the keys are stable. The cache evicted the running build's own
entries, and a relaunch asks for entries in the same order they were
evicted. Frontend: not established; see the end of this section.

**Keys.** `cache/hir/.by-source/<tag>.idx` lists each source's entry names.
During run B, 239 index files still carried only run A's entry name (run B
had not reached those modules). After run B re-lowered them, all 239 held
the same name: 239 same, 0 different.

**Caps.** No override was set (`SIMPLE_CACHE_MAX_BYTES` absent from the run
B coordinator's environment).

- HIR: `storage_max_bytes` defaults to 1 GiB
  (`src/compiler/80.driver/cache/metadata/cache_limits.spl:12`). Every store
  goes through `disk_cache_admit_v1`
  (`src/compiler/80.driver/cache/gc/disk_cache_bound_v1.spl`), which sweeps
  the oldest files to 75% of the cap when a write would cross it
  (`_disk_bound_sweep_at`, `src/lib/nogc_sync_mut/io/disk_bound.spl`). The
  sweep had no notion of the running build. 2,560 entries measured 966 MB,
  so 4,225 entries need about 1.6 GB.
- Frontend: `CACHE_DEFAULT_MAX_BYTES` is 512 MiB
  (`src/compiler/10.frontend/cache_dir_evict.spl`), enforced every 64
  stores, protecting only entries modified in the last 300 s.

**Mechanism.** Run A stored 4,225 HIR entries and swept roughly its first
1,570 on the way; 905 MB survived. Run B lowers modules in the same order,
so its first requests were exactly the swept entries: miss, store, and each
store pushed the directory over the cap again and swept the oldest
remaining entries, which were run A's entries for the modules run B would
reach next. Run B stayed ahead of nothing: `cached=0` for all 4,225. The
"2,656 old + 133 new" snapshot is that process before its first sweep. At
10:09 the HIR directory held no file from run A and none from run B's
first half hour.

**Frontend: not established.** Two observations do not agree with a
plain eviction account:

- At 10:09 the directory held 2,726 `.spab` entries, all written after
  09:00, although run B had parsed 4,225 modules between 08:24 and 08:54.
  That fits eviction of the parse-phase entries, and equally a rewrite in
  place under the same names during the HIR phase.
- At 11:40 the same directory held 4,073 entries and 767 MB, with 1,617
  entries more than an hour old, well over the 512 MiB cap. So the cap was
  not being enforced down to 512 MiB at that point, and the first reading
  cannot be taken as proof of eviction.

No listing of run A's frontend files exists, so run A's and run B's
frontend keys cannot be compared. The protection and the larger cap below
remove eviction of a running build's entries as a possible cause; they are
not shown to be the cause of `hits=0` in run B.

One related fact, from the seed runs under Fix: a packed frontend entry
(`.spab`) is bound to the path it was parsed from. Under SCV freeze that is
the absolute snapshot path, which contains the revision id. After any edit
to the tree the revision changes, the entry is found under the same name,
passes admission, and is still not used (`build_module_from_packed_view_v1`
returns none; `hits=0 misses=1`), then rewritten in place. The HIR cache
rebinds the snapshot root on a hit and is not affected. This does not
explain run B, whose revision equalled run A's.

## Fix

- `disk_bound.spl`: a sweep never removes an entry written or used since
  the running build started. The start second is
  `SPL_CACHE_BUILD_EPOCH_SECS`, latched by the top-level native-build
  (`native_build_cache_scope_retention_at_start_v1`) and inherited by its
  children. Outside a build nothing is protected; a value from the future
  or older than three days is ignored. The name is deliberately not
  `SIMPLE_*`: `native_build_environment_snapshot_fingerprint_v1` folds
  every present `SIMPLE_*` key and value into the native cache scope, and
  this value differs per launch. It is admitted in the HIR worker profile
  (`worker_hir_base_environment_keys_v1`), whose digest is already per
  launch (it carries the absolute deadline).
- Default caps: HIR 4 GiB (`DEFAULT_HIR_STORAGE_MAX_BYTES`, read only by
  the HIR cache through `cache_retention_limits_load_hir_v1`) and frontend
  2 GiB (`CACHE_DEFAULT_MAX_BYTES`). A Stage 4 CLI build fits both, so
  refusal is the exception. Every other reader of
  `cache_retention_limits_load_v1`, and the CAS default, stay at 1 GiB; the
  warm-artifact (4 GiB) and runtime-object (2 GiB) stores have their own
  caps and are untouched. Larger lanes set `SIMPLE_CACHE_MAX_BYTES`.
- HIR store: when every entry belongs to the running build, the existing
  hard-limit refusal applies (`error: cache storage cap reached ...`, once
  per process). The process then refuses further stores at entry, before
  encoding. The shard lane reports such a module as `cache store refused
  (over storage cap)`; its consumer lowers it again.
- HIR load: a hit writes the `.used` marker, so a relaunch that stores
  anything does not sweep the entries it has just reused.
- Frontend eviction (`_cache_dir_evict_frontend_to_cap_at`): entries
  modified since the build epoch are not candidates. The directory can
  exceed the cap by the running build's own output; the next build evicts
  it oldest-first.
- Two concurrent builds in one directory: the later one may sweep what the
  earlier one wrote before the later one started (it cannot tell that from
  a stale entry). Neither sweeps what the other wrote after that.

Specs (Rust seed interpreter, diagnostic):
`test/01_unit/compiler/driver/cache_relaunch_eviction_reuse_spec.spl`
replays the incident through the real `hir_cache_store` /
`hir_cache_load` with a cap that holds 10 of 16 entries: with the sweep
protection disabled a second launch hits 0 and a third 1; with it, 10 and
10, the first launch is refused 6 stores, and the directory stays under
the hard limit. It also covers stale entries, two concurrent builds, the
latch, and the environment fingerprint. `cache_dir_evict_spec.spl`,
`hir_cache_parser_classification_spec.spl` and
`worker_hir_profile_v1_spec.spl` cover the frontend protection, the hit
marker and the profile allowlist.

Native-build launches (Rust seed interpreter running the Simple driver,
diagnostic; seed sha256 `fb80903917d6…`, `SIMPLE_BOOTSTRAP=1 native-build
--entry test/01_unit/os/hello_compiled.spl --entry-closure`, 8 GB cgroup,
no swap, one module in the closure):

| Launch | Tree and paths vs previous | Frontend | HIR | Wall | Max RSS |
|---|---|---|---|---|---|
| 3 | cache from launch 2, tree edited since (new SCV revision) | hits=0 misses=1 | hits=1 misses=0, adopted=1 | 396 s | 6.58 GB |
| 4 | identical to launch 3 | hits=1 misses=0 parses=0 | hits=1 misses=0, adopted=1 | 383 s | 6.57 GB |

In launch 4 the worker process (`SIMPLE_NATIVE_BUILD_WORKER=1`) started
with `SPL_CACHE_BUILD_EPOCH_SECS` in its environment, so the latch runs and
is inherited, and the HIR hit wrote its `.used` marker. Every launch ends
with rc=1: the seed interpreter fails in codegen (`variable bootstrap_io
not found` in `llvm_clang_object_args`), after parse and HIR. That failure
occurs identically on the base commit (`cd8e6f43eaf`, same launch: rc=1,
same message, 463 s, 6.58 GB). Wall time does not move because
a one-module build is dominated by interpreter start-up. A medium target
was not run: the one-module launch already peaks at 6.6 GB of the 8 GB
allowance.

## Remaining

- A build whose HIR output exceeds the cap (4 GiB by default, or a lower
  `SIMPLE_CACHE_MAX_BYTES`) keeps its first cap-worth of HIR entries
  and lowers the refused modules again in their consumer. That costs
  memory in the process that re-lowers them. Lane workaround for binaries
  built before this change: `SIMPLE_CACHE_MAX_BYTES=8589934592` on the
  launch; one variable sets both caps.
- Frontend hits do not refresh an entry's recency (there is no marker and
  no mtime touch on that path). A later build that stores 64 or more new
  entries while the directory is over its cap evicts earlier builds'
  entries oldest-written first, including ones it has just hit. A relaunch
  with unchanged sources stores nothing and is not affected.
- Runtime-object and native-object publishes do not go through
  `disk_publish_admitted`; they are bounded by their own caps only.
- The free-space reserve (`disk_admission.spl`) still fails open: a
  measurement of 0 admits the write, and a full volume also reports 0.
  Making it refuse was tried and withdrawn. Under `simple test` on the
  seed, `rt_host_disk_headroom_bytes_v1` returns 0 for every path (`.`,
  an absolute directory, `build`), while `simple run` returns the real
  value. With a fail-closed reserve every cache publish in the test lane
  is refused: `cache_dir_evict_spec` "stores and reloads an exact cache
  payload" and the HIR store specs failed. The extern has to measure under
  the test runner, or the runner has to opt out, before the reserve can
  refuse. With the larger HIR and frontend defaults this is the only
  guard against filling a nearly full volume. Record:
  `disk_headroom_extern_zero_under_test_runner_reserve_fails_open_2026-11-30.md`.
- The epoch is latched only by native-build. Other writers to these
  directories (interpreter runs, tools) keep the plain oldest-first sweep.
- Children are started with `process_spawn_async` /
  `process_run_timeout_live`, which pass the parent's environment through,
  and the HIR profile copies admitted keys. The variable was observed in
  the native-build worker of a seed launch; for MIR-shard and file-worker
  processes it was read from source, not observed in a sharded build.
- The frontend half of this record is open (see Root cause), and the
  path binding of packed frontend entries makes them unusable after any
  tree edit under SCV freeze.
- No Stage 4 relaunch has been repeated, and no self-hosted compiler has
  been built with the change.

## Impact

A long build that dies after HIR cannot be resumed from its front half. The
status notes for this lane had assumed the caches would carry a relaunch.

## Evidence

Lane `/home/yoon/dev/p4-lane-20261130`: `LANE_NOTES.txt`,
`p4-cli-release.run5.log` (run A). The run B build log no longer exists: the
10:48 relaunch truncated it (a lane scripting error: the log had been
hard-linked under its archive name, so the archive step was a no-op). The file
now named `p4-cli-release.run7.log` holds the four-minute run 8 instead. Run B
figures in the sections written before the root cause rest on `LANE_NOTES.txt`
entries made while it ran.
