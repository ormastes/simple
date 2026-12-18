# HIR worker priced at 11.9 GiB (12,448,632 KiB) limits Windows Phase 3b to 3 workers; SIMPLE_HIR_SHARD_WORKER_KB override is silently outranked

Status: OPEN. Severity: performance. Reported 2026-12-13 (Windows host, release/1.0.0
bootstrap campaign). Code facts re-verified against `origin/release/1.0.0` at `4a2650cbef6`.

## Observed (from the Phase 3b run; not re-measured here)

- P3a compiler running `native-build` of the full CLI (1713 modules), Windows,
  16 cores / 32 threads, 64 GB.
- 4 workers requested, 3 admitted.
- CPU 13-16% busy for the phase.
- Each worker priced at 12,448,632 kB in the admission log.
- Worker RSS observed 11.7-12.9 GB.
- Operator override `SIMPLE_HIR_SHARD_WORKER_KB=3407872` was set; the price stayed 12,448,632 kB.
- Sibling docs measure much less on fixed binaries: `hir_pool_worker_store_stacked_on_lowering_scope_2026-12-09.md`
  (about 1.6-2.0 GB floor, 4-5 GB spikes) and `worker_whole_closure_parse_2026-10-25.md`.

## Code facts (verified by reading, nothing was run)

- `src/app/cli/native_build_main.spl:1350-1353` reads `SIMPLE_HIR_SHARD_WORKER_KB`
  and passes it as `override_kb` to `shard_worker_estimate_kib_v1`.
- `src/app/cli/shard_mem_clamp.spl:859-866` (`shard_worker_estimate_kib_v1`): with an
  override and a recorded worker peak `best > 0` it returns
  `shard_commit_estimate_kib_v1(override, shard_measured_estimate_kib_v1(best))`.
- `shard_commit_estimate_kib_v1` (`:604`) is `max(a, b)`.
- `shard_measured_estimate_kib_v1` (`:1444`) is `peak + peak/4`, floored at 1 GiB.
- So the override only wins when no peak is recorded or when it exceeds peak x 1.25.
  The comment at `:848-858` says the override is a floor once a peak is recorded,
  and that it is honoured as-is when none is. Nothing is printed saying the
  override lost. (This is the HIR shard pool path; the file-worker / unit pool
  prices differently: `file_worker_pool_refusal.spl:144` lets a valid
  `SIMPLE_*_SHARD_WORKER_KB` win in every mode.)
- The live pool path (`native_build_main.spl:1858`) goes through
  `shard_pool_live_estimate_kib_v1` (`shard_mem_clamp.spl:757`), which takes
  `max(shard_commit_unmeasured_estimate_kib_v1(static, max(recorded, completed), override), observed_peak)`
  and caps it at `est_cap_kib`; the override loses to a recorded peak there too
  (`:640-644`).
- The knob is also forwarded to workers (`worker_hir_profile_v1.spl:179`).

## Inference (not verified)

- 12,448,632 = 9,958,906 + 9,958,906/4, so the price is consistent with a recorded
  worker peak of about 9.5 GiB (10.2 GB), times 1.25. That recorded value was not
  looked at; it would have come from a peak record file for the producer.
- Alternative: on the live path the price can also be a raw observed or completed
  worker peak, since `max(..., observed_peak)` is not x1.25. 12,448,632 KiB is about
  12.7 GB, inside the observed 11.7-12.9 GB RSS, so "recorded peak x 1.25" is one
  possible derivation, not the only one.
- If the x1.25 derivation holds, observed RSS (11.7-12.9 GB) is above that recorded
  peak, so the record is either from an earlier, lighter run or RSS grew afterwards.
- 3 of 4 workers at 11.9 GiB each is about 35.6 GiB (38 GB), which fits "64 GB minus the 24 GiB
  tree headroom / RAM-quarter reserve" arithmetic only roughly. Exact admission
  inputs were not captured.
- 13-16% CPU is consistent with 3 workers on 32 threads plus a mostly serial
  coordinator. Not profiled.

## Part (a): override silently outranked

Wanted: either honour an explicit operator value (a deliberate override beats a
possibly stale record), or print one line at pool start naming the value that
won and why, for example
`[hir-shard] SIMPLE_HIR_SHARD_WORKER_KB=3407872 ignored: recorded peak 9958906 kB x 1.25 = 12448632 kB wins`.
Note the existing design wants a recorded high peak not to be hidden by an override
(guards OOM), so a log line is the minimum; an explicit "force" form is the owner's call.

## Part (b): 12 GB per worker

Unattributed. Open questions, each needs a measurement:
1. Does the P3a binary include the 2026-12-08/09 fixes (#15590 and the follow-up)? If not,
   the 4.5-5 GB spikes there would be on the old path and 12 GB is a further regression.
2. Is the 9.5 GiB recorded peak (if that derivation holds) from a HIR worker or from a different worker kind (parse,
   MIR) sharing the same peak record label?
3. Is the Windows worker different from the Linux measurements (frontend cache, shm pool)?

Next step: run one single-worker replay with `SIMPLE_PHASE_RSS=1` on the P3a binary
(method in the 2026-12-09 doc), and print the peak record path and its content at pool start.

## Reproduction

Windows Phase 3b of the bootstrap campaign, with a recorded peak present in the
HIR peak record. Not reproduced here (host busy with a bootstrap build).

## 2026-12-13 admission diagnostics

When SIMPLE_HIR_SHARD_WORKER_KB is positive, the initial HIR admission
decision now reports the winning peak path from the same read as the estimate.
The first live pool price reports its own record, observed peak and cap.
The margin, minimum and address-space limits are unchanged. Compare the two
lines to distinguish a shared file-worker record from a HIR-only record.

The Linux compiler library interpreter verified the example arithmetic,
override precedence, live cap and source wiring. Importing the whole native
build module exceeded the 40-second probe budget. The file-backed selection
case passed using the extracted production helpers. Windows Phase 3b replay
and attribution of the worker RSS remain outstanding.

## Follow-up 2026-12-15: override loss is a WARNING; recorded peaks are per-pid

Part (a): the precedence is kept, because the record-with-margin floor was added
after a 2026-11-27 run hit the 60 GiB cap under a 9 GB override
(`shard_mem_clamp.spl`, comment above `shard_commit_unmeasured_estimate_kib_v1`).
The loss is now loud instead of silent:

- `shard_hir_worker_price_note_v1` starts with `WARNING: override ignored, ` when
  the recorded peak x 1.25 outranks the override.
- `run_ledger_shards` prints one `[<label>] WARNING: SIMPLE_<HIR|MIR>_SHARD_WORKER_KB=<n>
  ignored: worker priced at <kB> kB (recorded peak ..., live peak ... source=...)` line
  the first time the live price exceeds the override (`shard_worker_override_warning_v1`).
  That mid-run path was silent before.

The override was mostly outranked by inflated records: the 9,958,906 kB peak
here is consistent with a host-delta record. With per-pid recording (below),
a ~2.5 GB own peak x 1.25 = 3,276,800 kB stays under 3,407,872 kB, so the
override wins (pinned in the new spec). Part (b), the 12 GB RSS, is not addressed.

Change (`work/rel100-shard-peak-per-worker-20261215`, into `release/1.0.0`):

- `run_ledger_shards` (`src/app/cli/native_build_main.spl`) keeps two running
  maxima: the workers' own peak (`/proc/<pid>/status` VmHWM on Linux, as since
  `1201af506fa` 2026-12-02, plus the reaped child's own peak from
  `process_last_child_peak_rss_kib()` right after `process_wait` returns a real
  reap: wait4 `ru_maxrss` / Windows `PeakWorkingSetSize`) and the host
  headroom delta (`shard_commit_live_per_worker_kib_v1`, non-Linux only, as
  before). `shard_worker_peak_select_kib_v1` (`shard_mem_clamp.spl`) prices
  and records the per-pid value whenever one exists; the delta is the
  fallback only when none was readable.
- A delta value is no longer persisted mid-run (only at pool end, and only if
  no per-pid sample ever arrived), so a pre-reap delta can no longer fix an
  inflated monotonic `*.peak_kib`.
- The log line keeps its text and appends the source:
  `measured worker peak commit=<kB> kB (...) source=per-pid|host-delta|none`.
- cgroup `memory.current`/`memory.peak` is deliberately not used: workers
  share the coordinator's cgroup (often a whole user slice), so it is a tree
  figure with the same flaw as the delta.
- Not changed: `hir-shard` owners are reaped through `hir_owner.tick`, not this
  `process_wait`, so that pool keeps its previous source (0 on Linux, delta
  elsewhere), now labelled.
- Old inflated records: the record key is the producer identity (hashes the
  compiler binary), so a rebuilt compiler starts clean; an existing record for
  the same binary is monotonic and stays until deleted.
- Spec: `test/01_unit/app/cli/shard_worker_peak_source_spec.spl` (5/5 on the
  Rust seed, `src/compiler_rust/target/bootstrap/simple.exe` dated 2026-12-10;
  the older `bin/simple.exe` seed cannot parse `@representation_boundary`).
  Existing `hir_worker_price_spec`, `shard_commit_admission_spec`,
  `native_build_shard_admission_spec`, `shard_peak_persistence_spec` still pass
  on the same seed. No native build was rerun to observe the new log line.

Revision after review (same PR, 2026-12-15). This supersedes the "per-pid
whenever one exists" rule and the "no delta persisted mid-run" bullet above:

- The price and the record are `max(per-pid peak, host delta)`, both running
  maxima over the run. It can only rise and is never below the earlier value.
  Letting the first reaped worker's own peak replace the delta let a small,
  early worker drop the in-run price to the 1 GiB floor while heavy workers
  were live. That small value was persisted too.
- Persistence is a monotone max, as before. The record writer never lowers a
  record, and the in-run threshold starts at the previously recorded peak.
- **Windows keeps the delta as its effective source.** Admission is
  commit-based. The reap figure, `PeakWorkingSetSize`, is not commit and does
  not include the worker's own child processes, so it only acts as a floor.
  The runtime exposes no per-pid peak commit (`PeakPagefileUsage`/`PrivateUsage`).
  Adding one means a C runtime and seed extern change. Until then the
  Windows inflation reported here (`22691716 kB`) is NOT fixed. The worker
  peak line now says `source=host-delta` for it, and the override WARNING
  makes the cost visible.
- **Update 2026-12-16 -- implemented, verification-pending.** Owner decision
  "win memory check use native". New extern
  `rt_process_last_child_peak_commit_kib` (C `runtime_process.c` and Rust seed
  `child_peak_rss.rs`) records the reaped child's `PeakPagefileUsage` (its own
  peak private commit) from the still-open handle in `rt_process_wait` and the
  capture path; it is -1 off Windows. Spl wrapper
  `process_last_child_peak_commit_kib() -> i64?`. The shard pool keeps live
  admission at `max(per-pid, delta)` (no live per-pid commit probe exists), but
  the persisted record and the peak line now use the running max of the
  reaped commit, `source=per-pid-commit`; mid-run, Windows persists only a
  measured commit, so a pre-reap delta no longer sticks in the monotone
  record. Shard workers are plain `CreateProcessW` children with no Job
  Object, so `PeakJobMemoryUsed` was not available; a worker's own child
  processes are still not counted. A record already inflated by an earlier
  run is not lowered (monotone max) -- delete the `.peak_kib` file once.
  Non-Windows behaviour is unchanged. Pending: a Windows native-build run
  showing `source=per-pid-commit`.
- On Linux the delta is not sampled, so the per-pid VmHWM / reap
  `ru_maxrss` prices alone, as it has since 2026-12-02.
- A `process_wait` of -1 (error) or -2 (timeout) never reads the reap peak.

## Windows Verification Update (2026-12-16, Lane F)

- **Disposition:** Kept `OPEN` (Part (a) `source=per-pid-commit` is
  `fix-implemented-verification-pending` awaiting a post-`rc.75` Windows binary;
  Part (b) 12 GB HIR worker RSS attribution remains open).
- **Windows C runtime regression (`src/runtime/test/rt_process_peak_commit_win_selfcheck.c`,
  `scripts/check/check-windows-process-peak-commit.shs`):** Compiled against
  `src/runtime/runtime_process.c` with `llvm-mingw` `clang.exe` and passed
  (`IMPL_SHA=d9554c174907dee28fa301d683aaf3c685bad471`):
  `async_reap: commit_kib=25168 rss_kib=28292`, `bounded_capture: commit_kib=16960`,
  `PASS — 6 Windows PeakPagefileUsage control(s) checked (async_reap, bounded_capture, zero_alloc, and -1 error/timeout sentinels)`
  (and earlier run `25172`/`16964`). `scripts/check/check-guard-wiring.shs` passed
  (`PASS — 2231 guard(s) checked, 1063 invoked, 1143 orphaned (563 baselined as known unwired debt, rest justified), 0 NEW unwired, 0 copied hook(s)`).
  Red/green mutation check (temp copy forcing `win_last_child_peak_commit_kib = 0`
  in `runtime_process.c`) failed 2 assertions (`commit_kib=0`, exit `1`).
- **Stage-4 `simple.exe` (`rc.71`, `SIMPLE_LIB=<worktree>/src`) unit specs:**
  - `test/01_unit/app/cli/shard_worker_peak_source_spec.spl`: 11/11 passed (`EXIT=0`).
  - `test/01_unit/app/cli/hir_worker_price_spec.spl`: 4/4 passed (`EXIT=0`).
  - `test/01_unit/app/cli/shard_tree_default_budget_spec.spl`: 12/12 passed (`EXIT=0`,
    rebased onto PR `#17872`).
  - `test/01_unit/app/cli/shard_commit_admission_spec.spl`: 17/17 passed (`EXIT=0`,
    after `rc.71` accumulator/equality compatibility fixes in
    `src/lib/nogc_sync_mut/io/host_capacity.spl`, `src/app/cli/shard_mem_clamp.spl`,
    and the spec).
  - `test/01_unit/app/cli/shard_peak_persistence_spec.spl`: 8/10 `it` blocks passed
    (`native_build_path_parent_v1`, `native_build_peak_producer_key_v1`,
    `avoids UNC double-slash`, all 4 `wave-0 pool admission` blocks, and
    `parse_shard_retry_allowed_v1`, after extracting pure/IO helpers to
    `src/app/cli/shard_peak_persistence.spl` and `rc.71` compatibility guards in
    `sha256.spl`/`text_bytes.spl` and tuple indexing); the 2 disk-IO round-trip
    blocks failed under `rc.71` interpreter because `rc.71` predates
    `_io_rt_arity_map` bindings for `rt_dir_exists`, `rt_dir_create_all`,
    `rt_dir_remove_all`, and `rt_file_exists` (verified returning `nil`).
- **Prebuilt `rc.75` minimal 2-file `std`-free `native-build`:** Ran
  `simple-stage3-1.0.0-rc.75-windows-x86_64-msvc.exe` in a temporary cache;
  observed `[file-worker] measured worker peak commit=8438080 kB (static estimate 524288 kB, previous run 0 kB)`
  with no `source=` suffix (`rc.75` predates 2026-12-15 `source=` and 2026-12-16
  `source=per-pid-commit`), so live `source=per-pid-commit` output on Windows
  remains pending a post-`rc.75` stage3/stage4 build.

## Update 2026-12-18 (Windows `release/1.0.0`, `bug-close-20261218` lane-2)

- **Status:** kept `OPEN` (Part (a) `fix-implemented-verification-pending`, Part (b) `open`).
- **Fixed `scripts/check/check-windows-process-peak-commit.shs`:** Added `-ladvapi32` to the Windows GNU `clang` link line so `runtime_native.c` (`platform/runtime_windows_private_root.h` security descriptor / SID calls: `InitializeSecurityDescriptor`, `EqualSid`, `OpenProcessToken`, etc.) links cleanly.
- **Verified `sh scripts/check/check-windows-process-peak-commit.shs`:** `PASS — 6 Windows PeakPagefileUsage control(s) checked (async_reap, bounded_capture, zero_alloc, and -1 error/timeout sentinels)` (`EXIT=0`, `async_reap: commit_kib=25132 rss_kib=28020`, `bounded_capture: commit_kib=16924`).
- **Verified `Simple v1.0.0-rc.1` (`simple.exe run`, `SIMPLE_LIB=.../src`):**
  - `test/01_unit/app/cli/hir_worker_price_spec.spl`: `4/4 ok` (`EXIT=0`).
  - `test/01_unit/app/cli/shard_worker_peak_source_spec.spl`: `11/11 ok` (`EXIT=0`).
  - `test/01_unit/app/cli/shard_peak_persistence_spec.spl`: `8/10 ok`, 2 disk-IO round-trip blocks failed as expected under `rc.71` (predates `_io_rt_arity_map` `rt_dir_*` bindings).
- Remaining: live `source=per-pid-commit` Windows `native-build` verification on a post-`rc.75` binary, `WorkerHirOwnerV1` V4 receipt RSS/commit propagation for `hir-shard`, and Part (b) 12 GB Phase 3b HIR worker RSS attribution.

## Update 2026-12-18 (`work/rel100-shard-mem-clamp-20261218`, `source_sha=0715328b30c74cfc8fe0eeb603402f120864adcc`)

- **Status:** kept `OPEN` under Tracking v2 §9 (`blk_win_post_rc75_live_verify_20261218`, `blk_phase3b_12gb_hir_rss_attribution_20261213`).
- **Fixes landed:**
  - `src/app/cli/shard_mem_clamp.spl`: added `shard_worker_live_peak_source_v1` so `shard_worker_override_warning_v1` accurately labels live `observed_peak_kib` as `per-pid-commit`, `per-pid`, or `host-delta`.
  - `src/app/cli/worker_hir_owner_v1.spl`: added `worker_hir_receipt_peak_kib_v1` and populated `WorkerHirOwnerV1.peak_rss_kib` / `tree_peak_kib` from terminal V4 observation packets (`POV4_VALID_DIRECT_RSS` and `ProcessTreePeakBytes` only, never cgroup-wide peaks).
  - `src/app/cli/native_build_main.spl`: `run_ledger_shards` now propagates reaped `hir-shard` `WorkerHirOwnerV1` RSS peaks into `pid_peak_kib`/`observed_peak_kib`, uses `shard_worker_live_peak_source_v1` for override warnings, and logs the initial live pool override note for `file-worker` as well as `hir-shard`.
- **Verified sequentially (`windows_x86_64` seed `f9e2a738355ca9ee`, `simple_test_runner.exe`):**
  - `test/01_unit/app/cli/shard_worker_peak_source_spec.spl`: `13/13` PASS.
  - `test/01_unit/app/cli/hir_worker_price_spec.spl`: `4/4` PASS.
  - `test/01_unit/app/cli/worker_hir_owner_v1_spec.spl`: `16/16` PASS.
  - `test/01_unit/app/cli/shard_commit_admission_spec.spl`: `17/17` PASS.
  - `test/01_unit/app/cli/shard_peak_persistence_spec.spl`: `10/10` PASS.
- **Remaining:** live `source=per-pid-commit` verification on a post-`rc.75` Windows `native-build` binary and Part (b) 12 GB Phase 3b HIR worker RSS attribution.
