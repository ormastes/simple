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
