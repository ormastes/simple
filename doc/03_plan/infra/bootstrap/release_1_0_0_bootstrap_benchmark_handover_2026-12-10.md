# Release 1.0.0 bootstrap and benchmark handover

**Date:** 2026-12-10 (KST)
**Target:** `release/1.0.0`; observed release tip `f50d82da27959748e66221c4288e6fb225e1e53b` at handover preparation.
**Status:** BLOCKED on stable host ownership / new compiler qualification; release publication disabled.
**Owner:** next bootstrap operator; merge and release admission remain separate responsibilities.

## Purpose and stopping rule

Continue the interrupted campaign, not a new speculative bootstrap. Obtain a real Phase 2 compiler and compiled Hello executable from the alias-corrected lineage; on that evidence, advance Phase 3, full CLI/test runner, and matched performance verification. Do not declare a release admitted or publish it from this plan. Read [the existing release redesign plan](bootstrap_redesign_release_1_0_0_2026-12-06.md), [bootstrap failure collection](../../../07_guide/tooling/bootstrap_failure_collection.md), and [native staging](../../../07_guide/tooling/bootstrap_native_staging.md) before starting.

The old rollout `01a24dd4` consumed 311M input tokens and must never be resumed. The scoped successor `01a25980-9c2c-7722-8d6b-aac1a7453416` preserved evidence but exhausted its bounded recovery path. Start a fresh, narrow task from this file and the campaign ledger. Do not replay green checks or poll indefinitely. One terminal observation per attempt; use durable receipts and actual process handles, finite timeouts, and at most six verify/fix cycles per feature including prior attempts. No restart on unchanged failure; no reset of the counter by moving worktrees.

## Evidence map and immutable lineage

Host-local files are evidence references, not repository-distributed artifacts. Obtain the evidence bundle from its owner before operating on another host; validate recorded digests and do not substitute a seed executable or stale binary for a claimed generation.

| Item | Identity / location |
|---|---|
| Campaign ledger | `C:/dev/simple-bootstrap-evidence-20261207/campaign.sdn` |
| Frozen alias-corrected Phase 2 source | `C:/dev/simple-release-r100-storage-20261208`, commit `d9cfef023307da09fc90628b2b69fe8c00a7822d` |
| Phase 1 predecessor | `build/ladder/in/windows-x86_64-p1/simple.exe` and `build/bootstrap/stage1/simple.exe` within frozen source; SHA-256 `63bce82fe6d8de8f723fd9c66d47985fd67cb1fab2098ffb57f1ee1937c8d234` |
| Earlier qualified P2 | source `6e4a8c1b387aebfdd9e78d65e7d07716ecba6762`; executable SHA-256 `c24c635d642f673e6c9ec19f9999e9f5921b03a210a3526260b4b94460bf7957`; real Hello exit 0 |
| Archived sibling P2 | `sibling-p2-qualified-20261209/`; source `8c263e3bf45246f6cdd74bcd4d5a628aa6a9137a`; executable SHA-256 `4aaa860e5d59895f1acd0427bb22c7f981d1e237aee6f35f085112788c3ffea9`, 62,123,520 bytes; `provenance.sdn`, `SHA256SUMS`, `hello/`, `receipts/` |
| Reusable private cache | frozen source `build/ladder/cache/phase2/default/` and `build/ladder/cache/runtime-objects-v1/`; preserve under sole writer ownership |
| Failed Phase 2 receipts | evidence root `alias-terminal-20261209/`, `alias-batch4-terminal-20261209/`, `alias-isolated-terminal-20261210/` |
| Monitored recovery scripts | evidence root `sibling-p2-20261208/build-alias-batch4.sh`, `build-alias-isolated.sh`; `host-resource-monitor.ps1` (syntax + one sample PASS) |
| Earlier Phase 3 source and evidence | `C:/dev/simple-release-r100-p3-20261208`; evidence root `local-p3-20261208/` |
| Benchmark driver and receipt | evidence root `perf-resume-driver-20261209/measure.py`, `perf-resume-sibling-go-20261209/results/measure.sdn` and `host-load-correction.sdn` |

The archived sibling is genuinely qualified for P2 Hello (MIR 1,689 PASS / 0 FAIL; watchdog 0, quiescent, peak RSS 17,552,008 KiB). Its full CLI/SSpec and Phase 3 are **not** qualified. The newer alias-corrected `d9cfef` has not produced a usable compiler; do not conflate the two. Prior P3 attempts exposed SCV generation/envelope drift, a serial fallback reaching the 24 GiB RSS cap, and a HIR worker failure before claims. Retain their receipts; never reduce source authority or claim a fallback as success.

## Last terminal failures and host reservation

| Attempt | Authoritative evidence | Disposition |
|---|---|---|
| Batch 8 alias sibling | 1,209 HIR / 1,208 MIR passes, 1,106 new verified object rows (80,572,090 bytes); 481 remaining; allocation failure, exit 1, quiescent | Preserve cache; no compiler |
| Batch 4 continuation | exit 1, quiescent; peak build RSS 8,719,868 KiB, job commit 8,994,516 KiB; allocation and `MoveFileExW` error 1450 | No handoff; resource pressure investigation |
| Independently monitored batch 4 | exit 1; build RSS 1,101,492 KiB, job commit 1,098,336 KiB; host monitor first available RAM 50,264 MiB, last 536 MiB; global commit 96,429,338,624 / 96,495,063,040 bytes, independent `seed.exe` PID 23412 private 80,597,229,568 bytes in 105 s | External resource exhaustion directly demonstrated; no handoff; no identical retry |

The worker-reported ~59–60M KiB "peak commit" is inferred from system commit headroom change, not the worker's private allocation. Use the Windows Job Object's scoped peak plus the independent host sampler. The stored SCV inventory contains 19,775 rows with SHA-256 `71cca143499643d993354cf4ba5538f7df00d2c700a892f977efab960f9f3f17`, matching its immutable provenance; no persistent inventory corruption established.

Last host observation: no compiler process, about 43.7 GiB available physical memory, 51.3 GiB virtual headroom, C: ~392 GiB free. An idle snapshot is not a reservation. Before a new attempt explicitly reserve the host/window with the operator and affected session owners (or use an isolated host); do not terminate unrelated work. Start only if system-wide commit, RAM, disk and pagefile have adequate sustained headroom, no competing compiler, and the frozen cache has no writer. Record available resources and running owners. If reservation cannot be confirmed, leave BLOCKED; do not repeatedly queue attempts.

## Finite dependency schedule

| Row | Dependency | Required action and evidence | State at handover |
|---|---|---|---|
| R0 | none | Confirm host reservation or allocate equivalent isolated host. Verify exact source, predecessor bytes, runtime/toolchain, cache owners, and sufficient system headroom. Fetch release and main once and compare frozen source read-only. Record selected reviewed fixes; no automatic backports. | BLOCKED |
| R1 | R0 | Reconcile failed-attempt budget with owner; a new attempt must have materially changed isolation, not merely idle RAM. Use existing build script as a recipe, fresh attempt ID/output/receipt and sole compatible cache writer; one actual worker, batch 4, 2 backend threads, 24 GiB RSS guard, 12h deadline, independent sampler. Stop on competing commit pressure, no durable progress at 4h, allocation failure, or terminal deadline; clean up only the owned job. | Pending |
| R2 | R1 | Check terminal exit and quiescence, actual 1,689-module inventory (or authenticated updated inventory), all object/capsule digests and negative cases. Require exact new compiler to compile Hello and execute output (`phase-ladder-2-ok`, exit 0); archive compiler + input/output hashes, native logs and receipts. | Pending |
| R3 | R2 | Run authenticated seven-module ordinary/file-worker route with real output, including semantic aliases and exact closure evidence. Test shared named-module cache across SCV generations and a changed source: stable map generation hits, changed owned source misses, unchanged modules hit, byte/output parity with cold build; prevent false restores. | Pending |
| R4 | R2 | Use qualified new P2 as exact P3 producer in separate frozen worktree/private cache, clean admitted environment, actual per-file route and bounded resource monitor; no hidden serial fallback or seed substitution. Retain failed queues and actual HIR/MIR claims. Require P3 real Hello and terminal artifact. | Pending |
| R5 | R4 | Build full CLI and test runner, run real native SPipe assertions and required compiler/lib/MCP/LSP checks (see AGENTS.md), whole interpreter suite, required smoke and verify gates; save positive counts and actual outputs. | Pending |
| R6 | R2 | After qualification and when host is quiet, run matched ordinary cold/warm/edited plus fresh-app warm-library benchmark with isolated caches, same host/toolchain/threads, exact producer hashes and actual output validation; no overlap with R4 if memory is constrained. | Pending |
| R7 | R3–R6 | Review exact candidate, all failures and coverage; renew required receipts on current release source. Verify PASS precedes protected immutable candidate admission. Promotion uses exact existing bytes; publication/tagging separately authorized. | Pending |

Do not claim final release readiness from R2 alone. R3 and R6 are separately meaningful; do not duplicate previously green unchanged rows. A provisional lineage can advance after real Hello, but remains unadmitted until full gates pass. Use finite dependency scheduling and only independent safe parallel work with private caches.

### Build and monitor recipe

The frozen recipe binds GNU Windows ABI, LLVM 23.1.7, exact predecessor and toolchain hashes, `SIMPLE_FILE_WORKERS=1`, `SIMPLE_FILE_WORKER_BATCH=4`, `PHASE_LADDER_SELFHOST_THREADS=2`, 8 GiB reserve, 12 GiB cache limit and 24 GiB watchdog ceiling. Read the saved script rather than copying an unchecked environment. Keep its frozen path and original cache identity for a same-source continuation; for different source or tool bytes, derive new immutable identities and explicit cache compatibility/invalidations. Do not reuse the terminal receipt filename or overwrite an archived handoff.

Start independent monitor (from evidence root; select a fresh path and the actual owned build root PID):

```powershell
powershell -NoProfile -File .\host-resource-monitor.ps1 `
  -OutputCsv .\<attempt>-host.csv -DurationSeconds 43200 `
  -IntervalSeconds 10 -RootPid <owned-build-root-pid>
```

Capture commit limit/total, available RAM, paged/nonpaged pools, pagefile, disk free, top private processes and owned tree. The monitor observes; the build watchdog enforces its job RSS/time limit. Assign an operator to stop the owned job safely if independent pressure threatens host stability. Use actual job/terminal receipt, not a parent process's idle state. Record net new committed object rows, artifact bytes, elapsed time and peak RSS/commit on each finite checkpoint. No raw whole-tree repeated scans.

## Benchmark acceptance and existing evidence

The matched loaded-host comparison ran 33 actual outputs (11 each) using old P2, archived sibling P2, and Go 1.27.4; all output checks passed. `host-load-correction.sdn` corrects the initial idle label, so these are diagnostic—not quiet-host final qualification.

| Ordinary Hello metric | Old P2 | Archived sibling P2 | Go |
|---|---:|---:|---:|
| Cold (s) | 24.127 | 27.103 | 15.728 |
| Warm median (ms) | 617.2 | 347.6 | 413.6 |
| Edited median (ms) | 656.4 | 964.4 | 435.6 |

The sibling meets the 500 ms unchanged warm target and is ~16% faster than Go in that condition; 200 ms stretch and edited-source goal remain unmet. A previous ordinary match measured 544.3/323.1 ms old/new warm (five exact restores each) and 646.3/1,060.7 ms edited. Cold and edited Go parity are not demonstrated. Fresh-app warm-library reuse remains unverified: exact whole-artifact restore is not proof of per-module library cache reuse.

After R2, bind the new producer digest from its independent R2 receipt (do not derive an asserted expected digest solely from the candidate under test). In a quiet window, use `perf-resume-driver-20261209/measure.py --candidate <archived-qualified-exe> --candidate-sha <R2-expected-sha256> --source-sha <exact-source> --host-load idle_after_phase2 --output <new-results-directory>`. Confirm load throughout; if it changes, preserve original measurement plus correction and do not qualify it as idle. Require one cold and five alternating warm and five unseen same-size edited trials per producer, actual Hello, source/edit and cache hit evidence, elapsed/RSS/storage endpoints. Track unchanged <500 ms (stretch <200 ms), changed-app warm-library reuse, and match/beat Go under equivalent cache conditions. If unmet, isolate hot paths with the landed opt-in timing spans, then propose measured, semantics-preserving fixes; no synthetic PASS or cache-policy shortcut.

## GitHub status and handover admission

- Hosted Windows GNU `47919280940`: terminal timeout; 609 named cache rows (+51), no handoff. Prior exact-source restore evidence retained. Do not dispatch a redundant hosted run.
- Hosted Windows MSVC crash-capture rerun `47900318993` (source `aca9ab27a057d09d32372686656f37038ecac403`) was still queued with zero jobs at handover. Its predecessor `47833123523` failed with `simd_crypto` worker access violation. Observe the existing run when provider creates jobs or reaches terminal state; no duplicate dispatch and no WER claim until actual capture.
- PR #15302 stabilized SCV storage identity; #15349 carried annotation remediation; #15583 carried alias fallback fix; #15648 added opt-in direct-warm timing. #15647 (authenticated alias-map optimization) was originally held for native evidence; GitHub now reports **MERGED**, head `f394db55f48c9bdb00eee7653c2fad6d96e4f5d9`. Merge status does not prove the pending native generation/edit parity. Review exact current release contents and avoid duplicate PRs; frozen `d9cfef` does not include this newer optimization.
- Use isolated work branches/outputs and protected PR workflow. Before release admission, verify exact source, required native/core/MCP/SPipe gates, full-suite result, review and candidate receipts against current release head. No automatic backport, direct protected push, tag or publication; no source-only admission.

**Completion:** R0–R7 have real terminal evidence, with no required FAILED/BLOCKED rows, and all benchmark targets explicitly met or changed by the authorized owner through recorded acceptance. A plan or merged documentation PR is handover only, not release admission. If stable host ownership remains unavailable, resume only after external change; stop instead of re-entering the prior runaway cycle.

## Current-host audit (2026-12-10, `aarch64` Linux)

- Checked on `Linux thor aarch64` against `origin/release/1.0.0` (`484ab40fd88`, `0` behind `origin/main`): `fast-verify-bootstrap-scripts.shs` (`PASS`), `run-with-job-memcap.shs --selftest` (`PASS`), `check-bootstrap-stage2-sanity-environment.shs` (`PASS`), `direct-env-runtime-guard.shs --working` (`PASS`), `doc/06_spec` `.spl` count (`0`), `bin/local/simple` Hello World (`PASS`), and `check-bootstrap-preflight.shs` (`cargo`/`disk`/`markers` ok; `seed-banner`/`blocker-probe` failed because deployed `bin/simple` is Stage-3 `simple-bootstrap 1.0.0-rc.1`).
- GitHub runs checked without duplicate dispatch: `47919280940` (`completed/failure`), `47900318993` (`queued`, `jobs: []`).
- Windows `R0`–`R7` remains `BLOCKED` off the reserved Windows host and without the host-local evidence bundle (`d9cfef02...`, `8c263e3b...`, `C:/dev/simple-bootstrap-evidence-20261207/`, `perf-resume-driver-20261209/measure.py`). Tracked in `doc/08_tracking/todo/todo_db.sdn` (`TODO 1136`, `TODO 1137`) and [release_1_0_0_bootstrap_benchmark_handover_remaining_2026-12-10.md](../../../08_tracking/todo/release_1_0_0_bootstrap_benchmark_handover_remaining_2026-12-10.md).

## 2026-12-11 Addendum — Plan 4 Common Linux Bootstrap Coordination

Common Linux `x86_64` bootstrap execution (`76` open records pinned at `7dfdc5d890`, synced to `f53641eedff`) is coordinated separately from Windows `R0`–`R7` via [Plan 4 Decision Plan](../../release/1.0.0/plan4_common_bootstrap_linux_plan_2026-12-11.md), [Plan 4 Carbon Review & Replan](../../release/1.0.0/plan4_common_bootstrap_linux_carbon_review_replan_2026-12-11.md), and [Plan 4 Carbon Detail Design v1](../../../05_design/infra/plan4_common_bootstrap_linux_carbon_design_2026-12-11.md). Cross-host items (including Windows cold-init verification for `windows_scv_inventory_cold_init_memory_2026-11-07`) preserve primary Plan 4 ownership while delegating host-specific runs to platform owners.

