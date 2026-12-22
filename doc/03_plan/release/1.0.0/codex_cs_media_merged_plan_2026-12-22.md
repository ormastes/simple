# Merged plan: CS multi-CLI monitoring + media codecs (2026-12-22)

Continues two Codex sessions, both stopped at the user's request at 12:52 KST on
2026-12-22. This file is the live status board. Update the board and the log on
every lane state change.

| Source session | Handover |
| --- | --- |
| CS multi-CLI (Claude, Codex, Kimi, agy progress monitoring) | [handover](../../../08_tracking/handover/cs_multi_cli_release_1_0_0_2026_12_22.md) |
| Media codecs (ProRes, DNxHR, adaptive VOD, SIMD/GPU/driver) | [handover](media_codec_handover_2026-12-22.md), [restart notes](media_codec_resume_2026-12-22.md) |

- Base: `release/1.0.0` at `2826e735133`.
- Plan worktree: `/home/yoon/dev/simple-codex-merged-20261222`, branch `work/codex-merged-plan-20261222`.
- Evidence copied out of `/tmp`: `/home/yoon/dev/codex-merged-evidence-20261222/{cs,media}`.
- **The lanes below are now owned by the Claude session.** Do not resume either
  Codex goal while they are active: both would edit the same PR branches.
- Not in scope: the Dec 11 `simple-codex-*` lib-split worktrees; PRs #19471 and
  #19472 (the media session only listed them; another session owns them).

## Corrections to the handovers

1. **Repeating the ARM64 qualification unchanged cannot pass.** In the timed-out
   run, `compiler_cli_build` claimed 233 of 4,482 HIR modules in 3,655 s (57
   rounds of about 4 modules, about 64 s each). #19467 raises that row's limit to
   14,400 s, which covers about 900 modules. A linear projection for the whole
   row is about 19.5 h, and it is a lower bound: mean round time rose from 41.7 s
   (rounds 2-29) to 56.2 s (rounds 30-57). Most of the cost is work repeated every
   round (TODO 881): unit parse 41 %, HIR 15 %, MIR 12 %, load_sources 11 %,
   outside the round timers 18 %.
2. **The CS specs do not need the full CLI to execute.** The runner
   closure is 1,304 modules today (the 667 s pass on 2026-12-05 was for about 240),
   so at batch 4 it is about 326 rounds, 4-5 h. Build it outside the verifier
   wrapper with a larger batch. An admitted
   Stage 2 compiler (copied to `/home/yoon/dev/codex-merged-evidence-20261222/stage2-fa574743/stage2-admitted/simple`,
   sha256 `fa574743...`) can build it. This gives real executed results, labelled
   **diagnostic**. It does not replace qualification. On that binary `simple test`
   exits 2 (slim core, no bundled runner), and running the runner from source did
   not finish loading in 100 s, so build the runner natively first.
3. **Two media PRs break repo rules as written.** #19495 adds `origin.py` and
   `run.sh` (only `.spl`/`.shs` allowed). #19500 states its C provider was
   compiled with GCC (clang only).

## Lanes

| Lane | Work | Done when |
| --- | --- | --- |
| C1 | Build the test runner with the admitted Stage 2 compiler. Run the offline CS groups `dashboard pty hooks delivery` (14 specs, 89 declared examples). Fix the defects found. | Every spec has an executed / failed / blocked count with binary sha and commit. Failures are fixed or filed. The missing test dispatch in the full-tools CLI (CS handover step 4) is confirmed and fixed or filed. |
| C2 | TODO 881: remove per-round parse, load and decode cost within the existing RSS cap. In order: (1) fit round time = a + b*batch, no code change; (2) run rounds in-process (mode `all` exists) with a memo for decode, closure and parsed summaries, and an RSS-triggered recycle to the subprocess path; (3) two workers only if the cap allows. | The a + b*batch fit first. Failing spec before the change. Before/after s/module and RSS on the same binary route. Projected full row under 14,400 s; if not reached, the remaining gap is stated. |
| M1 | HLS #19495: replace the `.py`/`.sh` fixtures, resolve the `mod.spl` conflict, run the native build. | Measured segment GET time drives low→high→low. A misaligned rendition is rejected before payload fetch. |
| M2 | DASH #19499: finish the interrupted final replay. | The initialization-byte assertion returns, plus the earlier six-request and four-range match on the final head. |
| M3 | NVDEC #19500: diagnose exit 4 / exit 6 from the provider result and the packed-array boundary. **Six-cycle cap is used up: diagnosis only.** | Root cause with evidence, and a clang build. A new qualification cycle needs a changed hypothesis and a plan-log entry. |
| M4 | Browser paint #19461: shrink the spec's 829-module closure or build it natively. | At least one paint scenario runs, with pixel evidence. |
| M5 | CUDA #19458. **Decided (Fable): superseded by the merged detached path #19497.** The owner design in #19469 is still undecided. | Closed. Bug `cuda_session_unconfirmed_retirement_owner_2026-12-22` stays open. |
| Q | ARM64 qualification, then the dashboard harness. | **Blocked on C2.** One run only. |

Later backlog, not started here: ProRes 4444, DNxHR HQX/444, encode/export,
full-frame GPU parity, measured browser playback with audio, AMD Windows, Metal,
Ubuntu 26.04, SimpleOS, public and commercial streams.

## Order and landing

- Wave 1: C1, C2, and M1 then M2 in one agent (they share files). Wave 2: M3, M4.
  At most 3 agents at once; other sessions build on this host.
- Land order: M1, M2, M4. All three rewrite `config/build/carbon_lib_packs.sdn`
  and its `.csm` seal, so two open reseals conflict by design. Rebase and reseal
  each one after the previous merge. M1 and M2 also share
  `src/lib/nogc_sync_mut/media/mod.spl`. C1, C2, M3 and M5 land independently.
- Every landing needs a Fable review of the exact head, and executed evidence.

## Lane rules

- Work from the preserved branch in a new worktree under `/home/yoon/dev/`. Another
  session closes draft PRs after about 1 h, so do not rely on drafts: open a
  non-draft PR only after executed evidence and the Fable review. Fix a failing
  `Code Idiom & Structural Ratchet Gates` check first. Leave the Codex `/tmp` worktrees untouched.
- Failing test first. Commit before long runs. Stage explicit paths only.
- Every build or spec run goes through `systemd-run --user --scope -p MemoryMax=`
  with its own `SIMPLE_CACHE_SCOPE`. Record binary sha, wall time and peak RSS.
- Preserve the build memory reserve. `build refused ... below the reserve` means
  wait and retry, never lower it.
- C2 timings: record host load, or run them while no other lane builds.
- One GPU job at a time on the single GB10.
- Do not raise RSS caps or time limits to make a row pass.
- Do not weaken, skip or delete a failing example.

## Gates that need the user

| Gate | Why |
| --- | --- |
| ARM64 qualification run (Q) | CS handover step 1 requires new authorization |
| Live provider group (1 spec, 5 examples) | Uses signed-in accounts and quota |
| Companion change in `ormastes/simple-browser` | Publishing approval is outstanding in the handover |

## Status board

| Lane | State | Owner | PR | Last evidence |
| --- | --- | --- | --- | --- |
| C1 | in progress | Opus agent | - | 0 examples executed |
| C2 | in progress | Opus agent | - | 233/4,482 modules in 3,655 s |
| M1 | review changes in progress | main session | #19495 @ `67231a1ae72` | Fable: APPROVE WITH CHANGES; adding lowest-rendition fallback, then a new 39-request replay |
| M2 | in Fable review | Opus agent | #19499 @ `7a56814b79a` | agent-reported: replay exit 0, six requests, four sample ranges, init-byte assertion passed; SSpec not run |
| M3 | in progress | Opus agent | #19500 | C readback matched; hosted run exit 4 |
| M4 | ready (wave 2) | - | #19461 closed; `work/browser-local-prores` @ `ab240c9d5ff` | 129/829 modules at 900 s |
| M5 | closed: superseded by #19497 | - | #19458 closed | detached path matched 65,537 samples |
| Q | blocked on C2 | - | - | stopped in preflight |

## Log

- 2026-12-22 13:04: plan written, evidence copied, CS handover added to the branch.
- 2026-12-22: Fable review: APPROVE WITH CHANGES. All changes applied. M5 closed as superseded.
- 2026-12-22: wave 1 started (C1, C2, M1+M2).
- 2026-12-22 13:33: M1 pushed at `67231a1ae72`, sent to Fable review. M2 started. Landing needs a re-merge and reseal of carbon_lib_packs.
- 2026-12-22 13:35: user directed landing M1 (#19495), then M2 (#19499), each after its Fable review.
- 2026-12-22 13:37: user directed landing C1 and C2 too, each after its Fable review.
- 2026-12-22 13:52: M1 Fable review: APPROVE WITH CHANGES. A segment slower than every declared rate made the next request fail; fix under test.
- 2026-12-22 13:52: M2 pushed at `7a56814b79a`, sent to Fable review. M3 diagnosis started.
