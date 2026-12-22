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
   row is about 19.5 h. The cost is repeated per-round setup (TODO 881), so the
   time limit is not the defect.
2. **The CS specs do not need the full CLI to execute.** The runner has a much
   smaller closure: `test_runner_build` passed in 667 s on 2026-12-05. An admitted
   Stage 2 compiler (`/tmp/local-builds/cold-start/stage3/aarch64-unknown-linux-gnu/stage2-admitted/simple`,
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
| C1 | Build the test runner with the admitted Stage 2 compiler. Run the offline CS groups `dashboard pty hooks delivery` (14 specs, 89 declared examples). Fix the defects found. | Every spec has an executed / failed / blocked count with binary sha and commit. Failures are fixed or filed. |
| C2 | TODO 881: keep the decoded SCV snapshot and closure across worker rounds, or otherwise remove the fixed per-round cost, within the existing RSS cap. | Failing spec first. Before/after s/module and RSS on the same binary route. Projected full row under 14,400 s; if not reached, the remaining gap is stated. |
| M1 | HLS #19495: replace the `.py`/`.sh` fixtures, resolve the `mod.spl` conflict, run the native build. | Measured segment GET time drives low→high→low. A misaligned rendition is rejected before payload fetch. |
| M2 | DASH #19499: finish the interrupted final replay. | The initialization-byte assertion returns, plus the earlier six-request and four-range match on the final head. |
| M3 | NVDEC #19500: diagnose exit 4 / exit 6 from the provider result and the packed-array boundary. **Six-cycle cap is used up: diagnosis only.** | Root cause with evidence, and a clang build. A new qualification cycle needs a changed hypothesis and a plan-log entry. |
| M4 | Browser paint #19461: shrink the spec's 829-module closure or build it natively. | At least one paint scenario runs, with pixel evidence. |
| M5 | CUDA #19458: retained owner or positive provider reconciliation for uncertain teardown, per #19469. | Lifecycle test passes, or the PR is closed as superseded by the detached path (#19497) with the bug left open. |
| Q | ARM64 qualification, then the dashboard harness. | **Blocked on C2.** One run only. |

Later backlog, not started here: ProRes 4444, DNxHR HQX/444, encode/export,
full-frame GPU parity, measured browser playback with audio, AMD Windows, Metal,
Ubuntu 26.04, SimpleOS, public and commercial streams.

## Order and landing

- Wave 1: C1, C2, and M1 then M2 in one agent (they share files). Wave 2: M3, M4,
  M5. At most 3 agents at once; other sessions build on this host.
- Land order: M1, M2, M4. All three rewrite `config/build/carbon_lib_packs.sdn`
  and its `.csm` seal, so two open reseals conflict by design. Rebase and reseal
  each one after the previous merge. M1 and M2 also share
  `src/lib/nogc_sync_mut/media/mod.spl`. C1, C2, M3 and M5 land independently.
- Every landing needs a Fable review of the exact head, and executed evidence.

## Lane rules

- New worktree under `/home/yoon/dev/`, new local branch from the PR head; push to
  the existing PR branch. Leave the Codex `/tmp` worktrees untouched.
- Failing test first. Commit before long runs. Stage explicit paths only.
- Every build or spec run goes through `systemd-run --user --scope -p MemoryMax=`
  with its own `SIMPLE_CACHE_SCOPE`. Record binary sha, wall time and peak RSS.
- Do not raise RSS caps or time limits to make a row pass.
- Do not weaken, skip or delete a failing example.

## Gates that need the user

| Gate | Why |
| --- | --- |
| Live provider group (1 spec, 5 examples) | Uses signed-in accounts and quota |
| Companion change in `ormastes/simple-browser` | Publishing approval is outstanding in the handover |

## Status board

| Lane | State | Owner | PR | Last evidence |
| --- | --- | --- | --- | --- |
| C1 | ready | - | - | 0 examples executed |
| C2 | ready | - | - | 233/4,482 modules in 3,655 s |
| M1 | ready | - | #19495 | source review passed; no execution |
| M2 | ready | - | #19499 | timing spec 1/1; final replay interrupted |
| M3 | ready (wave 2) | - | #19500 | C readback matched; hosted run exit 4 |
| M4 | ready (wave 2) | - | #19461 | 129/829 modules at 900 s |
| M5 | ready (wave 2) | - | #19458 | AOT built; no dispatch |
| Q | blocked on C2 | - | - | stopped in preflight |

## Log

- 2026-12-22 13:04: plan written, evidence copied, CS handover added to the branch.
