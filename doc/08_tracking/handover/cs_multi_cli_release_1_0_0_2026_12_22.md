# CS multi-CLI progress monitoring handover

**Stopped at the user's request on December 22, 2026.** The monitoring fixes landed on `release/1.0.0`. End-to-end behavior for Claude, Codex, Kimi, and agy remains unverified. Zero dashboard, PTY, or live-provider examples ran in either qualification attempt described here.

## Landed changes

| Change | Evidence |
| --- | --- |
| Dashboard monitoring, approval isolation, hook queue handling, and local POSIX smux Claude checkpoint recovery | [Canonical #63](https://github.com/ormastes/simple-caret-suite/pull/63), [release #19406](https://github.com/ormastes/simple/pull/19406) |
| Four-target per-worker compiler batch limit | [#19093](https://github.com/ormastes/simple/pull/19093) |
| Scale default verifier timeouts when the wrapper reduces worker count. Focused worker and explicit override cases passed. | [#19467](https://github.com/ormastes/simple/pull/19467) |
| Preserve an earlier timeout from the same invocation and candidate when a run is interrupted. All 13 interruption fixtures passed. | [#19468](https://github.com/ormastes/simple/pull/19468) |
| Fix the preflight test harness so the injected failure reaches the verdict assertion. Focused fixture passed. | [#19493](https://github.com/ormastes/simple/pull/19493) |

## Qualification evidence

The earlier ARM64 attempt in `/tmp/cs-qualified-1222` admitted a Stage 2 compiler. The full CLI build exceeded its 3,600-second budget and recorded status 124 after 3,655 seconds, with 3,436,680 KiB peak RSS for that row. A later TERM ended the campaign. The CLI and test runner pair never qualified. The row receipt is under `build/cs-phase2/stage2-compiler-tests/aarch64-unknown-linux-gnu/verification/summary.env`. Bootstrap TODO #881 remains open. Its acceptance criterion requires the full CLI build to finish within its time limit.

The post-fix run pinned commit `857801fae0d129a21623ec0e54a77d136099ef71` in `/tmp/cs-arm64-release-1222`. It started at 12:46:42 KST and stopped at 12:53:05 KST during bootstrap preflight, before the Stage 2 CLI build. Exit 143 records the requested stop. This run gives no pass or fail verdict on the timeout fix. The queued dashboard launcher also stopped. Local evidence is in `build/cs-results/{source,started,finished,phase2.exit,phase2.log,monitor.log}` under the run directory.

## If work resumes

1. Obtain new authorization for a qualification run. Preserve both run directories and use fresh output. Capture the source commit, CLI build row, and qualified CLI and runner receipts.
2. The local prepared harness is `/tmp/cs-arm64-release-1222/build/cs-results/run_dashboard.py`. It is tied to the run worktree and its receipts. Inspect its paths before using it with a future run.
3. After successful qualification, the harness groups are `dashboard pty hooks delivery live` (15 specs, 94 declared examples). Record executed, blocked, and failed counts separately. Only the live group exercises the real providers. All four executables resolved on PATH. Authentication and quotas were never exercised.
4. If the CLI build times out again, retain per-row timing and RSS before changing policy. The earlier log showed 58 inventory decodes across a coordinator and 57 child rounds. Their contribution to wall time was not isolated. A separate source review found missing test dispatch in the full-tools CLI composition. The qualification gate calls the sibling runner directly and reaches that step only after the CLI builds.
