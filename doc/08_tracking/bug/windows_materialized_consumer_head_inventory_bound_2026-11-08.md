# Windows materialized consumer rejects the full tracked HEAD inventory

Status: closed (fixed) — verified on GH Actions `platform-wide-rc.yml` run `50833650081` job `156920840601` (2026-12-22; `doc/08_tracking/evidence/goal_win_ci_50833650081_closures_2026-12-22.md`).

At frozen source `5fffbebf99d651e86fc3e57e2089537250916004`, canonical MSVC
seed-refresh attempt4 stopped before Cargo with `stage3-materialized-consumer:
command.io`. The standalone materializer had passed: 65 records, 61 conversions,
four exact allowlisted pending tool/skill links and zero failed records.

The consumer's exact `git ls-tree -rz -r --full-tree HEAD` output measured
16,851,602 bytes. Its ordinary command reader admitted at most 16,777,216 bytes,
so this valid inventory exceeded the limit by 74,386 bytes. The asynchronous
reader raised `bound.command-output`; the command coordinator hid that cause
behind `command.io`. Neither missing links nor unavailable MSVC caused this exit.

The repair gives only tracked-tree enumeration a separate 64MiB output limit.
Ordinary command stdout and all stderr remain bounded at 16MiB. Existing entry,
time and aggregate input budgets remain enforced. Asynchronous I/O failures now
name the stream and preserve the actual cause. No input validation is bypassed.

`scripts/check/check-materialized-consumer-output-bounds-windows.ps1` extracts
the complete production C# consumer and executes real subprocess fixtures:

- A valid 130,000-row inventory above 16MiB parses through `HeadLinks`.
- An ordinary 17MiB output fails the existing 16MiB bound.
- A tree output of 64MiB plus one byte fails the separate finite tree bound.
- A real command exit42 remains a command failure.

All four focused cases passed on Windows. Retained evidence is outside mutable
worktrees at `D:/dev/msvc-bootstrap-evidence-20261108/`, including
`canonical-msvc-seed-full-checkout-20261108/canonical.env`, its command log,
`full-checkout-links.env` and `consumer-inventory-overflow.sdn`. The focused
regression log is `D:/dev/materialized-consumer-bounds-20261108-validation.txt`.

Removal check: a newly frozen source including the reviewed repair must pass
the canonical native materialized consumer and reach the actual MSVC seed
compiler invocation. A passing focused fixture alone does not close this bug.

## Verification

Verification: `sh scripts/check/check-materialized-consumer-output-bounds-windows.shs` (pure .shs; supersedes `check-materialized-consumer-output-bounds-windows.ps1`, which stays only because sealed bug-DB rows still cite it). It extracts the production C# consumer from `scripts/check/lib/bootstrap-stage3/authority.shs`, compiles it with .NET Framework `csc.exe` and runs the four real-subprocess fixtures (valid >16MiB inventory, ordinary 16MiB bound, 64MiB tree bound, real exit 42). ERROR (not PASS) off Windows. Self-test (also proves a 16MiB tree bound is caught): `sh scripts/check/check-materialized-consumer-output-bounds-windows.shs --selftest`.

## 2026-12-18 qsw-w3 Windows x86_64 Verification

- Source `73f0988046b5c4aefeb3a17ef86b062f875af4df` (rebased onto `4dfa6b982382`).
- `sh scripts/check/check-materialized-consumer-output-bounds-windows.shs --selftest`: `PASS - 2 selftest fixture(s) checked` (`exit 0`).
- `sh scripts/check/check-materialized-consumer-output-bounds-windows.shs`: `PASS - valid >16MiB inventory, ordinary bound, tree bound and real exit42 failure (OK 4 0)` (`exit 0`).
- Kept `verification_pending` per `blk_w2_canonical_msvc_consumer`.

## 2026-12-22 Closure Verification (`platform-wide-rc.yml` run `50833650081`, job `156920840601`)

- Frozen `headSha`: `4af595689489deda85d34081f67395cbf5f31844` (zero diff vs `HEAD` in `scripts/bootstrap/bootstrap-from-scratch.sh`, `scripts/bootstrap/bootstrap-materialized-startup.shs`, and `scripts/check/lib/bootstrap-stage3/authority.shs`).
- Cold-start bootstrap (`SIMPLE_BOOTSTRAP_LIVE_TREE=1`) unconditionally ran `bootstrap_materialized_startup` -> `bootstrap_stage3_materialized_git_state` (`>/dev/null`) -> `[Stage3MaterializedConsumer]::Run()` -> `HeadLinks` -> `git ls-tree -rz -r --full-tree HEAD` under `MaxTreeOutput = 64 * 1024 * 1024`.
- Log L1611 (`2026-12-21T16:44:30.0634387Z`): `Windows materialization receipt verified: /d/a/simple/simple/build/platform-rc/cold-start-bootstrap/materialized-links/windows-materialized-links.2035.env` (~14.1s after `materialize-symlinks-windows: created=56`).
- Log L1633-L1640 (`2026-12-21T16:45:04.826Z` - `17:01:17.859Z`): reached Cargo and completed Rust seed build (`event=step name=cargo-build-or-skip elapsed_s=973`).
- Closed (fixed) in `doc/08_tracking/bug/db/windows_materialized_consumer_head_inventory_bound_2026-11-08.sdn` (`doc/08_tracking/evidence/goal_win_ci_50833650081_closures_2026-12-22.md`).

## 2026-12-18 Lane B Re-verification (`7778627fef16`)

- `sh scripts/check/check-materialized-consumer-output-bounds-windows.shs --selftest`: `PASS - 2 selftest fixture(s) checked` (`exit 0`).
- `sh scripts/check/check-materialized-consumer-output-bounds-windows.shs`: `PASS - valid >16MiB inventory, ordinary bound, tree bound and real exit42 failure (OK 4 0)` (`exit 0`).
- Kept `verification_pending` per `blk_w2_canonical_msvc_consumer`.

## 2026-12-22 Closure Verification (`platform-wide-rc.yml` run `50833650081`, job `156920840601`)

- Frozen `headSha`: `4af595689489deda85d34081f67395cbf5f31844` (zero diff vs `HEAD` in `scripts/bootstrap/bootstrap-from-scratch.sh`, `scripts/bootstrap/bootstrap-materialized-startup.shs`, and `scripts/check/lib/bootstrap-stage3/authority.shs`).
- Cold-start bootstrap (`SIMPLE_BOOTSTRAP_LIVE_TREE=1`) unconditionally ran `bootstrap_materialized_startup` -> `bootstrap_stage3_materialized_git_state` (`>/dev/null`) -> `[Stage3MaterializedConsumer]::Run()` -> `HeadLinks` -> `git ls-tree -rz -r --full-tree HEAD` under `MaxTreeOutput = 64 * 1024 * 1024`.
- Log L1611 (`2026-12-21T16:44:30.0634387Z`): `Windows materialization receipt verified: /d/a/simple/simple/build/platform-rc/cold-start-bootstrap/materialized-links/windows-materialized-links.2035.env` (~14.1s after `materialize-symlinks-windows: created=56`).
- Log L1633-L1640 (`2026-12-21T16:45:04.826Z` - `17:01:17.859Z`): reached Cargo and completed Rust seed build (`event=step name=cargo-build-or-skip elapsed_s=973`).
- Closed (fixed) in `doc/08_tracking/bug/db/windows_materialized_consumer_head_inventory_bound_2026-11-08.sdn` (`doc/08_tracking/evidence/goal_win_ci_50833650081_closures_2026-12-22.md`).
