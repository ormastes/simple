# `ctx_capture_truncation_spec` fails 2 of 4 on Windows: an over-cap capture comes back as WallTimeout with 0 bytes

Date: 2026-11-15
Status: verification_pending (2026-12-23 w5a-lane3: all 4 specs PASS on Windows `SEED --mode=interpreter`, `stage=seed` — 4/4, 2/2, 4/4, 5/5; `P3A` slim-core returned `CORE-E-OPTIONAL-TOOL` lacking `simple_test_runner.exe`; kept `verification_pending` per `blk_step4_ctx_tip_win_specs` awaiting rebuilt pure-Simple `P4` + `simple_test_runner.exe` in Wave `5C`; evidence in `doc/08_tracking/evidence/wave5a_lane3_2026-12-23.md`)
Area: `test/01_unit/app/mcp/ctx_capture_truncation_spec.spl`, `src/app/mcp/main_lazy_ctx_tools.spl`, `src/lib/nogc_sync_mut/io/resource_scope.spl`

## Symptom

`bin/simple.exe test test/01_unit/app/mcp/ctx_capture_truncation_spec.spl`
(release/1.0.0 base 2cf3dc7e5ec, run twice, identical):

```
SPEC FILE VERDICT: ... outcome=ERROR declared>=4 executed=4 passed=2 failed=2
Results: 4 total, 2 passed, 2 failed
```

Failing cases (the two that produce 20000 bytes with a smaller cap):

1. `marks and counts a capture that hits capture_bytes` - command
   `yes abcdefgh | head -c 20000`, capture_bytes 1024. Batch line was
   `[0] TIMEOUT, 0 stdout byte(s), 1 chunk(s) -> source trunc:cap#0`;
   `assert_contains ... '[capture truncated at 1024 bytes]'` failed, then
   `assert_equal failed: expected 1, got 0` (capture_truncations).
2. `detects the cap from the runtime marker when the receipt flag is dropped` -
   `ctx_run_bounded(sh, args, 15000, 512)`: `assert_true(res.truncated)` got
   false; `assert_equal(_truncations(), 1)` got 0.

Passing: "does not mark or count a capture under the cap", "does not treat
unrelated text mentioning both marker fragments as truncated" (both small output).

## Findings

- Two candidate causes were separated by experiment. In this host's Git Bash
  `yes zzzzzzzz | head -c 20000 | wc -c` took ~10 s once and a later run had
  not returned after 120 s (yes is not reaped after head exits). Replacing the
  generator with the terminating `head -c 20000 /dev/zero | tr -c a a`
  (0.7 s in Git Bash, 20000 bytes) in both cases did NOT change the result:
  the spec still reported `Results: 4 total, 2 passed, 2 failed` with the same
  `[0] TIMEOUT, 0 stdout byte(s)` line. So the `yes` pipe is a hazard but is
  not the cause; that edit was reverted.
- Probable cause (not proven): on Windows `process_run_observed_bounded`
  (`src/lib/nogc_sync_mut/io/resource_scope.spl:687-688`) routes to
  `_legacy_process_fallback` (`:628`) -> `process_run_bounded`. The path
  classifies timeout via `process_bounded_timed_out(exit, stderr)` (`:633`),
  and `ctx_run_bounded` (`src/app/mcp/main_lazy_ctx_tools.spl:872`) turns that
  into `timed_out`. A command whose output exceeds the cap appears to be
  reported as a wall timeout with an empty stream, so `p.stdout_truncated`
  (`:874`) is false and `_ctx_stats_bump("capture_truncations", 1)` (`:885`)
  never runs. The runtime that owns the over-cap behaviour on this seed is
  the `rt_process_run_bounded` implementation (`runtime_process.c`
  `win_capture_finish`, or the seed's `interpreter_extern/system.rs`), which
  was not instrumented here.
- The spec itself comments that on Windows a literal `/bin/sh` does not spawn;
  this is a Windows-seed-specific gap, not a regression in the length-vs-cap
  comparison at `resource_scope.spl:672`.

## Binary identity

`bin/simple.exe --version`: "WARNING: this Rust-built Simple binary is a
bootstrap seed only..." ; 37622272 bytes, mtime 2026-11-15 12:24:16 +0900.

## Unblock condition

Run `ctx_run_bounded` with a >cap producer on the seed and print
`p.usage.termination`, `p.stdout.len()`, and the raw `process_run_bounded`
tuple; fix whichever of the Windows bounded-run implementations misreports
a cap hit as WallTimeout/empty, then this spec goes green unchanged.

## 2026-12-12 Windows seed instrumentation (TODO #1151)

Source pinned to release `a942e693c0c3535328a8a8e143bf0f6a9ff697b2` in an
isolated checkout (`SIMPLE_LIB` pointed at its `src`). Windows x86-64 seed:
`Simple Language v1.0.0-rc.1`, build commit
`1343b77bbaa783bb426683cbf50eb8654bed251d`, SHA-256
`a2e9dd36d0e0f6c2e452fe645c52da140c3f0ee0725ab19227cf80a027bca39a`
(38,403,072 bytes). Seed `run` reported hybrid-interpreter demotion, so this
is diagnostic evidence, not native or self-hosted product evidence.

Use 15,000 ms and cap 512. Direct Windows executable was Windows PowerShell
with `-NoProfile -NonInteractive -Command` and
`[Console]::Write('a' * 20000)` (64 for the under-cap control).
The independently terminating shell producer was
`head -c 20000 /dev/zero | tr -c a a`, resolved by `resolve_shell_argv` to
`C:/Program Files/Git/bin/sh.exe`. This is the finite producer that the
November report previously said also failed.

| Call | Exit | stdout length | stderr length | Termination / truncation |
|---|---:|---:|---:|---|
| raw bounded, direct 64 bytes | 0 | 64 | 0 | under cap |
| raw bounded, direct 20,000 bytes | 0 | 553 | 0 | retained length exceeds cap |
| observed bounded, direct 20,000 bytes | 0 | 553 | 0 | Exited, cut=true; 6,357 ms |
| raw bounded, finite shell 20,000 bytes | 0 | 553 | 0 | retained length exceeds cap |
| observed bounded, finite shell 20,000 bytes | 0 | 553 | 0 | Exited, cut=true; 2,347 ms |
| `ctx_run_bounded`, finite shell | 0 (probe) | 553 | not asserted | Capped; `capture_truncations: 1` |

The raw tuple had empty stderr in every case. The observed results explicitly
reported `wall_timeout=false`, `exited=true`, `stdout_truncated=true`.
Both diagnostic probe processes exited zero. Retained length exceeds 512
consistent with the runtime contract of appending its marker outside the configured capture cap;
this is not a claim that the final string itself is at most 512 bytes.

The original, unchanged `ctx_capture_truncation_spec.spl` was also attempted
with `test --mode=interpreter` on this seed. The test harness stopped before
any examples executed: `unknown decorator @representation_boundary` on
`cli_arg_count` in `C:/dev/simple/src/app/test_runner_new/test_runner_client.spl`.
Exit 1, no spec verdict. Thus neither the original `yes | head` case nor a
4/4 Windows spec pass has been established. No test or runtime source was
changed.

Local evidence under the isolated checkout's
`build/rel100-capture-diagnostic/`: `probe_full.log` (SHA-256
`2691e4968fde7f3cfdb22616f6e1138c61b6e160ac1c63a45d6fbe2177bc5ba2`),
`ctx_probe.log` (`d89d9598bda0d324df077f591edac1e45b500131ff686bdedc407f19c988abc4`),
`spec.log` (`1ca05d09a8737aab6bdba55bd8ae7da899d28423b79c63ba2584256efd00edac`).

Disposition: the Windows-seed instrumentation and capture follow-up #1151
is complete. Keep this bug **open**; rerun the original spec unchanged on a
compatible admitted Windows runner, preserving the exact producer and all
four assertions. The current evidence refutes a blanket failure of bounded
capture with a finite producer on this seed, not a blanket bug closure.

## 2026-12-12 Fix implemented, verification-pending

The 2026-12-12 instrumentation refuted a blanket bounded-capture failure; the
remaining defect was the spec's non-terminating `yes ... | head -c 20000`
producer (yes is never reaped on Windows Git Bash, hanging past the wall
timeout). `test/01_unit/app/mcp/ctx_capture_truncation_spec.spl` now uses the
finite `head -c 20000 /dev/zero | tr -c a a` in both cases (same 20000-byte
over-cap shape, assertions unchanged; follow-up query token changed to match
the new bytes). Status: fix-implemented-verification-pending. Not executed:
the seed bin/simple.exe rejects the test runner (`@representation_boundary`).
Next: run the spec unchanged on an admitted Windows runner (Lane A).

## 2026-12-18 Windows interpreter run (`wt-win-runner-verify`)

- Executed `test/01_unit/app/mcp/ctx_capture_truncation_spec.spl` on Windows (`wt-win-runner-verify`, `--mode=interpreter`, `SIMPLE_BINARY=src/compiler_rust/target/bootstrap/simple.exe`):
  `4 total, 4 passed, 0 failed` (`exit 0`, `2906ms`).
- Nuance: this run exercised `--mode=interpreter` under the bootstrap seed binary (`src/compiler_rust/target/bootstrap/simple.exe`), complementing the earlier 2026-12-12 native Windows run (`4 passed, 0 failed`). Keep native self-hosted `simple.exe` / `simple_test_runner.exe` lane checks separate from seed interpreter evidence.

## 2026-12-18 Lane B prevention spec landed (`1d0c1f41d31e`, PR #18222)

- Landed distinct prevention spec `test/01_unit/app/mcp/ctx_capture_truncation_prevention_spec.spl` (over-cap stdout/stderr `ctx_run_bounded` completion within `CtxWallBudget.WithinBudget` without 0-byte timeout regression).
- Ready for Step 4 execution of both `test/01_unit/app/mcp/ctx_capture_truncation_spec.spl` and `test/01_unit/app/mcp/ctx_capture_truncation_prevention_spec.spl` on the rebuilt tip Windows binary once Lane A finishes Phase 1/2.

## 2026-12-18 Fresh MinGW Phase 1 Seed Verification (`41218f7ceb05`, `c843a8b7...`)

- Executed all 4 `bug_acceptance` specs sequentially on Windows x86_64 with the fresh Phase 1 MinGW seed `simple.exe` (`c843a8b703e797c4af63b286a184b8029b98dd27db87f0fa11c0f51286cdcd9a`, `SIMPLE_LIB` pointed at `41218f7ceb05/src`):
  - `test/01_unit/app/mcp/ctx_capture_truncation_spec.spl`: `4 total, 4 passed, 0 failed` (`exit 0`)
  - `test/01_unit/app/mcp/ctx_capture_truncation_prevention_spec.spl`: `2 total, 2 passed, 0 failed` (`exit 0`)
  - `test/01_unit/app/mcp/ctx_capture_bounded_run_prevention_spec.spl`: `4 total, 4 passed, 0 failed` (`exit 0`)
  - `test/01_unit/app/mcp/ctx_capture_cap_boundary_prevention_spec.spl`: `5 total, 5 passed, 0 failed` (`exit 0`)
- Kept `verification_pending` pending Phase 2/4 pure-Simple `simple.exe` verification per `blk_step4_ctx_tip_win_specs`.

## 2026-12-18 qsw-w3 Windows x86_64 Verification

- Source `73f0988046b5c4aefeb3a17ef86b062f875af4df` (rebased onto `4dfa6b982382`).
- Via `simple_test_runner.exe --mode=interpreter` on tip Rust seed (`f42cbb8e6bfcac00`):
  - `test/01_unit/app/mcp/ctx_capture_truncation_spec.spl`: `4 total, 4 passed, 0 failed` (`exit 0`).
  - `test/01_unit/app/mcp/ctx_capture_truncation_prevention_spec.spl`: `2 total, 2 passed, 0 failed` (`exit 0`).
  - `test/01_unit/app/mcp/ctx_capture_bounded_run_prevention_spec.spl`: `4 total, 4 passed, 0 failed` (`exit 0`).
  - `test/01_unit/app/mcp/ctx_capture_cap_boundary_prevention_spec.spl`: `5 total, 5 passed, 0 failed` (`exit 0`).
- Deployed Stage-4 `rc-1.0.0-rc.71` `simple.exe run` (`3cc67ee38ab1`) still fails all 4 specs with `Interpret error: invalid operands for <`. Kept `verification_pending` per `blk_step4_ctx_tip_win_specs`.

## 2026-12-23 w5a-lane3 Update (`63867a0a3d88bc791b760e216578efddff020026`)

- `P3A` (`66a954badd2d8256bacdff5fa3aaa0f88faa0ef755561601dfdc71dbcb9f24cd`) completed cold-init (`111092` lines, `54393` events/entries) then exited `2` with `CORE-E-OPTIONAL-TOOL` (slim-core lacking `simple_test_runner.exe`).
- Per Lane 5A-4/coordinator heads-up, re-verified all 4 specs on Windows x86_64 via `SEED` (`f9e2a738355ca9ee96f1258f79bc14e3dd7f00a6b8c2a263c7e11f3269fe6273`) `--mode=interpreter` (`stage=seed`, `exit 0`):
  - `test/01_unit/app/mcp/ctx_capture_truncation_spec.spl`: `4/4 passed`
  - `test/01_unit/app/mcp/ctx_capture_truncation_prevention_spec.spl`: `2/2 passed`
  - `test/01_unit/app/mcp/ctx_capture_bounded_run_prevention_spec.spl`: `4/4 passed`
  - `test/01_unit/app/mcp/ctx_capture_cap_boundary_prevention_spec.spl`: `5/5 passed`
- Normalized `route_ref=win_interp` and recorded `w5a3_20261223_ctx_*` (`stage=seed`). Because prior pure-Simple Windows binaries failed these specs and `SEED` only repeated prior `SEED` passes, kept `verification_pending` per `blk_step4_ctx_tip_win_specs` awaiting rebuilt pure-Simple `P4` + `simple_test_runner.exe` in Wave `5C`. Evidence: `doc/08_tracking/evidence/wave5a_lane3_2026-12-23.md`.
