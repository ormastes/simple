# Deployed `bin/simple` refuses `test`/`lint`/`fmt` — all spec verification blocked
## Closed 2026-09-16 — RESOLVED/not reproducible 2026-07-30; mem_cli_spec 7/7 verified normally; re-verified 2026-11-11 (lane ne6, refreshed seed v1.0.0-rc.1 @ 0791c2b7f4a7) — dispatch works, refusal absent, see addendum

Reviewed in the 2026-09-16 bug-ledger normalization pass; classification is
bookkeeping from in-file evidence, not a re-run of the repro. Re-open with a
fresh dated repro if the symptom returns.

**Found:** 2026-07-30 ~12:30 UTC, mid-session, on a shared working copy.
**RESOLVED / NOT REPRODUCIBLE as of 2026-07-30 ~15:20 UTC.** Plain
`bin/simple test <spec>` dispatches to the pure-Simple app and runs specs
normally (`test/03_system/app/mem_cli_spec.spl` → 7 examples, 0 failures,
exit 0), with no override and no refusal. Verification is NOT blocked.
Two lessons kept below: (1) the refusal fires only when Simple-app dispatch
fails, so it is a symptom, not the bug; (2) **do not reach for
`SIMPLE_TEST_RUNNER_RUST=1`** — it short-circuits to the seed's compiled-in Rust
runner *before* Simple-app dispatch and is therefore blind to `.spl` edits. It
was adopted here in error and produced one misleading measurement. Retest the
ordinary invocation before adopting any override; a concurrent session's push
can change this under you. Original severity line follows.

~~**Severity:** BLOCKER for every workflow that verifies anything. No spec can be
run repo-wide until this is resolved.
**Status:** Open. Not root-caused. Deliberately NOT "fixed" by swapping
binaries — see "Why nothing was swapped".

## Symptom

```
$ bin/simple test <any spec>
WARNING: this Rust-built Simple binary is a bootstrap seed only; do not use it as the normal tool.
Build and use the pure-Simple bin/simple instead.
error: pure-Simple tool 'test' unavailable; refusing Rust fallback
```

Per-tool probe (`<tool> --help`, counting the refusal line):

| tool | refuses? |
|---|---|
| `test` | YES |
| `lint` | YES |
| `fmt`  | YES |
| `build`| no |

So it is not test-specific: multiple pure-Simple tool entry points are
unavailable, while `build` still dispatches.

`--seed-ok` and `SIMPLE_RUST_SEED_WARNING=0` do NOT bypass it (both tried);
the refusal is independent of the seed *warning* suppression knobs.

## Timeline / what is known

- `bin/simple` → `bin/release/x86_64-unknown-linux-gnu/simple` (symlink, unchanged since 07-25).
- That target is **154 MB, mtime 07-30 09:08** — i.e. it was REPLACED during
  this session. Earlier the same day, `bin/simple test` ran specs normally
  (many green Results lines were collected before ~09:08).
- The current target self-reports as a **Rust seed** ("this Rust-built Simple
  binary is a bootstrap seed only"), which `.claude/rules/bootstrap.md`
  explicitly forbids in this slot: "NEVER copy Rust bootstrap binary to
  `bin/release/simple`", and seed-as-`bin/simple` is "an emergency stopgap
  only, never the resting state; record a bug when you do it." This doc is
  that record.
- The adjacent rollback candidate
  `bin/release/x86_64-unknown-linux-gnu/simple.deployed-noLLVM-2026-07-29.bak`
  (57 MB, 07-29 06:00) **also** self-reports as a Rust seed, so it is not a
  known-good pure-Simple restore point either. Note memory
  `reference_deployed_binary_lost_llvm_codegen_2026-07-29`: 57 MB = the
  no-LLVM build, 154 MB = canonical size.
- ~~The refusal string appears in **neither** `src/` nor `src/compiler_rust/`~~
  **CORRECTED 2026-07-30.** That claim was wrong, and so was the inference drawn
  from it ("the deployed binary cannot be reproduced from HEAD"). The string is
  at `src/compiler_rust/driver/src/main.rs:221`; the earlier grep simply missed
  it. Nothing here supports a mystery-provenance theory — see "Mechanism" below.

## Mechanism (root-caused 2026-07-30)

`src/compiler_rust/driver/src/main.rs`:

- `command_is_pure_simple_tool()` (~lines 278-317) is a hardcoded `matches!`
  list: `test`, `test-daemon`, `check`, `fmt`, `lint`, `fix`, `i18n`, `migrate`,
  `mcp`, `lsp`, `dap`, `verify`, … A command in this list is declared
  pure-Simple-only.
- `dispatch_command()` (~lines 219-225): the driver first tries to dispatch the
  command to its Simple app. **If that dispatch fails** and the command is in
  the list, it prints the refusal and exits instead of falling back to Rust.
- `build` is not "exempt by privilege" — it is simply absent from the list, so
  its Rust fallback is legitimate and it keeps working.

So the refusal is a **symptom, correctly reported**. The real defect is that the
pure-Simple app dispatch fails — i.e. `resolve_app_path()` cannot resolve or run
`src/app/test_runner_new/main.spl`. The guard is behaving as designed; the
question to chase is why the app no longer dispatches.

## Workaround (repair-only, NOT a resting state)

`SIMPLE_TEST_RUNNER_RUST=1` (`main.rs:154`, `temporary_rust_test_runner_override`)
forces the Rust handler:

```
timeout 600 env SIMPLE_TEST_RUNNER_RUST=1 bin/simple test <spec>
```

Verified working. **This is the Rust SEED runner**, so any result obtained under
it is seed-runner evidence, not pure-Simple evidence, and must be labelled as
such. It unblocks verification; it does not resolve this bug.

### CRITICAL LIMIT: the seed runner is BLIND to pure-Simple source changes

Measured 2026-07-30 by reverse control. A one-line change to
`src/compiler/80.driver/driver_source_loading.spl` was applied, the spec run,
the change reverted, and the spec re-run: **byte-identical results both ways
(7 passed / 8 failed, exit 1).** The seed carries that compiler logic compiled
into its own binary, so editing the `.spl` source cannot affect its behaviour.

Consequences, and they are severe:

- The override **cannot verify any change under `src/compiler/**`** (nor any
  other `.spl` the seed has its own compiled copy of). A green — or a red — from
  it says nothing about the `.spl` edit.
- It remains useful only for specs that exercise `.spl` code the seed genuinely
  *interprets* rather than reimplements (e.g. app-level specs like
  `test/03_system/app/mem_cli_spec.spl`).
- **Do not treat this workaround as "verification restored."** For compiler
  work, verification is still fully blocked, and a real pure-Simple binary
  remains the only path.

## Candidate pure-Simple binary (unconfirmed)

An inventory found a **non-seed** binary at
`.claude/worktrees/lane-runner/release/x86_64-unknown-linux-gnu/simple`
(42 MB, sha256 `04a38e21d6fbd86149d46d3ee2d761349f8ad29b02c5037a8eb589b6a1b9e4e0`),
self-reporting `Simple v1.0.0-beta` rather than a seed — but it **core-dumps on
`test --help`**. If confirmed, that crash, not the dispatch guard, is the
regression to fix. Not independently reproduced yet; do not deploy it.

## Why nothing was swapped

Restoring a binary in a shared working copy that other sessions are actively
using is an outward-facing change, and the only rollback candidate is also a
seed, so a swap would trade one broken state for another while destroying
evidence. The correct repair is a real bootstrap redeploy producing a genuine
pure-Simple binary — which currently needs a working stage 3 (see
`stage4_memory_parallel_agent_plan_2026-07-29.md`, L7 run history).

## Impact on the memory-infra campaign

Verified-and-landed work is unaffected (it was verified before the breakage).
Held back pending a working runner, because it must not land unverified:

- `src/compiler/80.driver/driver_source_loading.spl` — symlink double-parse
  dedup (`_driver_canonical_source_path` → `_driver_physical_source_key`,
  line 178). **STILL HELD after a 2026-07-30 attempt.** Two findings: (a) the
  spec `test/01_unit/compiler/bootstrap/entry_closure_physical_source_dedup_spec.spl`
  is **RED — 7 passed / 8 failed**, not the 1/1 green originally reported; (b)
  the reverse control was INCONCLUSIVE because the seed runner is blind to this
  file (see "CRITICAL LIMIT" above), so neither the red nor a green would be
  attributable to the change. Working copy left with the change applied and the
  line confirmed restored. Needs a pure-Simple runner.
- `test/01_unit/compiler/bootstrap/entry_closure_symlink_physical_source_dedup_spec.spl` (new).
- `src/app/mem/{live_poll,main}.spl` + `test/03_system/app/mem_cli_spec.spl` —
  ~~`simple mem top --pid` live polling; agent-reported 10/10.~~
  ~~**DO NOT LAND — verified 2026-07-30 under the seed runner (7/7 green, exit 0),
  and the green is meaningless:** the spec has only 7 `it` blocks (so the
  reported "10/10" never existed), contains ZERO references to `pid`/`poll`/
  `live`, and `live_poll.spl` is an orphan standalone utility that `main.spl`
  never calls — `main.spl` only gained a `--once` flag. The `--once` assertion
  is tautological (exit 0 + two substrings that hold whether or not the loop is
  bypassed). The feature is incomplete, not merely unverified.~~
  **RESOLVED 2026-08-05.** Re-verified the finding still held (`grep -n
  "live_poll\|--poll\|live poll" src/app/mem/main.spl` was still empty), then
  wired it for real: `cmd_top` in `main.spl` gained `--pid <P> [--path F]
  [--wait-ms N]`, which delegates to `live_poll.spl`'s SIGUSR2 send/wait/read
  and feeds the result through the same `--profile` path used elsewhere.
  `test/03_system/app/mem_cli_spec.spl` gained two real assertions: a
  positive case against `test/fixture/mem_infra/live_poll_target.spl` (a
  fixture that installs the SIGUSR2 dump handler and pumps
  `signal_dispatch_pending()` but never dumps on its own, so the snapshot can
  only appear via a genuine signal round-trip) and a negative control (a bare
  `sleep` with no handler, proving success isn't a stale file or an
  always-pass path). Both were confirmed sabotage-provable: neutering the
  `--pid` dispatch arm in `main.spl` turns both RED; restoring it turns both
  green again (16/17 in the file, the one remaining red is a pre-existing,
  unrelated `HostedCompositorBackend`/`blit_pixels` semantic error elsewhere
  in the CLI's transitive import graph — reproduced directly, confirmed not
  caused by this change).
  Two real, load-bearing defects were found and fixed along the way, both
  scoped to this feature: (1) `use std.io_runtime.{..., thread_sleep}`
  silently fails to resolve under the interpreter engine (the shim at
  `src/lib/io_runtime.spl` doesn't re-export it) — fixed by importing
  `thread_sleep` directly from `std.nogc_sync_mut.io_runtime` in
  `live_poll.spl` and the new fixture/spec code. (2) The SIGUSR2 handler
  (`on_mem_dump_usr2` in `src/lib/nogc_sync_mut/mem/dump.spl`) crashed with
  "unknown extern function: memory_usage" when invoked as a signal callback
  under the interpreter engine, because the interpreter's `rt_interp_call`
  callback bridge only resolves `rt_`/`spl_`-prefixed externs (plus a small
  print-family allowlist) — fixed by splitting the RSS row out into
  `mem_dump_tsv_no_rss()` and having the SIGUSR2 handler use that (KIND/OWNER
  rows use `rt_`-prefixed externs and are unaffected; `simple mem snapshot`,
  a normal top-level call, still gets the real RSS row via `mem_dump_tsv()`).
  Also documented, not fixed (out of scope — Rust-level, cross-cutting):
  `rt_signal_install`/`rt_signal_check` are registered as real runtime
  symbols for JIT/native codegen but are absent from `interpreter_extern`'s
  dispatch table entirely, so a target process only receives the live
  SIGUSR2 channel under JIT/native execution, never under
  `SIMPLE_EXECUTION_MODE=interpret`. The new spec test spawns its fixture
  with `env -u SIMPLE_EXECUTION_MODE -u SIMPLE_RUNTIME_MODE` to undo the
  interpreter-forcing that `bin/simple test` otherwise leaks into every
  spawned subprocess, restoring the JIT default a normal `bin/simple run
  prog.spl` would already have.

## Next step

0. ~~Determine what makes a pure-Simple tool "available"~~ **DONE** — see
   "Mechanism". Remaining root-cause question: why does `resolve_app_path()` /
   the dispatch of `src/app/test_runner_new/main.spl` fail? Start there, not at
   the guard.
1. ~~Determine what makes a pure-Simple tool "available" to the dispatcher (the
   check lives in the deployed binary, not in HEAD — start from `build` being
   the one tool that still dispatches).
2. Produce a genuine pure-Simple binary via bootstrap and deploy it.
3. Re-verify the held changes above before landing them.


---

## Addendum 2026-11-11 (lane ne6, batch p3-ne6)

**Verdict: CLOSED re-verified.** The doc was closed 2026-09-16; this addendum
re-runs the acceptance measurement on the refreshed seed (v1.0.0-rc.1,
build-commit 0791c2b7f4a7) in this worktree (seed-smoke,
`SIMPLE_LIB=src SIMPLE_BINARY=$PWD/bin/simple.exe bin/simple.exe test
test/03_system/app/mem_cli_spec.spl --mode=interpreter --no-cache`).

Result: the spec **dispatched and executed** — 17 examples declared/executed,
7 passed / 10 failed, exit 1. The refusal string ("pure-Simple tool 'test'
unavailable; refusing Rust fallback") did NOT appear; `test` reaches the
pure-Simple app normally. The refusal defect is not reproducible at tip.

The 10 failures are host/spec drift, not this bug (full log:
`build/review/mem_cli_spec_run.log` in the lane worktree, not committed):
- 7 examples fail with `semantic: ... function 'run_mem_timeout' not found` —
  the spec references a helper that does not resolve at tip (spec-side drift).
- `test-daemon: light daemon requires Linux /proc; running directly on
  windows` — Windows-host limitation.
- TUI `top --once` exact-frame expectation and the `routes mem through the CLI
  dispatch arm` assert — Windows-host/dispatch drift.

None of these re-open the refusal question; recorded so a future lane does not
read the red count as a recurrence of this row.

## 2026-11-13 triage (P3 misc-a lane, work/p3-misc-a-20261113)

**CLOSED (confirmed)** — ne6 re-verified on refreshed seed: refusal string absent, test dispatches and executes; 10 reds are host/spec drift, not the refusal defect.


## Update 2026-11-29 — Lane 2B (`runtime-tooling-docs`) live verification & closure

**Verdict: CLOSED (`closed`).** Verified live at `3a5451c3463` on Linux aarch64 using `bin/simple` (`Simple Language v1.0.0-rc.1`, `build-commit: f43f68c218ef3d9203de21d1ddaab6efd4a8e953`):

- `bin/simple test --help`, `bin/simple lint --help`, `bin/simple fmt --help`, and `bin/simple check --help` all exited `0` and dispatched to pure-Simple tools with zero `error: pure-Simple tool '...' unavailable; refusing Rust fallback`.
- `SIMPLE_LIB=src bin/simple test test/01_unit/lib/common/color/css_color_spec.spl --mode=interpreter --no-cache` dispatched cleanly to the pure-Simple runner and passed (`25 total, 25 passed, 0 failed`, `exit=0`).
- `SIMPLE_LIB=src bin/simple test test/03_system/app/mem_cli_spec.spl --mode=interpreter --no-cache` also dispatched cleanly without refusal (`mem_cli_spec.spl` timed out at 60s, `exit=124`).

Shard `doc/08_tracking/bug/db/deployed_binary_refuses_pure_simple_tools_2026-07-30.sdn` created with `status = closed` and `updated_at = 2026-11-29`, bringing the bug DB in sync with the 2026-09-16 / 2026-11-11 / 2026-11-13 closures.
