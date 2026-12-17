# Test runner's ulimit caps make `simple test <dir>` unusable on macOS (2026-09-05)

> **Triage 2026-11-05 (release/1.0.0 worktree):** source fix verified on the
> native macOS seed lane per the 2026-11-04 acceptance below; nothing
> source-level remains reproducible here. Not selected for this pass.
## Update 2026-09-21 — process-policy source fix, native verification pending

Status: CLOSED (P1) — fixed and verified on macOS aarch64 Stage-4 pure-Simple CLI (2026-12-17)

The current canonical runner lives in `src/lib/nogc_sync_mut/test_runner`.
Its ordinary cap had already increased to 4096, but its safe-mode lane still
hardcoded 64 and ignored `--no-limits`. The app copy and the existing safe-mode
spec therefore did not cover the implementation selected by `std.test_runner`.

The source fix makes macOS inherit the user's existing process limit by
default (`max_procs=0`). RLIMIT_NPROC measures the entire UID, so a small
default cannot represent a test's process allowance. `--max-procs N` and
`--max-procs=N` explicitly select a total process cap; zero inherits, negative,
fractional, missing, and overflowing values are rejected. Safe mode consumes
the selected cap and honors `--no-limits`, while retaining its 512 MiB, 30 CPU
seconds and 256 descriptor caps otherwise. Class defaults cannot replace an
explicit zero process limit. The single-file child parser consumes the new
option's value without misclassifying it as a test path.

Focused executable specs:

- `test/01_unit/app/test_runner_new/macos_process_policy_spec.spl`
- `test/01_unit/app/test_runner_new/safe_mode_caps_spec.spl`
- `test/01_unit/app/test_runner/args_spec.spl`
- `test/01_unit/app/test_runner_new/single_lane_arg_parsing_neighbors_spec.spl`

These specs are pending the current Phase 2 compiler's SCV memory repair;
the admitted Phase 2 binary has no `test` command and its native compile path
currently crosses the 1 GiB guard during cold inventory initialization.
No self-hosted behavioral PASS or closure of the historical lint blocker is
claimed. Re-run the focused specs using a source-matched Phase 2 full CLI/test
runner once that gate clears, then update this record from actual results.

The executable qualification owner is now
`scripts/check/check-macos-test-runner-process-policy.shs`. It fails closed
unless given an executable full CLI and its expected SHA-256, requires a real
`test` command, proves the historical `ulimit -u 64` fork failure on a macOS
UID with more than 64 live processes, and then exercises default inheritance,
an explicit process cap, and `--safe-mode --no-limits`. Each positive row must
emit a non-vacuous green summary and remain below the default 1 GiB RSS ceiling.
On 2026-09-21 the baseline reproduced on this host with 345 UID processes:
the nested fork exited 128 with `Resource temporarily unavailable`, while the
same nested fork without the cap exited 0. The retained admitted Phase 2
compiler has no `test` command, so the positive qualification remains pending
and this record is not closed.

SoSIX compatibility is unchanged. This policy controls hosted test child
limits through the existing resource-scope facade; it adds no runtime ABI,
syscall, process, environment, loader, or SoSIX provider surface.

## Open 2026-09-16 — needs owner triage

Reviewed in the 2026-09-16 bug-ledger normalization pass; no resolution
evidence found in the body. This is bookkeeping, not verification.

## Status
PARTIALLY FIXED. Blocker (1) below is fixed in this working tree; blocker (2)
is OPEN and still fails every spec. Blocks the acceptance checkbox
`All formula tests pass (100% coverage)` in BOTH
`test/03_system/plan_acceptance/excel_to_math_lib_migration_spec.spl` and
`..._synthesis_spec.spl` (REQ-EXCEL-MATH-LIB-001 / REQ-EXCEL-MATH-SYN-002),
whose oracle is `<binary> test test/01_unit/app/office/sheets/` exiting 0.

## Measured symptom
```
$ SIMPLE_BINARY=<abs debug seed> <abs debug seed> test test/01_unit/app/office/sheets/
Results: 79 total, 0 passed, 79 failed
```
Every one of the 79 files reports `outcome=ERROR ... executed=1 passed=0
failed=1`. Yet each spec passes when run directly:
```
$ src/compiler_rust/target/debug/simple run test/01_unit/app/office/sheets/math_bridge_spec.spl
15 examples, 0 failures
```
So the 79 reds are the RUNNER, not the specs.

## Blocker 1 (FIXED here): `ulimit -v` is unimplemented on Darwin
`src/lib/nogc_sync_mut/io/resource_scope.spl` built the child's limit prefix as
`ulimit -v <kb> || exit 125; ...`. Darwin's kernel has no RLIMIT_AS, so every
shell rejects it -- verified on this host for both:
```
$ /bin/bash -c 'ulimit -v 1048576 && echo VOK'
/bin/bash: line 0: ulimit: virtual memory: cannot modify limit: Invalid argument
$ /bin/sh -c 'ulimit -v 1048576 && echo VOK'
/bin/sh: line 0: ulimit: virtual memory: cannot modify limit: Invalid argument
```
so `|| exit 125` killed EVERY bounded child with an infrastructure failure,
surfacing as `Error: Compilation failed: /bin/bash: line 0: ulimit: virtual
memory: cannot modify limit: Invalid argument`.

Fix landed: `_rlimit_as_enforceable()` (a single `file_exists` stat on
`/System/Library/CoreServices/SystemVersion.plist`, not a `uname` subprocess,
because this runs once per bounded child spawn) omits ONLY the `-v` clause on
Darwin and emits a loud stderr line naming the unenforceable cap. It does not
fail open silently, and `-t` / `-u` / `-n` keep their fail-closed
`|| exit 125`. Unlike `ulimit -u`, no substitute shell exists for this: it is a
kernel gap, not a shell gap, so a `_limit_shell`-style fallback is impossible.

Verified: the `Invalid argument` failures are gone and the advisory line
appears instead.

## Blocker 2 (OPEN): `ulimit -u 64` is a per-UID cap, not a per-test cap
With blocker 1 fixed the suite still reports 79/79, now with EMPTY stderr
(`Error: Compilation failed: `). Reproducing the runner's own compile step
byte-for-byte shows why:
```
$ /bin/sh -c "ulimit -u 64 2>/dev/null || true; exec timeout --kill-after=5s 65s \
    '<abs debug seed>' 'compile' 'test/01_unit/app/office/sheets/math_bridge_spec.spl' '-o' '/tmp/mb.smf'"
timeout: fork system call failed: Resource temporarily unavailable
rc=125
```
RLIMIT_NPROC is per-UID and counts every process the user ALREADY has, so
capping it at 64 on an interactive workstation (this host's soft limit is 4000,
with hundreds of processes live) makes the very next `fork` fail. The runner
never sees a useful error because `process_ops.spl` writes the ulimit with
`2>/dev/null || true` -- correctly, since the ulimit itself succeeds; the
failure lands later, in `timeout`'s fork, with its stderr classified as an
empty compile failure.

Default: `src/app/test_runner_new/test_runner_args.spl:95` `var max_procs = 64`
(and a hardcoded twin at `test_runner_execute.spl:682`). 64 is only safe inside
a container with a dedicated UID. There is no `--max-procs` flag; the only
escape is `--no-limits`, which drops every cap at once.

### Why this was NOT fixed here
Any repair is a policy change to shared test infrastructure: either raise the
default (which weakens the fork-bomb bound the cap exists for), or make the cap
RELATIVE (current UID process count + budget), which is the semantically
correct fix but needs a process-count probe on the spawn path. Both belong to
the test-runner owner, not to a formula-migration lane. Deliberately left open
rather than papered over.

## Blocker 3 (OPEN, and the DOMINANT one): `spipe_empty_examples` does not
## recognise `assert_*` as a real assertion
With `--no-limits` (every cap dropped, so blockers 1 and 2 are both out of the
way) the suite is STILL `Results: 79 total, 0 passed, 79 failed`, again with
`Error: Compilation failed: ` and empty stderr. `simple test` uses
`run_test_file_native` -- compile-first -- and the compile is what fails:

```
$ src/compiler_rust/target/debug/simple compile test/01_unit/app/office/sheets/math_bridge_spec.spl -o /tmp/mb2.smf
error: compile failed (...): lint: error: SPipe example has no real assertion
       or sanctioned skip [spipe_empty_examples]  --> line 25, column 1
  ... (repeated for every example in the file)
```

The sheets specs assert with `assert_true(...)` / `assert_equal(...)`.
`SPipeChecker::is_assertion_like` (`src/compiler_rust/compiler/src/lint/
checker_spipe.rs:600-615`) recognises only `expect(` / `expect_not(` / the
`to_*(` matchers / bare `expect <subject>`. `assert_*` is absent, so every
example in every one of the 79 files is judged assertion-free and the
deny-level lint fails the compile.

This is a lint FALSE POSITIVE, not a defect in the 79 specs: `assert_true` is
enforcing. Proof --
```
describe "assert_true is a real assertion":
    it "fails on a false condition":
        step("assert a deliberately false condition")
        assert_true(1 == 2)
```
runs to `✗ fails on a false condition`. And the specs themselves are green on
the interpreter path, which does not lint: `simple run
test/01_unit/app/office/sheets/math_bridge_spec.spl` -> `15 examples, 0
failures`.

### Why this was NOT fixed here
`is_assertion_like` lives in the RUST SEED. Repo policy is to fix behaviour in
pure Simple, and a seed edit additionally requires rebuilding
`src/compiler_rust/target/debug/simple` -- the exact binary other concurrent
sessions are using as their verification lane. Adding the `assert_*` family to
the allowlist is the right fix and is a few lines, but it belongs to a
seed/lint lane that can rebuild and re-deploy safely.

## Fix order
Blockers 3, then 2, then (already done) 1. Fixing 1 alone does not move the
`Results:` line; it only replaces one failure mode with the next.

## Related
Matches the previously recorded "Memory limit 16GB lie" class -- a per-UID
`ulimit` misfire being reported as a memory/compilation problem.

## 2026-11-04 native macOS acceptance (lane 4)

Host: macOS 26 (Darwin 25.5.0) arm64. Tree: release/1.0.0 `63f61763a3f`.
Binary: `/Users/ormastes/.local/share/simple-seeds/release100-7a0e6fe516f-20261031/simple` (Rust bootstrap seed, `SIMPLE_LIB=src`).
All four focused specs pass on the native macOS host:
macos_process_policy 4/4, safe_mode_caps 3/3, args 98/98,
single_lane_arg_parsing_neighbors 24/24.
Source-matched Phase 2 full-CLI re-run remains pending (no admitted macOS
full-CLI deploy exists for this tree; bootstrap lane owns that).
Status: VERIFIED on macOS (seed lane); full-CLI acceptance pending.


## Apple M4 Host Qualification & Fixes (2026-12-09, Wave 4)

- **Host:** Apple M4 (`aarch64-apple-darwin`, macOS 26.5 `BuildVersion 25F71`, 24 GiB RAM)
- **Process policy / `ulimit -u` probe:**
  - `sh scripts/check/check-macos-test-runner-process-policy.shs --selftest-summary`: **PASS** (full script blocked at `BLOCKED: admitted binary has no test command` because prebuilt `simple --help` reports `Core commands unavailable: generated CLI surface is stale.`).
  - Baseline `/bin/sh -c 'ulimit -u 64 ...'` on host (`uid_procs=300`, `soft_max=4000`): failed as expected with `ulimit_u_64_baseline_rc=128` (`fork: Resource temporarily unavailable`).
  - `scripts/check/fixtures/test_runner_calibration_green_spec.spl --max-procs=4000`: **1/1 PASS** (`27,797ms`, `27.89s` real, peak RSS `1,246,117,888` bytes).
  - `scripts/check/fixtures/test_runner_calibration_green_spec.spl --safe-mode --no-limits`: **1/1 PASS** (`20,753ms`, `20.84s` real, peak RSS `583,778,304` bytes).
- **Focused unit specs & fixes (`simple_test_runner --mode=interpreter --no-db --no-cache --no-session-daemon`):**
  - `test/01_unit/app/test_runner_new/macos_process_policy_spec.spl`: **4/4 PASS**
  - `test/01_unit/app/test_runner/single_lane_arg_parsing_neighbors_spec.spl`: **24/24 PASS**
  - Fixed unescaped `{name}`/`{reason}`/`{message}`/`{deps}` string interpolations in `src/app/test_runner_new/test_runner_execute.spl` (`spipe_inline_helpers`), unblocking `test/01_unit/app/test_runner_new/safe_mode_caps_spec.spl`: **3/3 PASS** (`95,836ms`).
  - Fixed remaining dict-style `opts["..."]` field lookups on `TestOptions` struct in `test/01_unit/app/test_runner/args_spec.spl`: **103/103 PASS** (`34,124ms`).
- **Darwin host memory reporting (paired fix):**
  - Implemented `#elif defined(__APPLE__)` in `src/runtime/runtime_memory_headroom.c` (`sysctlbyname("hw.memsize")` + Mach `host_statistics64(HOST_VM_INFO64)`), `host_capacity_platform.rs`, and `/usr/bin/vm_stat` fallback in `test_runner_config.spl` (`lib` and `app/test_runner_new`).
  - Verified via `src/runtime/test/rt_memory_headroom_darwin_selfcheck.c` (`rt_memory_headroom_darwin_selfcheck: PASS`), `rustc --test host_capacity_platform.rs` (`3 passed; 0 failed`), and `test/01_unit/app/test_runner_new/free_mem_report_darwin_spec.spl` (`3/3 PASS`, `45,342ms`).
- **Verdict:** macOS `ulimit` / `max-procs` / `--safe-mode --no-limits` policy verified (`reproducer=test/01_unit/app/test_runner_new/safe_mode_caps_spec.spl prevention=test/01_unit/app/test_runner_new/macos_process_policy_spec.spl`).

## 2026-12-12 macOS Lane A non-boot sweep

Host Apple M4 macOS 26.5, release/1.0.0 `996abc60f8e`: not verifiable without a new compiler. The four focused specs (`macos_process_policy_spec.spl`, `safe_mode_caps_spec.spl`, `args_spec.spl`, `single_lane_arg_parsing_neighbors_spec.spl`) require a self-hosted Phase 2+ test-capable producer built from this source; the Dec 7 deployed binary predates the fix. Status kept.

## Closeout 2026-12-17 (macos_aarch64, Stage-4 pure-Simple CLI)

- **Tree:** `release/1.0.0` (`7447b33814bf2cf01f01d71c6ba9ca867c3edc6c`)
- **Binary:** `/Users/ormastes/simple/bin/release/aarch64-apple-darwin-macho/simple` (sha256 `cc3b1e9086a406a59ee5a683fa261084fe9df43a4cd8572265b63ae971c983fb`)
- **Run:** `SIMPLE_FILE_WORKERS=1 SIMPLE_LIB=src "$SIMPLE_BIN" test --no-db test/01_unit/app/test_runner_new/macos_process_policy_spec.spl test/01_unit/app/test_runner_new/safe_mode_caps_spec.spl`
  - `test/01_unit/app/test_runner_new/macos_process_policy_spec.spl`: **4 passed, 0 failed** (`84530ms`)
  - `test/01_unit/app/test_runner_new/safe_mode_caps_spec.spl`: **3 passed, 0 failed** (`293150ms`)
  - Total: **7/7 PASS**, `394.90s` wall, max RSS `1,638,809,600` bytes
- **Disposition:** `fixed`, closed (`2026-12-17`).
