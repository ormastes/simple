# coverage_unary_not_probe_spec cannot run its collector through `simple test`

Status: FIX_IMPLEMENTED_VERIFICATION_PENDING (P3) — source fix (`d69e70d0900834a5a85fbf3012c0e64dfdc03426`) and 8/8 unit specs pass on `simple.exe`; deployed end-to-end replay blocked on rebuilding/redeploying `simple_test_runner` and `simple` (`rc-1.0.0-rc.71` / `tools-1.0.0-rc.76.1` predate both the fix and `before_each:` parser support). Originally tagged
`@tag:in-development`. Found by the Lunar interpreter sweep (2026-10-30).
Related: `doc/08_tracking/bug/interpreter_coverage_unary_not_leaves_20261011.md`.

## Symptom

`test/01_unit/compiler_core/interpreter/coverage_unary_not_probe_spec.spl` fails
all three examples in a normal run: `expected false to equal true` on
`coverage_enabled()`.

## Root cause

The code under test is correct. The spec needs `SIMPLE_COVERAGE=1` (header line 2),
which turns on the interpreter's global coverage collector. Then it passes 3/3:

    SIMPLE_COVERAGE=1 SIMPLE_EXECUTION_MODE=interpret bin/simple run <spec>
    -> SPEC FILE VERDICT ... executed=3 passed=3 failed=0

There is no working way to give the spec that precondition through `simple test`:
- In a plain run (the sweep), the collector is off, so the precondition fails.
- `SIMPLE_COVERAGE=1 bin/simple test <spec>` turns on the runner's coverage lane
  (`test_runner_single.spl` ~line 1572). That lane requires a Phase 7 child APK
  activation receipt, which the Rust seed never publishes:
  `error: spawned test process did not publish a valid child APK activation receipt`.

## Unblock condition

Do one of these: the runner activates the collector for this spec without
requiring the Phase 7 APK receipt; the seed publishes that receipt; or the
self-hosted binary is deployed. When the lane works, remove the
`@tag:in-development` line from the spec.

## 2026-12-13 collector-only child

The single-target runner recognizes `# @coverage_collector` on the first
line of a spec. It scopes collection to the child and discards that child's
temporary coverage file. An explicit coverage report still requires normal
Phase 7 evidence. The unary probe now carries the directive and has returned
to ordinary test selection.

The Linux compiler library interpreter passed all three examples of the
original spec with collection enabled. A separate probe exercised the runner
helpers with a failing process and checked output isolation, parent environment
restoration, directive parsing and report precedence. The deployed
`simple test` command still needs an end-to-end run before closing this row.

## 2026-12-16 collector lane extraction & Windows verification (`d69e70d0900834a5a85fbf3012c0e64dfdc03426`)

- **Shared collector owner (`src/app/test_runner_new/collector_directive.spl`):**
  Extracted `# @coverage_collector` directive detection, empty/existing output
  path guards, child env isolation (`SIMPLE_COVERAGE=1` / `SIMPLE_COVERAGE_OUTPUT`),
  parent env restoration (`env_remove_process` with `""` fallback on legacy
  interpreters without `rt_env_remove`), temp coverage file cleanup, and lossless
  `stdout`/`stderr`/non-zero exit-code propagation (`collector_finish_child`).
- **All test runner lanes wired:**
  - `src/app/test_runner_new/test_runner_single.spl` delegates `spec_collector_only_from_source`
    and `_run_collector_spec` to `collector_directive`.
  - `src/app/test_runner/nogc_sync_mut/test_runner_execute.spl` (`run_test_file_interpreter`)
    bypasses `fork_mode`, acquires collector env before `run_interpreter_child_with_evidence`,
    and releases/cleans up after completion (surfacing cleanup/restore failures even on
    limit/transport errors).
  - `src/app/test_runner/nogc_sync_mut/test_runner_async.spl` (`spawn_async_test` /
    `collect_async_result`) acquires collector env across process spawn, restores parent
    env immediately after spawn, and cleans temporary coverage output once the child is reaped.
- **Unit spec + red/green mutation check (`test/01_unit/app/test_runner_new/collector_directive_spec.spl`):**
  - Executed via `simple.exe` (`rc-1.0.0-rc.71`): **8/8 examples passed** (directive parsing,
    spaced spec path reading, pre-existing spaced file preservation, empty-path rejection,
    spaced path isolation + cleanup + unset env clearing, previously-set env restoration,
    and exit-code 7 / stderr diagnostic propagation with cleanup).
  - Red/green mutation check: temporarily skipping `file_delete` in `collector_output_cleanup`
    caused 3/8 lifecycle cleanup examples to fail (`Expected false, got true`); restoring
    returned to 8/8 passing.
- **Honest §9 blocker for end-to-end closure:**
  - Prebuilt deployed `simple_test_runner.exe` (`tools-1.0.0-rc.76.1`) + `simple.exe`
    (`rc-1.0.0-rc.71`) failed `test/01_unit/compiler_core/interpreter/coverage_unary_not_probe_spec.spl`
    (`0 passed, 1 failed, 235546ms, Error: Process exited with code 1`), and `simple.exe`
    (`rc-1.0.0-rc.71`) with `SIMPLE_COVERAGE=1` failed to parse line 15 (`before_each:`,
    `unexpected token in expression: : ':'`). Keeping status at
    `fix-implemented-verification-pending` until a rebuilt `simple_test_runner` (carrying
    `d69e70d0900834a5a85fbf3012c0e64dfdc03426`) and rebuilt `simple` confirm end-to-end replay.
