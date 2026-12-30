# Plain `test` on a 1-spec dir panics "invalid MC/DC manifest contract"

- **ID:** `test_single_spec_dir_mcdc_manifest_contract_panic_2026-11-07`
- **Status:** verification_pending
- **Priority:** P2
- **Area:** `src/lib/nogc_sync_mut/test_runner/` (MC/DC manifest handling, interpreter route)

## Repro

Windows, `bin/simple.exe` at `fe52a1431e6`, a directory holding one trivial spec:

```
describe "trivial":
    it "adds":
        expect(1 + 1).to_equal(2)
```

Command: `bin/simple.exe test <dir>` (no `--coverage`). 56 s, 332 MB peak.

Output:

```
[mcdc] SIMPLE_MCDC_MODE=on: interpreter run is not MC/DC-instrumented; running on the interpreter (use --coverage or native for MC/DC evidence)
  FAIL  ...\onespec\trivial_spec.spl (0 passed, 1 failed, 2535ms) [setup: 23ms]
        Error: error: semantic: panic: test-runner: invalid MC/DC manifest contract
SPEC FILE VERDICT: ...trivial_spec.spl outcome=ERROR declared>=1 executed=1 passed=0 failed=1 in_development=0 dropped=0
```

Afterwards the doctest pass also reports `error: test-runner: no doctest blocks found` / `SPL Doctest: 0 passed, 1 failed`.

## Expected

A passing trivial spec reports 1 passed; a missing MC/DC manifest on the
interpreter route degrades (as the `[mcdc]` line already announces) instead of panicking.

## 2026-11-08 repair candidate — wait for verification

Owner: `p2runtime-1108`, branch
`work/p2-interpreter-mcdc-wrapper-20261108`. The eventual PR merge records
the integration base; no binary qualification is implied by its source head.

The interpreter executor called `build_coverage_wrapper` after routing explicit
coverage to native. Default-on or dynamic MC/DC therefore inserted a native
manifest prelude into a child that has neither the compiler manifest transport
nor instrumentation. The candidate executes the existing infix-normalized
source directly and removes only cleanup of the no-longer-created wrapper.
Native wrapper construction, manifest validation, and coverage routing remain
unchanged.

`test/02_integration/app/test_runner/interpreter_mcdc_manifest_acceptance.spl`
contains four real child-run cases: passing and failing examples in both `on`
and `dynamic` modes. A separate probe calls the actual interpreter executor;
it requires exact example counts and refuses fabricated MC/DC evidence. The
integration spec requires an explicitly pinned admitted source-matched full
CLI and digest; no seed fallback occurs.
The acceptance harness is an explicitly named file, with neither `_spec.` nor
`_test.` in its filename, so directory discovery does not require this external
producer. Slow tests run by default and are not used as an admission gate here.
Child configuration uses direct CLI arguments
and child-local environment operations rather than a POSIX `env` executable;
the fixture explicitly verifies non-fork interpreter routing and enables
authenticated assertion evidence with `--assert-ran`.
Expected failures must carry the authenticated assertion classification and
both unique actual/expected text sentinel tokens. The child writes a per-case
execution marker from inside the authored example before its assertion, and
the probe verifies that marker's exact mode/outcome identity;
infrastructure failures with the same counts are rejected by default-lane
oracle negative controls. The generated spec imports `std.spec.*` explicitly.
The binary/hash pair checks pin consistency, not admission: operator review
must independently establish that the supplied producer is admitted and
source-compatible before any qualification run. The probe checks the resolved
grandchild path and the pinned bytes before and after execution.

Status: **FIX IMPLEMENTED, VERIFICATION PENDING**. Zero behavioral assertions
have executed: no admitted self-hosted full CLI is available on this host.
Required compiler/lib/MCP/LSP checks and native smokes are likewise unrun.
The original Windows directory-level CLI reproduction and native missing-
manifest negative must still run with an admitted producer. Source inspection
and guard passes do not establish closure. This is not a fixed/landed claim.

## 2026-12-18 Phase 1 Seed Audit (lane-b-p5)

- `test/02_integration/app/test_runner/interpreter_mcdc_manifest_prevention_spec.spl` errored before running examples (`0 executed`, `64.79s`, `RC=1`, Phase 1 MinGW seed `cb5ad2288056`, sha256 `c843a8b703e797c4af63b286a184b8029b98dd27db87f0fa11c0f51286cdcd9a`): `Module "app.test_runner_new" does not export 'test_executor_parsing'` (`build_coverage_wrapper` / `coverage_wrapper_suffix` moved to `src/app/test_runner/nogc_sync_mut/test_executor_parsing.spl`).
- `test/01_unit/lib/test_runner_mcdc_manifest_absent_spec.spl` carries `@tag:unix` and invokes `/bin/mkdir`.
- `test/02_integration/app/test_runner/interpreter_mcdc_manifest_acceptance.spl` (4 child-run examples: `on`/`dynamic` x pass/fail) requires `SIMPLE_MCDC_TEST_RUNNER` + `SIMPLE_MCDC_TEST_RUNNER_SHA256` pointing to the Stage 2/4 pure-Simple Windows full CLI. Kept `verification_pending` with Wave 3 v2 acceptance/receipt/blocker backfill (`p5_laneb_20261218_mcdc_prev`).

## 2026-12-23 w5a-lane3 Update (`63867a0a3d88bc791b760e216578efddff020026`)

- `P3A` (`66a954badd2d8256bacdff5fa3aaa0f88faa0ef755561601dfdc71dbcb9f24cd`) is slim-core (`CORE-E-OPTIONAL-TOOL`, lacks `simple_test_runner.exe`), so `interpreter_mcdc_manifest_acceptance.spl` was NOT run (no seed fallback allowed).
- `SEED` (`f9e2a738355ca9ee96f1258f79bc14e3dd7f00a6b8c2a263c7e11f3269fe6273`) `--mode=interpreter` (`stage=seed`) passed `interpreter_mcdc_manifest_reproducer_spec.spl` (`3/3`) and `interpreter_mcdc_manifest_prevention_spec.spl` (`6/6`).
- Historical fail receipt `w3a_20261219_mcdc_accept_s2_timeout` preserved as `fail`; normalized `route_ref` (`win_interp`, `win_stage2_4_cli`); kept `verification_pending` for `5C-3c` (`P4` release CLI). Evidence: `doc/08_tracking/evidence/wave5a_lane3_2026-12-23.md`.
