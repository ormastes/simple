# `--on-assert=debug` is ignored by the deployed seed binary (N3-P1-2)

- **Status:** open — verification-pending needs a pure-Simple CLI binary
- **Found:** 2026-12-09, Fable round-3 re-review of `simple debug` (finding N3-P1-2)
- **Area:** `simple run --on-assert=debug`, `simple debug --bg <app.spl>`

## Symptom
`C:/dev/simple/bin/simple.exe` (the Rust seed) has no `--on-assert` handling anywhere in
`src/compiler_rust`. A 3-line program (`print` / `assert 3 == 4, "x"` / `print`) run as
`simple.exe run <abs.spl> --on-assert=debug` prints `before`, then a Rust
`PANIC Assertion violation: condition failed (x)` with a backtrace and a crash-log line,
exits **rc=127**, and emits **zero** `ASSERT-RECORD` lines. Output is identical without the
flag, so the seed neither honours nor rejects it.

Consequence: `simple debug --bg app.spl` launches `<simple> run app.spl --on-assert=debug`
(`debug_bg_argv_v1`); on the seed a real failing assert surfaces as `EXITED host/d1 rc=127`
with no `Assert:` site. The integration specs (`debug_bg_rereview_xproc_spec`,
`cli_debug_ci_supervisor_spec`) work around this by having the fixture `eprint` the record
line itself, so the interpreter's own emission (`eval_emit_assert_record`,
`eval_builtins.spl`) is exercised end to end by no spec on any binary.

## Repro / acceptance
`test/02_integration/app/cli_debug/standalone_run_on_assert_e2e_spec.spl`
(`@tag:in-development`): runs `<SIMPLE_BIN> run <tmp.spl> --on-assert=debug` and expects the
stderr `ASSERT-RECORD ... at assert_e2e_app.spl:2 ... message=a=3 b=4` and a non-zero,
non-127 exit. It fails loudly on the seed (no skip).

## Fix / verification
- Fix path: deploy a pure-Simple full-CLI binary (bootstrap), not a seed change — the seed is
  bootstrap-only.
- Verification-pending: run the e2e spec with `SIMPLE_BIN` set to the pure-Simple binary;
  when green, drop the `@tag:in-development` and the fixture `eprint` workaround in the xproc
  spec.
- Optional (owner decision): have `debug_bg_argv_v1` capability-probe the launcher and warn
  when it cannot emit the record instead of silently launching without it.
