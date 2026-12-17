# `bin/simple test` drops `--timeout` before spawning simple_test_runner (2026-12-17)

**Status:** fixed (PR pending)

## Symptom
On deployed `bin/simple` (release/1.0.0 `3af4792b087`, macOS),
`bin/simple test --no-limits --timeout 2400 <spec>` and `--timeout=2400`
both spawned `simple_test_runner --no-limits <spec>`. The runner fell back to
its default 900 s (`src/app/test_runner_new/test_runner_args.spl:53`) and long
specs ended `reason=aggregate-lane-timeout budget_ms=900264`. Calling the
runner directly with `--timeout` worked.

## Root cause
`src/app/cli/_CliMain/main_and_help.spl` dispatches `test` with
`_cli_args_from(filtered_args, 1)`, where `filtered_args =
filter_internal_flags(args)`. `cli_internal_flag_action`
(`src/app/cli/_CliMain/startup_policy.spl`) classifies `--timeout` as
`skip_next` and `--timeout=N` as `drop` (global fault-detection flags), so
both forms were removed before the provider argv was built.
(`src/app/cli/test_entry.spl:77` is a separate entry that consumes
`--timeout=` for `fault_set_timeout`; it is not on the provider route.)

## Fix
New `cli_test_child_args` in `startup_policy.spl` filters like
`filter_internal_flags` but forwards `--timeout N` / `--timeout=N`; the `test`
branch uses it. Global fault-timeout handling is unchanged.
Spec: `test/01_unit/app/cli/test_cli_timeout_forward_spec.spl`.

## Same pattern, not fixed here
`--max-recursion-depth`, `--execution-limit` are also stripped for `test`;
the runner does not consume them as test options, so left as-is.
