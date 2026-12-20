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

## Follow-up: Prevent duplicate outer `bin/simple` fault watchdog race
After forwarding `--timeout` to `simple_test_runner`, `parse_global_flags(args)`
still parsed `--timeout` anywhere in `args` and `apply_fault_detection(flags)`
started an outer `bin/simple` fault watchdog with the same `N`-second budget,
racing `simple_test_runner`'s own `--timeout` guard.

Added `cli_outer_timeout_secs_for_args(args, global_timeout_secs, force_interpreter)`
in `src/app/cli/_CliMain/startup_policy.spl` and applied it right before
`apply_fault_detection(flags)` in `src/app/cli/_CliMain/main_and_help.spl`:
- In compiled mode (`not force_interpreter`) when the first positional
  subcommand is `test` (skipping all two-token global flags including `--lang`),
  only `--timeout` placed BEFORE `test` arms the outer `bin/simple` watchdog
  (`0` otherwise, letting `simple_test_runner` own the test timeout).
- Under `force_interpreter` or for non-`test` subcommands, `global_timeout_secs`
  is preserved unchanged.

## Same pattern, not fixed here
`--max-recursion-depth`, `--execution-limit` are also stripped for `test`;
the runner does not consume them as test options, so left as-is.

## Addendum: Raise-only 600000 ms floor for post-run auxiliary child lanes
Even after `--timeout N` reached `simple_test_runner`, four post-run auxiliary
child lanes still passed a hardcoded `600000` ms ceiling to
`process_run_bounded` (`[TIMEOUT: Process killed after 599999ms]`):
`record_test_run_via_db_lane`, `generate_spipe_docs_for_results`
(`src/app/test_runner_new/test_runner_main.spl`), `test_runner_mcdc_run_gate`
(`src/app/test_runner_new/mcdc_gate_seam.spl`), and
`run_doctest_lanes_via_child` (`src/app/test_runner_new/test_doctest_seam.spl`).

Added `RUNNER_AUX_LANE_DEFAULT_TIMEOUT_MS = 600000` and raise-only
`spec_aux_lane_timeout_ms(requested: SpecTimeoutSecs) -> i64` in
`src/app/test_runner_new/spec_timeout.spl`, wired `options.timeout` through all
four post-run auxiliary child lanes, and added
`test/01_unit/app/test_runner_new/aux_lane_timeout_floor_spec.spl`.
