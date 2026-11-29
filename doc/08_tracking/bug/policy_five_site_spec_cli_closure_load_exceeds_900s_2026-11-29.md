# policy_five_site_convergence_spec times out: CLI command closure takes >900s to load

**Found:** 2026-11-29, timeout triage of
`test/01_unit/compiler/assurance/policy_five_site_convergence_spec.spl`.
**Status:** open (perf).

## Facts

- The spec stops at the runner's 900s child budget. The log shows `reason=child-timeout`
  and rc=5 after 945s of wall time, with 1 of its 30 examples executed.
- It is slow, not hung. In two samples a few seconds apart, worker CPU time rose from
  49s to 137s, and from 46s to 134s.
- One-example probes, each importing a single module with the Rust seed:

| import | time |
|---|---|
| `compiler.common.assurance.policy` | 52s |
| `compiler.driver.driver_safety_severity` | 53s |
| `std.test_runner.test_runner_args` | 54s |
| `compiler.tools.lint.main` | 260s |
| `app.io.cli_commands` (the `run` policy site) | >900s (timeout) |
| `app.io._CliCommands.handler_commands` (leaf) | >900s (timeout) |

- The cost is in the import closure behind `src/app/io/_CliCommands/handler_commands.spl`
  (21 `use` lines). The spec imports from it only `_run_normalize_profile_name` and
  `_run_valid_profile_names_help`.
- The spec cannot be fixed by changing the spec alone. Dropping the `run` site would
  remove the five-site convergence check that the spec exists to make.

## Side finding

Importing `compiler.core.interpreter.eval_decls` by itself fails with
`semantic: circular import: module compiler.core.interpreter.eval ... is still being
loaded and cannot provide eval_had_error`. Whether the full spec reaches this depends
on load order; this was not confirmed.

## Suggested fix

Move the two profile-name helpers into a small module with few dependencies, and have
both `handler_commands.spl` and the spec import them from there. Separately, profile
the load of `handler_commands.spl`'s closure to find the slow module.

## Related

`test/01_unit/compiler/borrow/iso_parse_pipeline_spec.spl` passes 3 of 3 in 367s.
That is slow (it loads the whole frontend, HIR, MIR and borrow stack), but not a failure.
