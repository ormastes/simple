# native_capturing_lambda_closure_conversion_spec uses one fixed directory in /tmp

**Status:** closed (P3; 2026-12-25 — replaced fixed `/tmp` directory with `mktemp -d` per run and `rm -rf` cleanup in `native_capturing_lambda_closure_conversion_spec.spl`)

Without `SIMPLE_TEST_SCRATCH` the spec builds in `/tmp/native_capturing_lambda_closure_conversion`, removes the old binary there first and never removes the directory. Two runs on one host (two worktrees, two agents) take each other's binary away, and either can report a result of the other compiler.

Read, not reproduced: test/01_unit/compiler/mir/native_capturing_lambda_closure_conversion_spec.spl, lines 199-208. Repair: a directory with the process id, removed at the end.
