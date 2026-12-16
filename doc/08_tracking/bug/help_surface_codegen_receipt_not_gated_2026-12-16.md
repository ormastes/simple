# help_surface_codegen registry-owner drift is not gated (P3, open)

## Facts
- `test/01_unit/app/cli/help_surface_codegen_spec.spl` failed 3/4 (`runtime-option-owner-drift`,
  `src/app/cli/help_surface_codegen.spl:231-233`). That check compares flags parsed in the args source against
  the registry's runtime tokens.
- `7e99d61e2aa` (2026-12-11) parsed `--allow-deprecated` without a `command_registry` row. PR #17769 fixed it by
  registering the flag (now `src/app/cli/command_registry.spl:307`, `visible=false`).
- `help_surface`, `help-surface` and `cli_surface` have no hits in `scripts/`, `config/` or `.github/`, and no
  workflow runs `test/01_unit/app/cli` as a directory. So no gate runs the generator or that spec.

## Inference
- The spec was failing for about 5 days (inferred from commit dates).
- The drift recurs whenever a runtime flag is parsed without a `command_registry` row.

## Related
- `cli_surface_registry_dispatch_table_drift_2026-09-05` (closed): the same class of problem.
- `test/01_unit/app/cli/help_surface_receipt_prevention_spec.spl` already exists, but nothing gates it either.

## Owner decision needed
- `src/compiler/10.frontend/core/parser_warning_report.spl:120` tells users "use --allow-deprecated to silence",
  but the flag is registered `visible=false`, so help does not list it.
