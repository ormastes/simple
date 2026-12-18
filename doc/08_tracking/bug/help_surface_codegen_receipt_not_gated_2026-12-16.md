# help_surface_codegen registry-owner drift is not gated (P3, closed)

Status: CLOSED

## Facts
- `test/01_unit/app/cli/help_surface_codegen_spec.spl` failed 3/4 (`runtime-option-owner-drift`,
  `src/app/cli/help_surface_codegen.spl:231-233`). That check compares flags parsed in the args source against
  the registry's runtime tokens.
- `7e99d61e2aa` (2026-12-11) parsed `--allow-deprecated` without a `command_registry` row. PR #17769 fixed it by
  registering the flag (now `src/app/cli/command_registry.spl:308`, previously `visible=false`).
- `help_surface`, `help-surface` and `cli_surface` have no hits in `scripts/`, `config/` or `.github/`, and no
  workflow runs `test/01_unit/app/cli` as a directory. So no gate ran the generator or that spec.
- `src/app/cli/_CliMain/main_and_help.spl` was also modified upstream without regenerating `src/app/cli/help_surface_generated_data.spl`.

## Resolution (2026-12-17, IMPL_SHA `3290754518ceb79e15f24df514b31e434a855fc9`)
- Resolved owner decision on `src/compiler/10.frontend/core/parser_warning_report.spl:120` by setting `--allow-deprecated`
  to `visible = true` in `src/app/cli/command_registry.spl` and adding its `_detail("Options", "", "--allow-deprecated", "", "registered-option")`
  help anchor so `cli_registry_structurally_valid_v1()` and `cli_registry_render_help_v1` expose `--allow-deprecated`.
- Regenerated `src/app/cli/help_surface_generated_data.spl` digests for all 4 canonical CLI sources and `cli_registry_payload_text_v1()`.
- Added portable POSIX `sh` gate `scripts/check/check-cli-help-surface-codegen.shs` verifying SHA-256 receipts,
  generation ID, runtime/log/dispatch/table parity against `command_registry.spl`, and visibility of user-recommended
  `--<flag>` hints from `parser_warning_report.spl`, with `--selftest` exercising 1 green + 4 red fixtures.
- Wired `local-cli-help-surface-codegen` onto `fast-gates` in `config/check/must_check_gates.sdn` and resealed its `.csm`.
- Verified on Stage-4 `rc.71`:
  - `sh scripts/check/check-cli-help-surface-codegen.shs --with-selftest` PASS (5/5 selftest + live tree current).
  - `test/01_unit/app/cli/help_surface_allow_deprecated_visibility_spec.spl`: 2/2 PASS.
  - `test/01_unit/app/cli/help_surface_gate_wiring_spec.spl`: 4/4 PASS.
  - 2 red/green mutations verified (hiding `--allow-deprecated` -> `hidden-recommended-option` + spec fail; corrupting `CLI_SURFACE_ARGS_SOURCE_SHA256_V1` -> `args-hash-drift`).

## Related
- `cli_surface_registry_dispatch_table_drift_2026-09-05` (closed): the same class of problem.
- `test/01_unit/app/cli/help_surface_receipt_prevention_spec.spl` and `test/01_unit/app/cli/help_surface_codegen_spec.spl`.

## 2026-12-18 Verification Check (`lane-7-win-verify`, `windows-x86_64`)

- **Verdict:** `closed` on `release/1.0.0` @ `41218f7ceb05cdf1a53cc475bae8cd2aa8f53686`.
- `sh scripts/check/check-cli-help-surface-codegen.shs --with-selftest`: `PASS` (`commands=148 log_flags=13 runtime_flags=20`, `rc=0`).
- `C:\dev\simple\bin\release\x86_64-pc-windows-msvc\simple.exe run test/01_unit/app/cli/help_surface_allow_deprecated_visibility_spec.spl` (`rc.71`, `SIMPLE_EXECUTION_MODE` unset): `2/2 ok` (`141.42s`).
- `C:\dev\simple\bin\release\x86_64-pc-windows-msvc\simple.exe run test/01_unit/app/cli/help_surface_gate_wiring_spec.spl` (`rc.71`, `SIMPLE_EXECUTION_MODE` unset): `4/4 ok` (`174.85s`).
