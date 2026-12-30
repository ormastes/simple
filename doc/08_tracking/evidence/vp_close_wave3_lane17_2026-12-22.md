# Wave 3 Lane 17 — 3 Pure-Simple VP Bugs Closed, 1 Held (`2026-12-22`)

- **Host:** `linux_aarch64`
- **Source SHA:** `de7ac1defe0bc376b7ff41fdc06cd13f0bf3b1fd`
- **Local Rust seed:** `8fa24ec3f70f7103e1b59f238edf6d55e88568f2faa5bcbda5d64ee35d58eb11`
- **Self-hosted `rc.78` slim-core (`linux-aarch64`):** `737153014fed8853d82bcb003a9786ddc26317362cd1adb2531edc4f75829a08`
- **Source edits:** none (all fixes were already landed on `release/1.0.0`)

## Summary

| Bug ID | Severity | Decision | Reproducer Spec | Prevention Spec |
|---|---|---|---|---|
| `simpleos_image_builder_payloads_parse_error_2026-12-22` | P2 | `closed` (`allowed_common_global`) | `test/01_unit/os/installer/image_builder_payloads_role_binary_spec.spl` | `test/01_unit/os/installer/image_builder_payloads_parse_prevention_spec.spl` |
| `simpleos_image_builder_font_bundle_byte_length_2026-12-22` | P2 | `closed` (`allowed_common_global`) | `test/01_unit/os/port/simpleos_font_bundle_spec.spl` | `test/01_unit/os/port/simpleos_font_bundle_prevention_spec.spl` |
| `mcp_pipeline_tools_spec_no_code_under_test_2026-12-22` | P3 | `closed` (`allowed_common_global`) | `test/01_unit/app/mcp_unit/mcp_pipeline_tools_retirement_repro_spec.spl` | `test/01_unit/app/mcp_unit/mcp_pipeline_tools_retirement_prevention_spec.spl` |
| `required_comment_lint_skips_else_and_flags_parser_arms_2026-12-22` | P3 | held `verification_pending` | — | — |

## Verification Results

### Closed Bugs (Local Seed `8fa24ec3f70f`, `--mode=interpreter`)

- `simpleos_image_builder_payloads_parse_error_2026-12-22` (PR `#19673`):
  - `test/01_unit/os/installer/image_builder_payloads_role_binary_spec.spl`: `2/2 PASS`
  - `test/01_unit/os/installer/image_builder_payloads_parse_prevention_spec.spl`: `2/2 PASS`
- `simpleos_image_builder_font_bundle_byte_length_2026-12-22` (PR `#19678`):
  - `test/01_unit/os/port/simpleos_font_bundle_spec.spl`: `5/5 PASS`
  - `test/01_unit/os/port/simpleos_font_bundle_prevention_spec.spl`: `2/2 PASS`
- `mcp_pipeline_tools_spec_no_code_under_test_2026-12-22`:
  - `scripts/check/check-vacuous-specs.shs --selftest`: `24/24 PASS` (`V3_TAUTOLOGY` detector active)
  - `test/01_unit/app/mcp_unit/mcp_pipeline_tools_retirement_repro_spec.spl`: `2/2 PASS`
  - `test/01_unit/app/mcp_unit/mcp_pipeline_tools_retirement_prevention_spec.spl`: `2/2 PASS`
  - Confirmed absent: `test/01_unit/app/mcp_unit/mcp_pipeline_tools_spec.spl`, `test/01_unit/app/mcp_unit/mcp_pipeline_tools/summary.txt`, `doc/06_spec/01_unit/app/mcp_unit/mcp_pipeline_tools_spec.md`; `0` matches in `src/app/mcp/`.

### Held Bug

- `required_comment_lint_skips_else_and_flags_parser_arms_2026-12-22`:
  - Local seed `--mode=interpreter`: `required_comment_lint_spec.spl` `31/31 PASS`, `required_comment_cli_spec.spl` `14/14 PASS` (`4 skipped`, `0 failed`).
  - Self-hosted `rc.78` slim-core (`737153014fed`): `CORE-E-OPTIONAL-TOOL: optional command 'test' is not installed in this slim-core binary`. Held at `verification_pending` pending a self-hosted test runner run.
