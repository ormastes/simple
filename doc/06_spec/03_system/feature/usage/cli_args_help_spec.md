# CLI Args Help Text — Scenario Manual

**Status:** `AUTHORED` (manual mirror of [cli_args_help_spec.spl](../../../../test/03_system/feature/usage/cli_args_help_spec.spl))
**Source SHA-256:** `3e99417dc23d0ee3e830f109be3bc971fb2ab5ee8207de053a1fc20518f01053`
**Requirements Covered:** `REQ-CLI-HELP-001`, `REQ-CLI-HELP-002`, `REQ-CLI-HELP-003`, `REQ-CLI-HELP-004`, `REQ-CLI-HELP-005`, `REQ-CLI-HELP-006`

## Purpose

Documents automatic `--help` generation by the real `std.nogc_sync_mut.cli.cli_parser` (`cli_spec`, `cli_spec_program`, `cli_spec_flag`, `cli_spec_option`, `generate_help`) across flags, options, short names, defaults, and program descriptions.

## Audience

Language and CLI engineers maintaining `std.nogc_sync_mut.cli.cli_parser`.

## Scope

Covers 6 active scenarios exercising `generate_help(spec)` directly on `CliSpec` instances. Does not compile `cli:` source blocks through the parser frontend.

## Primary Workflow

1. Construct a `CliSpec` using `cli_spec()`, `cli_spec_program()`, `cli_spec_flag()`, and `cli_spec_option()`.
2. Invoke `generate_help(spec)` and assert on `Usage:`, `--verbose`, `-v`, defaults (`(default: 1)`), and leading program descriptions.

## Scenarios

- **Help Flag (`REQ-CLI-HELP-001`, `REQ-CLI-HELP-002`):** Verifies `generate_help(spec)` emits `Usage:` and pairs `-v` with `--verbose`.
- **Help Content (`REQ-CLI-HELP-003`..`REQ-CLI-HELP-006`):** Verifies long option names, defaults (`false`, `(default: 1)`), short names, and program description/name headers.

## Verification

- Run `SIMPLE_LIB=src bin/simple test test/03_system/feature/usage/cli_args_help_spec.spl`.

## Generation History

- `2026-12-10`: Refreshed stale `2026-06-01` placeholder manual to match live `cli_args_help_spec.spl` (`generate_help(spec)`).
