# CLI Args mod.spl Embedding Specification

Exercises the module-CLI contract that a `cli` block in a module's `mod.spl` relies on: a named entry surface with help generation, declared flags and options seeded with defaults and updated from argv, choice/positional handling alongside parsing, and undeclared names remaining inaccessible/unmatched. Scenarios drive the real parser (`std.nogc_sync_mut.cli.cli_parser`).

## At a Glance

| Field | Value |
|-------|-------|
| Feature IDs | #CLI-010 |
| Category | Language \| CLI |
| Status | Draft |
| Source | `test/feature/usage/cli_args_modspl_spec.spl` |
| Updated | 2026-12-16 |
| Generator | `simple spipe-docgen` (Simple) |

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 4 |
| Active scenarios | 4 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |

## Scenarios

- defines cli in mod.spl
- generates CliArgs struct in module scope
- allows importing module functions alongside cli
- does not export CliArgs struct by default

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-SSPEC-FEATURE`
<!-- sspec-maintain:traceability:end -->
