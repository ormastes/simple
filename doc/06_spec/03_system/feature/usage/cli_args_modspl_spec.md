# CLI Args mod.spl Embedding Specification

> Exercises the module-CLI contract that a `cli` block in a module's `mod.spl` relies on: a named entry surface with help generation, declared flags and options seeded with defaults and updated from argv, choice/positional handling alongside parsing, and undeclared names remaining inaccessible/unmatched. Scenarios drive the real parser (`std.nogc_sync_mut.cli.cli_parser`).

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 4 | 4 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# CLI Args mod.spl Embedding Specification

## At a Glance

| Field | Value |
|-------|-------|
| Feature IDs | #CLI-010 |
| Category | Language \| CLI |
| Status | Draft |
| Source | `test/03_system/feature/usage/cli_args_modspl_spec.spl` |
| Updated | 2026-12-16 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience

Exercises the module-CLI contract that a `cli` block in a module's `mod.spl`
relies on: a named entry surface with help generation, declared flags and
options seeded with defaults and updated from argv, choice/positional handling
alongside parsing, and undeclared names remaining inaccessible/unmatched.
Scenarios drive the real parser (`std.nogc_sync_mut.cli.cli_parser`).

## Scenarios

### CLI Args mod.spl Embedding

#### module entry point

#### defines cli in mod.spl

<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-SYSTEM
step("declare a named module CLI surface and generate its help")
val spec = build_modspl_tool_spec()
val help = generate_help(spec)
expect(help).to_contain("my_tool")  # oracle: generate_help includes declared program name
expect(help).to_contain("Usage:")  # oracle: a declared module surface always renders a usage block
expect(help).to_contain("Show detailed output")  # oracle: declared flag description appears in help
expect(help).to_contain("Output file (default: result.txt)")  # oracle: declared option description and default appear in help
```

</details>

#### generates CliArgs struct in module scope

<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-SYSTEM
step("parse empty and populated argv against the module-declared surface")
val spec = build_modspl_tool_spec()
val empty_parsed = parse_cli_args(spec, [])
expect(parsed_flag(empty_parsed, "verbose")).to_equal(false)  # oracle: declared flag defaults to false
expect(parsed_option(empty_parsed, "output")).to_equal("result.txt")  # oracle: declared option defaults to result.txt
expect(parsed_option(empty_parsed, "mode")).to_equal("fast")  # oracle: declared choice option defaults to fast
val active_parsed = parse_cli_args(spec, ["--verbose", "--output", "custom.txt", "--mode", "safe"])
expect(parsed_flag(active_parsed, "verbose")).to_equal(true)  # oracle: --verbose activates declared flag
expect(parsed_option(active_parsed, "output")).to_equal("custom.txt")  # oracle: --output overrides default
expect(parsed_option(active_parsed, "mode")).to_equal("safe")  # oracle: --mode accepts valid choice
```

</details>

#### module interaction

#### allows importing module functions alongside cli

<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-SYSTEM
step("parse satisfied and invalid-choice argv alongside positional arguments")
val spec = build_modspl_tool_spec()
val parsed = parse_cli_args(spec, ["--verbose", "main.spl"])
expect(parsed.errors.len()).to_equal(0)  # oracle: satisfied argv produces zero parse errors
expect(parsed_flag(parsed, "verbose")).to_equal(true)  # oracle: flag stays accessible alongside positional
expect(parsed_positional(parsed, 0)).to_equal("main.spl")  # oracle: positional captured at slot 0
val bad_choice = parse_cli_args(spec, ["--mode", "warp"])
expect(parsed_option(bad_choice, "mode")).to_equal("fast")  # oracle: out-of-choice value retains default
expect(bad_choice.errors.len()).to_equal(1)  # oracle: invalid choice records one error
expect(bad_choice.errors[0]).to_equal("invalid value 'warp' for --mode (choices: fast|safe)")  # oracle: choice error names offending value and choices
```

</details>

#### does not export CliArgs struct by default

<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-SYSTEM
step("query undeclared names and pass an undeclared option token")
val spec = build_modspl_tool_spec()
val parsed = parse_cli_args(spec, ["--verbose", "--internal-only"])
expect(parsed_option(parsed, "internal_state")).to_equal("")  # oracle: undeclared option returns empty string
expect(parsed_flag(parsed, "internal_flag")).to_equal(false)  # oracle: undeclared flag returns false
expect(parsed_remaining(parsed).len()).to_equal(1)  # oracle: undeclared option token kept in remaining
expect(parsed_remaining(parsed)[0]).to_equal("--internal-only")  # oracle: exact unknown token preserved
expect(parsed.errors.len()).to_equal(1)  # oracle: unknown option records one error
expect(parsed.errors[0]).to_equal("unknown option: --internal-only")  # oracle: error names the unknown option
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 4 |
| Active scenarios | 4 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |

</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-SSPEC-SYSTEM`
<!-- sspec-maintain:traceability:end -->
