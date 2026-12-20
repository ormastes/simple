# CLI Command Registry Projection Parity

> Verifies Gate 3 developer-tool CLI single-source-of-truth guarantees: 1. `cli_registry_structurally_valid_v1()` passes, `cli_registry_option_tokens_v1("runtime")` is non-empty, and `cli_registry_payload_sha256_v1()` returns a deterministic 64-character SHA-256 hex digest. 2. `app.cli.dispatch.table` (`get_command_table()`, `get_all_commands()`) matches `cli_registry_command_names_v1()` and `cli_registry_app_path_v1(name)` in length, sorted command order, and declared `app_path` targets. 3. `cli_registry_render_help_v1("1.0.0-rc.1")` includes every registered command whose group renders in help (`"simple " + spec.usage_tail`), covers core 1.0 developer commands (`compile`, `test`, `fmt`, `check`, `lint`, `mcp`, `lsp`, `dap`, `repl`, `spy`, `sdn`, `release`), and every non-empty registered `app_path` resolves to an existing `.spl` file on disk.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 3 | 3 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# CLI Command Registry Projection Parity

Verifies Gate 3 developer-tool CLI single-source-of-truth guarantees: 1. `cli_registry_structurally_valid_v1()` passes, `cli_registry_option_tokens_v1("runtime")` is non-empty, and `cli_registry_payload_sha256_v1()` returns a deterministic 64-character SHA-256 hex digest. 2. `app.cli.dispatch.table` (`get_command_table()`, `get_all_commands()`) matches `cli_registry_command_names_v1()` and `cli_registry_app_path_v1(name)` in length, sorted command order, and declared `app_path` targets. 3. `cli_registry_render_help_v1("1.0.0-rc.1")` includes every registered command whose group renders in help (`"simple " + spec.usage_tail`), covers core 1.0 developer commands (`compile`, `test`, `fmt`, `check`, `lint`, `mcp`, `lsp`, `dap`, `repl`, `spy`, `sdn`, `release`), and every non-empty registered `app_path` resolves to an existing `.spl` file on disk.

## At a Glance

| Field | Value |
|-------|-------|
| Feature IDs | #PROD-008 |
| Category | Developer Tools & CLI |
| Status | Active |
| Requirements | doc/02_requirements/feature/simple_1_0_production_readiness.md |
| Plan | doc/03_plan/release/1.0.0/simple_1_0_production_readiness_2026-12-06.md |
| Design | doc/05_design/simple_1_0_production_readiness_design.md |
| Research | N/A |
| Source | `test/03_system/app/tools/feature/cli_registry_projection_parity_spec.spl` |
| Updated | 2026-12-06 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview
Verifies Gate 3 developer-tool CLI single-source-of-truth guarantees:
1. `cli_registry_structurally_valid_v1()` passes, `cli_registry_option_tokens_v1("runtime")`
   is non-empty, and `cli_registry_payload_sha256_v1()` returns a deterministic
   64-character SHA-256 hex digest.
2. `app.cli.dispatch.table` (`get_command_table()`, `get_all_commands()`) matches
   `cli_registry_command_names_v1()` and `cli_registry_app_path_v1(name)` in length,
   sorted command order, and declared `app_path` targets.
3. `cli_registry_render_help_v1("1.0.0-rc.1")` includes every registered command
   whose group renders in help (`"simple " + spec.usage_tail`), covers core 1.0
   developer commands (`compile`, `test`, `fmt`, `check`, `lint`, `mcp`, `lsp`,
   `dap`, `repl`, `spy`, `sdn`, `release`), and every non-empty registered
   `app_path` resolves to an existing `.spl` file on disk.

## Syntax
```simple
use app.cli.command_registry.{
    cli_registry_structurally_valid_v1,
    cli_command_registry_v1,
    cli_registry_command_names_v1,
    cli_registry_option_tokens_v1,
    cli_registry_app_path_v1,
    cli_registry_usage_tail_v1,
    cli_registry_render_help_v1,
    cli_registry_payload_sha256_v1
}
use app.cli.dispatch.table.{get_command_table, get_all_commands}
```

## Operator workflow
```bash
bin/simple test test/03_system/app/tools/feature/cli_registry_projection_parity_spec.spl
```

## Compatibility and limitations
Pure in-process verification of `src/app/cli/command_registry.spl` and
`src/app/cli/dispatch/table.spl` plus on-disk `.spl` path resolution; no
external process or network access required.

## Scenarios

### CLI command registry projection parity

#### structural validity and deterministic payload digest

#### passes structural validation and produces a repeatable 64-hex SHA-256 digest

- Verify cli_registry_structurally_valid_v1() and non-empty runtime option registry
   - Expected: cli_registry_structurally_valid_v1() is true
- Compute cli_registry_payload_sha256_v1() twice and verify determinism
   - Expected: digest_a.len() equals `64`
   - Expected: digest_b equals `digest_a`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Verify cli_registry_structurally_valid_v1() and non-empty runtime option registry")
expect(cli_registry_structurally_valid_v1()).to_equal(true)
expect(cli_registry_option_tokens_v1("runtime").len()).to_be_greater_than(0)

step("Compute cli_registry_payload_sha256_v1() twice and verify determinism")
val digest_a = cli_registry_payload_sha256_v1()
val digest_b = cli_registry_payload_sha256_v1()
expect(digest_a.len()).to_equal(64)
expect(digest_b).to_equal(digest_a)
```

</details>

#### compatibility command table projection

#### keeps get_command_table() and get_all_commands() in exact parity with cli_registry_command_names_v1()

- Load canonical sorted command names and dispatch table projection
- Assert identical counts and per-row sorted name/app_path parity
   - Expected: all_cmds.len() equals `names.len()`
   - Expected: table.len() equals `names.len()`
   - Expected: all_cmds[i] equals `names[i]`
   - Expected: table[i].name equals `names[i]`
   - Expected: table[i].app_path equals `cli_registry_app_path_v1(names[i])`


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Load canonical sorted command names and dispatch table projection")
val names = cli_registry_command_names_v1()
val table = get_command_table()
val all_cmds = get_all_commands()

step("Assert identical counts and per-row sorted name/app_path parity")
expect(all_cmds.len()).to_equal(names.len())
expect(table.len()).to_equal(names.len())
var i = 0
while i < names.len():
    expect(all_cmds[i]).to_equal(names[i])
    expect(table[i].name).to_equal(names[i])
    expect(table[i].app_path).to_equal(cli_registry_app_path_v1(names[i]))
    i = i + 1
```

</details>

#### help rendering and declared entrypoint path parity

#### projects every registered command into rendered help and resolves all declared app_path files

- Render CLI help for 1.0.0-rc.1 and load registry entries
- Assert core 1.0 developer commands are registered and rendered in help
   - Expected: names contains `req`
- Assert every group-rendered command appears in help and every non-empty app_path exists
   - Expected: file_exists(spec.app_path) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 22 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Render CLI help for 1.0.0-rc.1 and load registry entries")
val help_text = cli_registry_render_help_v1("1.0.0-rc.1")
val specs = cli_command_registry_v1()
val names = cli_registry_command_names_v1()

expect(help_text).to_contain("Simple Language v1.0.0-rc.1")

step("Assert core 1.0 developer commands are registered and rendered in help")
val required_cmds = [
    "compile", "test", "fmt", "check", "lint",
    "mcp", "lsp", "dap", "repl", "spy", "sdn", "release"
]
for req in required_cmds:
    expect(names.contains(req)).to_equal(true)
    expect(help_text).to_contain("simple " + cli_registry_usage_tail_v1(req))

step("Assert every group-rendered command appears in help and every non-empty app_path exists")
for spec in specs:
    if help_text.contains(spec.group + ":"):
        expect(help_text).to_contain("simple " + spec.usage_tail)
    if spec.app_path != "":
        expect(file_exists(spec.app_path)).to_equal(true)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 3 |
| Active scenarios | 3 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


## Related Documentation

- **Requirements:** `doc/02_requirements/feature/simple_1_0_production_readiness.md`
- **Plan:** `doc/03_plan/release/1.0.0/simple_1_0_production_readiness_2026-12-06.md`
- **Design:** `doc/05_design/simple_1_0_production_readiness_design.md`


</details>
