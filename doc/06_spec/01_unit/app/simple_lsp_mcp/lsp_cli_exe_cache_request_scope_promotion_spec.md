# LSP CLI Exe Cache Request-Scope Promotion Prevention

> Guards against dangling `_cli_current_exe_cache` strings in `src/app/io/cli_ops.spl`

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 2 | 2 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# LSP CLI Exe Cache Request-Scope Promotion Prevention

Guards against dangling `_cli_current_exe_cache` strings in `src/app/io/cli_ops.spl`

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Source | `test/01_unit/app/simple_lsp_mcp/lsp_cli_exe_cache_request_scope_promotion_spec.spl` |
| Updated | 2026-12-17 |
| Generator | `simple spipe-docgen` (Simple) |

Guards against dangling `_cli_current_exe_cache` strings in `src/app/io/cli_ops.spl`
when `simple_lsp_mcp` executes `tools/call` handlers inside `transient_scope_begin` /
`transient_scope_end`.
- `cli_current_exe_path()` promotes `found` before storing it in `_cli_current_exe_cache`.
- `cli_current_exe_path_promote()` promotes `_cli_current_exe_cache` at scope teardown.
- `src/app/simple_lsp_mcp/main.spl` calls `cli_current_exe_path_promote()` in `_lsp_promote_view_state`.

## Scenarios

### LSP CLI exe cache transient-scope promotion

#### wires cli_current_exe_path_promote in main.spl and promotes found in cli_ops.spl

<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val lsp_main_src = read_file_text("src/app/simple_lsp_mcp/main.spl")
expect(lsp_main_src).to_contain("cli_current_exe_path_promote()")
val cli_ops_src = read_file_text("src/app/io/cli_ops.spl")
expect(cli_ops_src).to_contain("val _p = transient_promote(found)")
expect(cli_ops_src).to_contain("pub fn cli_current_exe_path_promote():")
```

</details>

#### keeps _cli_current_exe_cache valid across consecutive transient request scopes

<details>
<summary>Executable SSpec</summary>

Runnable source: 16 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
expect(transient_scope_begin()).to_equal(true)
val first = cli_current_exe_path()
expect(first != "").to_equal(true)
expect(transient_scope_pause()).to_equal(true)
cli_current_exe_path_promote()
expect(transient_scope_end()).to_equal(true)

val noise = "scratch-allocation-1:" + first + ":scratch-allocation-2"
expect(noise.len() > first.len()).to_equal(true)

expect(transient_scope_begin()).to_equal(true)
val second = cli_current_exe_path()
expect(second).to_equal(first)
expect(transient_scope_pause()).to_equal(true)
cli_current_exe_path_promote()
expect(transient_scope_end()).to_equal(true)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 2 |
| Active scenarios | 2 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>
