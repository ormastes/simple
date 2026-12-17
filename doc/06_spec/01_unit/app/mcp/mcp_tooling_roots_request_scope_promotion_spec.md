# MCP Tooling Roots Request-Scope Promotion Prevention

> Guards against dangling `_tooling_roots` globals inside `src/lib/nogc_sync_mut/storage_roots/tooling_paths.spl`

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 2 | 2 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# MCP Tooling Roots Request-Scope Promotion Prevention

Guards against dangling `_tooling_roots` globals inside `src/lib/nogc_sync_mut/storage_roots/tooling_paths.spl`

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Source | `test/01_unit/app/mcp/mcp_tooling_roots_request_scope_promotion_spec.spl` |
| Updated | 2026-12-17 |
| Generator | `simple spipe-docgen` (Simple) |

Guards against dangling `_tooling_roots` globals inside `src/lib/nogc_sync_mut/storage_roots/tooling_paths.spl`
when MCP requests execute under `transient_scope_begin` / `transient_scope_end`.
- `tooling_storage_roots_promote` promotes `_tooling_roots` before request scope teardown.
- `src/app/mcp/main.spl` warms `tooling_storage_roots()` before the serve loop and calls `tooling_storage_roots_promote()` in `_mcp_end_request_scope`.

## Scenarios

### MCP tooling roots transient-scope promotion

#### wires tooling_storage_roots warm-up and promotion in main.spl

<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val main_src = read_file_text("src/app/mcp/main.spl")
expect(main_src).to_contain("tooling_storage_roots()")
expect(main_src).to_contain("tooling_storage_roots_promote()")
```

</details>

#### keeps _tooling_roots valid across consecutive transient request scopes

<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
expect(transient_scope_begin()).to_equal(true)
val first = tooling_workspace_path("mcp-editor", "shared", "active-buffer.txt")
expect(first.is_ok()).to_equal(true)
expect(transient_scope_pause()).to_equal(true)
tooling_storage_roots_promote()
expect(transient_scope_end()).to_equal(true)

expect(transient_scope_begin()).to_equal(true)
val second = tooling_workspace_path("mcp-editor", "shared", "active-buffer.txt")
expect(second.is_ok()).to_equal(true)
expect(second.unwrap().value).to_equal(first.unwrap().value)
expect(transient_scope_pause()).to_equal(true)
tooling_storage_roots_promote()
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
