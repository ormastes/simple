# mcp_perf_lint_spec

> MCP Performance Lint Specification

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 19 | 19 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# mcp_perf_lint_spec

MCP Performance Lint Specification

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/lint/mcp_perf_lint_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

MCP Performance Lint Specification

`simple lint --mcp-perf` runs four text-level rules over MCP server code.
They read raw source lines, so they run before any AST exists:

| rule | flags | applies to |
|---|---|---|
| MCP001 | a production wrapper that runs `.spl` source instead of a compiled artifact | wrapper scripts named `*_mcp_server[.cmd]` / `*_lsp_mcp_server[.cmd]` |
| MCP002 | a full-tree scan (`rt_dir_walk(`, `scan_vault(`, ...) inside a request handler | functions named `handle_*`, `dispatch_*`, `_dispatch_*`, except `*reindex*` / `*rebuild*` / `*admin*` / `*maintenance*` |
| MCP003 | a subprocess (`rt_process_run(`, `shell_cmd(`, `os.exec(`) inside a request handler | same handlers; `cli_passthrough.spl` and handlers marked `# mcp-perf: cli-passthrough -- <reason>` are exempt by design |
| MCP004 | a module-level cache variable with no invalidation path in the module | `var` names containing `_CACHE`/`_cache` or starting `cached_`/`CACHE_`/`cache_`, except counters (`*_HITS`, `*_MISSES`, `*_REBUILDS`, `*_BUILDS`, `*_COUNT`) |

An MCP004 invalidation path is a function whose name contains `invalidate`,
`clear_cache` or `reset_cache`; a reset of a cache variable to `None`, `nil`,
`""`, `[]`, `{}` or `false`; or a cache variable compared with `==` or `!=`
(a keyed cache that checks path, size or mtime before it is trusted).

Every rule first checks that the path is MCP code (`/mcp/`, `/mcp_`,
`/lsp_mcp/`, `/simple_lsp_mcp/` or `mcp_server` in the path) and skips
comment lines. The repository report (`mcp_perf_lint_sources`) normalises
Windows backslashes before that check, counts every file it was given, and
lists the in-scope ones separately, so a scan that matched nothing still says
how much it looked at.

Run: `bin/simple test test/01_unit/compiler/lint/mcp_perf_lint_spec.spl`.

## Scenarios

### MCP performance lint

#### recognises every MCP path shape and nothing else

<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-LIB
expect(mcp_perf_path_in_scope("src/app/mcp/handler.spl")).to_equal(true)
expect(mcp_perf_path_in_scope("src/app/mcp_t32/tools.spl")).to_equal(true)
expect(mcp_perf_path_in_scope("examples/editor/src/lsp_mcp/handler.spl")).to_equal(true)
expect(mcp_perf_path_in_scope("src/app/simple_lsp_mcp/handler.spl")).to_equal(true)
expect(mcp_perf_path_in_scope("bin/simple_mcp_server")).to_equal(true)
expect(mcp_perf_path_in_scope("src/app/lint/main.spl")).to_equal(false)
```

</details>

#### reports nothing for out-of-scope paths even when the source would fire

<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-LIB
val source = "ENTRY=src/app/mcp/main.spl\nvar RESULT_CACHE = 1\nfn handle_x():\n    rt_dir_walk(root)\n    rt_process_run(cmd)\n"
expect(codes_of(source, "src/app/lint/main.spl")).to_equal("")
```

</details>

#### accepts clean MCP source

<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-LIB
expect(codes_of("fn handle_request():\n    val result = cached_result\n", HANDLER_PATH)).to_equal("")
```

</details>

#### flags a wrapper that assigns or executes a .spl entrypoint

- assignment forms
   - Expected: codes_of("ENTRY=src/app/mcp/main.spl\n", "bin/simple_mcp_server") equals `MCP001`
   - Expected: codes_of("ENTRY_SOURCE=src/app/mcp/main.spl\n", "bin/simple_lsp_mcp_server") equals `MCP001`
- execution forms, shell and Windows cmd
   - Expected: codes_of("exec \"$RUNTIME\" src/app/mcp/main.spl\n", "bin/simple_mcp_server") equals `MCP001`
   - Expected: codes_of("if x; then exec run.spl; fi\n", "bin/t32_mcp_server") equals `MCP001`
   - Expected: codes_of("\"%RUNTIME%\" src\\app\\mcp\\main.spl\n", "bin/simple_mcp_server.cmd") equals `MCP001`
   - Expected: codes_of("\"%RUNTIME%\" x.spl\n", "bin/simple_lsp_mcp_server.cmd") equals `MCP001`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-LIB
step("assignment forms")
expect(codes_of("ENTRY=src/app/mcp/main.spl\n", "bin/simple_mcp_server")).to_equal("MCP001")
expect(codes_of("ENTRY_SOURCE=src/app/mcp/main.spl\n", "bin/simple_lsp_mcp_server")).to_equal("MCP001")
step("execution forms, shell and Windows cmd")
expect(codes_of("exec \"$RUNTIME\" src/app/mcp/main.spl\n", "bin/simple_mcp_server")).to_equal("MCP001")
expect(codes_of("if x; then exec run.spl; fi\n", "bin/t32_mcp_server")).to_equal("MCP001")
expect(codes_of("\"%RUNTIME%\" src\\app\\mcp\\main.spl\n", "bin/simple_mcp_server.cmd")).to_equal("MCP001")
expect(codes_of("\"%RUNTIME%\" x.spl\n", "bin/simple_lsp_mcp_server.cmd")).to_equal("MCP001")
```

</details>

#### accepts wrappers that run compiled artifacts, and ignores comments and non-wrappers

- the same text in an MCP .spl file is not a wrapper
   - Expected: lint_source_entrypoint("ENTRY=src/app/mcp/main.spl\n", HANDLER_PATH).len() equals `0`
   - Expected: lint_source_entrypoint("ENTRY=main.spl\n", "src/app/lint/simple_mcp_server").len() equals `1`
   - Expected: lint_source_entrypoint("ENTRY=main.spl\n", "tools/run_server").len() equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-LIB
expect(codes_of("ENTRY=bin/release/simple_mcp_server.smf\nexec \"$RUNTIME\" \"$ENTRY\"\n", "bin/simple_mcp_server")).to_equal("")
expect(codes_of("\"%RUNTIME%\" server.smf\n", "bin/simple_mcp_server.cmd")).to_equal("")
expect(codes_of("# ENTRY=src/app/mcp/main.spl\n:: exec main.spl\n", "bin/simple_mcp_server")).to_equal("")
step("the same text in an MCP .spl file is not a wrapper")
expect(lint_source_entrypoint("ENTRY=src/app/mcp/main.spl\n", HANDLER_PATH).len()).to_equal(0)
expect(lint_source_entrypoint("ENTRY=main.spl\n", "src/app/lint/simple_mcp_server").len()).to_equal(1)
expect(lint_source_entrypoint("ENTRY=main.spl\n", "tools/run_server").len()).to_equal(0)
```

</details>

#### flags every scan call inside every handler naming style

- the warning names the line of the scan call
   - Expected: lint_full_tree_scan("fn handle_q ():\n    rt_dir_walk(r)\n", HANDLER_PATH)[0].line_num equals `2`


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-LIB
val calls = ["rt_dir_walk(root)", "scan_vault(v)", "walk_directory(d)", "list_all_files(d)", "scan_all_files(d)"]
for call in calls:
    val warnings = lint_full_tree_scan("fn handle_query(x):\n    val f = {call}\n", HANDLER_PATH)
    expect(warnings.len()).to_equal(1)
    expect(warnings[0].message).to_contain("handle_query")
expect(lint_full_tree_scan("me dispatch_tool:\n    rt_dir_walk(r)\n", HANDLER_PATH).len()).to_equal(1)
expect(lint_full_tree_scan("fn _dispatch_tool \n    rt_dir_walk(r)\n", HANDLER_PATH).len()).to_equal(1)
step("the warning names the line of the scan call")
# oracle: the scan sits on line 2 of the source
expect(lint_full_tree_scan("fn handle_q ():\n    rt_dir_walk(r)\n", HANDLER_PATH)[0].line_num).to_equal(2)
```

</details>

#### allows scans in admin flows, non-handlers and comments

<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-LIB
for name in ["handle_reindex", "handle_rebuild_index", "handle_admin_reset", "handle_maintenance"]:
    expect(lint_full_tree_scan("fn {name}():\n    rt_dir_walk(r)\n", HANDLER_PATH).len()).to_equal(0)
expect(lint_full_tree_scan("fn build_index():\n    rt_dir_walk(r)\n", HANDLER_PATH).len()).to_equal(0)
expect(lint_full_tree_scan("fn handle_q():\n    # rt_dir_walk(r)\n    val ok = 1\n", HANDLER_PATH).len()).to_equal(0)
expect(lint_full_tree_scan("fn handle_q():\n    rt_dir_walk(r)\n", "src/app/lint/x.spl").len()).to_equal(0)
```

</details>

#### flags each subprocess form inside a handler

<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-LIB
for call in ["rt_process_run(cmd)", "shell_cmd(line)", "os.exec(argv)"]:
    val warnings = lint_per_request_subprocess("fn dispatch_request():\n    val r = {call}\n", HANDLER_PATH)
    expect(warnings.len()).to_equal(1)
    expect(warnings[0].code).to_equal("MCP003")
expect(lint_per_request_subprocess("me handle_x:\n    shell_cmd(l)\n", HANDLER_PATH).len()).to_equal(1)
```

</details>

#### allows subprocesses in the CLI passthrough, outside handlers, in comments and out of scope

<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-LIB
expect(lint_per_request_subprocess("fn handle_x():\n    rt_process_run(c)\n", "src/app/mcp/cli_passthrough.spl").len()).to_equal(0)
expect(lint_per_request_subprocess("fn run_tool():\n    rt_process_run(c)\n", HANDLER_PATH).len()).to_equal(0)
expect(lint_per_request_subprocess("fn handle_x():\n    # rt_process_run(c)\n", HANDLER_PATH).len()).to_equal(0)
expect(lint_per_request_subprocess("fn handle_x():\n    rt_process_run(c)\n", "src/app/lint/x.spl").len()).to_equal(0)
```

</details>

#### exempts only a handler carrying a cli-passthrough marker with a reason

- the marker above a mutation handler exempts that handler alone
   - Expected: warnings.len() equals `1`
- a marker with no reason, or one separated from the fn by code, exempts nothing
   - Expected: lint_per_request_subprocess("# mcp-perf: cli-passthrough --   \nfn handle_push():\n    shell_cmd(p)\n", HANDLER_PATH).len() equals `1`
   - Expected: lint_per_request_subprocess("# mcp-perf: cli-passthrough -- push\nval X = 1\nfn handle_push():\n    shell_cmd(p)\n", HANDLER_PATH).len() equals `1`


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-LIB
step("the marker above a mutation handler exempts that handler alone")
val marked = "# mcp-perf: cli-passthrough -- jj push mutation\n# runs once per user action\nfn handle_push():\n    shell_cmd(p)\nfn handle_log():\n    shell_cmd(l)\n"
val warnings = lint_per_request_subprocess(marked, HANDLER_PATH)
# oracle: handle_push is marked, handle_log is not
expect(warnings.len()).to_equal(1)
expect(warnings[0].message).to_contain("handle_log")
step("a marker with no reason, or one separated from the fn by code, exempts nothing")
expect(lint_per_request_subprocess("# mcp-perf: cli-passthrough --   \nfn handle_push():\n    shell_cmd(p)\n", HANDLER_PATH).len()).to_equal(1)
expect(lint_per_request_subprocess("# mcp-perf: cli-passthrough -- push\nval X = 1\nfn handle_push():\n    shell_cmd(p)\n", HANDLER_PATH).len()).to_equal(1)
```

</details>

#### flags each cache naming style when the module never invalidates

- one warning per cache variable, each naming its own
   - Expected: two.len() equals `2`


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-LIB
val decls = ["var RESULT_CACHE: text = \"\"", "var result_cache=0", "var cached_tools: [text] = []",
    "var CACHE_INDEX = 0", "var cache_index\t= 0", "var ToolCache_cache"]
for decl in decls:
    val warnings = lint_cache_no_invalidation(decl + "\n", "src/app/mcp/cache.spl")
    expect(warnings.len()).to_equal(1)
    expect(warnings[0].code).to_equal("MCP004")
    expect(warnings[0].line_num).to_equal(1)
step("one warning per cache variable, each naming its own")
val two = lint_cache_no_invalidation("var A_CACHE = 1\nvar B_CACHE = 2\n", "src/app/mcp/cache.spl")
expect(two.len()).to_equal(2)
expect(two[1].message).to_contain("B_CACHE")
```

</details>

#### accepts every recognised invalidation pattern

<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-LIB
val patterns = ["fn invalidate_all():", "fn clear_cache():", "fn reset_cache():",
    "me invalidate():", "me clear_cache():", "me reset_cache():",
    "pub fn bugdb_cache_invalidate():",
    "    RESULT_CACHE = \"\"", "    RESULT_CACHE = nil", "    RESULT_CACHE = None",
    "    RESULT_CACHE = []", "    RESULT_CACHE = {{}}", "    RESULT_CACHE = false",
    "    if RESULT_CACHE == key:", "    if RESULT_CACHE != key:"]
for pattern in patterns:
    val source = "var RESULT_CACHE = 1\n" + pattern + "\n"
    expect(lint_cache_no_invalidation(source, "src/app/mcp/cache.spl").len()).to_equal(0)
```

</details>

#### treats a keyed size/mtime check and a None reset as invalidation, and counters as non-caches

- a cache trusted only when its path, size and mtime still match
   - Expected: lint_cache_no_invalidation(keyed, "src/app/mcp/db.spl").len() equals `0`
- an optional cache key reset to None on an unverifiable store
   - Expected: lint_cache_no_invalidation(reset, "src/app/mcp/ctx.spl").len() equals `0`
- hit, rebuild and miss counters are telemetry, not cached state
   - Expected: lint_cache_no_invalidation(counters, "src/app/mcp/ctx.spl").len() equals `0`
- a declaration initialiser or an overwrite is not invalidation
   - Expected: lint_cache_no_invalidation(never, "src/app/mcp/cache.spl").len() equals `1`


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-LIB
step("a cache trusted only when its path, size and mtime still match")
val keyed = "var _DB_CACHE_SIZE: i64 = 0\nvar _DB_CACHE_ROWS: [text] = []\nfn load(size: i64):\n    if _DB_CACHE_SIZE == size:\n        return\n"
expect(lint_cache_no_invalidation(keyed, "src/app/mcp/db.spl").len()).to_equal(0)
step("an optional cache key reset to None on an unverifiable store")
val reset = "var _CTX_CACHE_KEY: Key? = None\nfn pick():\n    _CTX_CACHE_KEY = None\n"
expect(lint_cache_no_invalidation(reset, "src/app/mcp/ctx.spl").len()).to_equal(0)
step("hit, rebuild and miss counters are telemetry, not cached state")
val counters = "var _CTX_CACHE_HITS = 0\nvar _CTX_CACHE_REBUILDS = 0\nvar cache_miss_count = 0\n"
expect(lint_cache_no_invalidation(counters, "src/app/mcp/ctx.spl").len()).to_equal(0)
step("a declaration initialiser or an overwrite is not invalidation")
val never = "var RESULT_CACHE = []\nfn put(v: text):\n    RESULT_CACHE = [v]\n"
# oracle: the only empty assignment is the declaration itself
expect(lint_cache_no_invalidation(never, "src/app/mcp/cache.spl").len()).to_equal(1)
```

</details>

#### ignores indented, commented, nameless and non-cache declarations

<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-LIB
val cases = ["    var RESULT_CACHE = 1", "\tvar RESULT_CACHE = 1", "# var RESULT_CACHE = 1",
    "var  x_cache = 1", "var count = 1", "val RESULT_CACHE = 1"]
for source in cases:
    expect(lint_cache_no_invalidation(source + "\n", "src/app/mcp/cache.spl").len()).to_equal(0)
expect(lint_cache_no_invalidation("var RESULT_CACHE = 1\n", "src/app/lint/cache.spl").len()).to_equal(0)
```

</details>

#### returns warnings in MCP001 through MCP004 order

<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-LIB
val source = "ENTRY=src/app/mcp/main.spl\nvar RESULT_CACHE: text = \"initial\"\nfn handle_request():\n    val files = rt_dir_walk(root)\n    val result = rt_process_run(command)\n"
expect(codes_of(source, "bin/mcp/test_mcp_server")).to_equal("MCP001,MCP002,MCP003,MCP004")
```

</details>

#### normalises Windows paths so backslash paths are still in scope

<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-LIB
expect(mcp_perf_normalize_path("src\\app\\mcp\\handler.spl")).to_equal("src/app/mcp/handler.spl")
val report = mcp_perf_lint_sources(["src\\app\\mcp\\handler.spl"], ["fn handle_q():\n    rt_dir_walk(r)\n"])
expect(report.in_scope).to_equal(["src/app/mcp/handler.spl"])
expect(report.warnings.len()).to_equal(1)
expect(report.warnings[0].file_path).to_equal("src/app/mcp/handler.spl")
```

</details>

#### counts every scanned file and lists the in-scope ones separately

- one clean MCP file, one dirty MCP file, one non-MCP file
   - Expected: report.scanned.len() equals `3`
   - Expected: report.in_scope.len() equals `2`
   - Expected: report.warnings.len() equals `1`
- the printed lines are each warning, then the summary
   - Expected: lines.len() equals `2`
   - Expected: lines[1] equals `mcp-perf: 1 warning(s) in 2 MCP file(s) of 3 scanned`


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-LIB
step("one clean MCP file, one dirty MCP file, one non-MCP file")
val report = mcp_perf_lint_sources(
    ["src/app/mcp/a.spl", "src/app/mcp/b.spl", "src/app/lint/c.spl"],
    ["fn handle_a():\n    val x = 1\n", "fn handle_b():\n    shell_cmd(l)\n", "fn handle_c():\n    shell_cmd(l)\n"])
expect(report.scanned.len()).to_equal(3)
expect(report.in_scope.len()).to_equal(2)
expect(report.warnings.len()).to_equal(1)
step("the printed lines are each warning, then the summary")
val lines = report.lines()
expect(lines.len()).to_equal(2)
expect(lines[0]).to_start_with("[MCP003] WARNING: src/app/mcp/b.spl:2 -- ")
expect(lines[1]).to_equal("mcp-perf: 1 warning(s) in 2 MCP file(s) of 3 scanned")
```

</details>

#### pairs paths with sources and ignores an unpaired tail

<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-LIB
val report = mcp_perf_lint_sources(["src/app/mcp/a.spl", "src/app/mcp/b.spl"], ["fn handle_a():\n"])
expect(report.scanned).to_equal(["src/app/mcp/a.spl"])
expect(mcp_perf_lint_sources([], []).summary_line()).to_equal("mcp-perf: 0 warning(s) in 0 MCP file(s) of 0 scanned")
```

</details>

#### defaults to the MCP source trees and the production wrapper scripts

- every default target names MCP code: what it holds is in scope
   - Expected: mcp_perf_path_in_scope(target + "/x.spl") is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-LIB
val targets = mcp_perf_default_targets()
expect(targets).to_contain("src/app/mcp")
expect(targets).to_contain("bin/simple_mcp_server")
step("every default target names MCP code: what it holds is in scope")
for target in targets:
    expect(mcp_perf_path_in_scope(target + "/x.spl")).to_equal(true)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 19 |
| Active scenarios | 19 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-SSPEC-LIB`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `63c6ff00aa993d9b32f6bf77c56a9a029e80858972e938da0b43d3894b7a3cc1`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `63c6ff00aa993d9b32f6bf77c56a9a029e80858972e938da0b43d3894b7a3cc1`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `63c6ff00aa993d9b32f6bf77c56a9a029e80858972e938da0b43d3894b7a3cc1`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **80/100**; effective score: **80/100**; blockers: **0**.

SSpec documentization score: 80/100
source: 01_unit/compiler/lint/mcp_perf_lint_spec.spl
mirror: doc/06_spec/01_unit/compiler/lint/mcp_perf_lint_spec.md (current)
findings: 10 blockers: 0
  narrative=100 structure=60 oracle=70
  traceability=100 evidence=70 coverage=100 maintainability=70
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
01_unit/compiler/lint/mcp_perf_lint_spec.spl:1:1: advice SSDOC-ORA-003 [oracle] (-30): 35 unexplained numeric expected value(s)
  why: Reviewers need to know why a magic expected value is authoritative.
  improve: Name the authoritative expected value or add a '# oracle:' explanation.
01_unit/compiler/lint/mcp_perf_lint_spec.spl:57:1: warning SSDOC-BEH-001 [structure] (-10): scenario 'recognises every MCP path shape and nothing else' has no visible step flow
  why: Ordered visible actions make the manual operable.
  improve: Add ordered step("...") calls for meaningful actions.
01_unit/compiler/lint/mcp_perf_lint_spec.spl:66:1: warning SSDOC-BEH-001 [structure] (-10): scenario 'reports nothing for out-of-scope paths even when the source would fire' has no visible step flow
  why: Ordered visible actions make the manual operable.
  improve: Add ordered step("...") calls for meaningful actions.
01_unit/compiler/lint/mcp_perf_lint_spec.spl:71:1: warning SSDOC-BEH-001 [structure] (-10): scenario 'accepts clean MCP source' has no visible step flow
  why: Ordered visible actions make the manual operable.
  improve: Add ordered step("...") calls for meaningful actions.
01_unit/compiler/lint/mcp_perf_lint_spec.spl:79:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'flags a wrapper that assigns or executes a .spl entrypoint' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/compiler/lint/mcp_perf_lint_spec.spl:90:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'accepts wrappers that run compiled artifacts, and ignores comments and non-wrappers' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/compiler/lint/mcp_perf_lint_spec.spl:104:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'flags every scan call inside every handler naming style' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/compiler/lint/mcp_perf_lint_spec.spl:117:1: warning SSDOC-BEH-001 [structure] (-10): scenario 'allows scans in admin flows, non-handlers and comments' has no visible step flow
  why: Ordered visible actions make the manual operable.
  improve: Add ordered step("...") calls for meaningful actions.
doc/06_spec/01_unit/compiler/lint/mcp_perf_lint_spec.md:1:1: advice SSDOC-MNT-005 [maintainability] (-10): generated manual lacks verification or troubleshooting guidance
  why: Operators need recovery and evidence interpretation guidance.
  improve: Author verification and recovery facts in SSpec and regenerate.
doc/06_spec/01_unit/compiler/lint/mcp_perf_lint_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: purpose, audience, assumptions/preconditions, primary workflow, evidence, unsupported/limitations, recovery/troubleshooting
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
