# Live LSP, Formatter Idempotence & MCP Stdio Session E2E

> Verifies the four live developer-tool acceptance paths required for 1.0 production readiness: 1. Live LSP stdio JSON-RPC 2.0 session (`src/app/lsp/main.spl`): framed `initialize`, `initialized`, `textDocument/didOpen` containing non-ASCII UTF-8 source (`val greeting = "안녕-Simple"`), `shutdown`, and `exit`, confirming valid `Content-Length:` responses with server `capabilities` and clean exit code `0`. 2. Canonical formatter idempotence (`compiler.tools.formatter.main.make_formatter`): formatting a fixture with structs, functions, and comments twice produces byte-for-byte identical output (`fmt(fmt(src)) == fmt(src)`). 3. Failing test exit code contract: running a failing `.spl` spec through `simple test` returns a nonzero exit code. 4. Live MCP stdio JSON-RPC session (`src/app/mcp/main.spl`): framed `initialize`, `notifications/initialized`, and `tools/list` followed by stdin EOF returns valid `protocolVersion`, `serverInfo`, and `tools` responses and exits cleanly with code `0`.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 4 | 4 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Live LSP, Formatter Idempotence & MCP Stdio Session E2E

Verifies the four live developer-tool acceptance paths required for 1.0 production readiness: 1. Live LSP stdio JSON-RPC 2.0 session (`src/app/lsp/main.spl`): framed `initialize`, `initialized`, `textDocument/didOpen` containing non-ASCII UTF-8 source (`val greeting = "안녕-Simple"`), `shutdown`, and `exit`, confirming valid `Content-Length:` responses with server `capabilities` and clean exit code `0`. 2. Canonical formatter idempotence (`compiler.tools.formatter.main.make_formatter`): formatting a fixture with structs, functions, and comments twice produces byte-for-byte identical output (`fmt(fmt(src)) == fmt(src)`). 3. Failing test exit code contract: running a failing `.spl` spec through `simple test` returns a nonzero exit code. 4. Live MCP stdio JSON-RPC session (`src/app/mcp/main.spl`): framed `initialize`, `notifications/initialized`, and `tools/list` followed by stdin EOF returns valid `protocolVersion`, `serverInfo`, and `tools` responses and exits cleanly with code `0`.

## At a Glance

| Field | Value |
|-------|-------|
| Feature IDs | #PROD-008 |
| Category | Developer Tools |
| Status | Active |
| Requirements | doc/02_requirements/feature/simple_1_0_production_readiness.md |
| Plan | doc/03_plan/release/1.0.0/simple_1_0_production_readiness_2026-12-06.md |
| Design | doc/05_design/simple_1_0_production_readiness_design.md |
| Research | N/A |
| Source | `test/03_system/app/tools/feature/lsp_fmt_mcp_session_e2e_spec.spl` |
| Updated | 2026-12-06 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview
Verifies the four live developer-tool acceptance paths required for 1.0 production readiness:
1. Live LSP stdio JSON-RPC 2.0 session (`src/app/lsp/main.spl`): framed `initialize`,
   `initialized`, `textDocument/didOpen` containing non-ASCII UTF-8 source (`val greeting = "안녕-Simple"`),
   `shutdown`, and `exit`, confirming valid `Content-Length:` responses with server
   `capabilities` and clean exit code `0`.
2. Canonical formatter idempotence (`compiler.tools.formatter.main.make_formatter`):
   formatting a fixture with structs, functions, and comments twice produces byte-for-byte
   identical output (`fmt(fmt(src)) == fmt(src)`).
3. Failing test exit code contract: running a failing `.spl` spec through `simple test`
   returns a nonzero exit code.
4. Live MCP stdio JSON-RPC session (`src/app/mcp/main.spl`): framed `initialize`,
   `notifications/initialized`, and `tools/list` followed by stdin EOF returns valid
   `protocolVersion`, `serverInfo`, and `tools` responses and exits cleanly with code `0`.

## Syntax
```simple
use compiler.tools.formatter.main.{make_formatter}
use std.nogc_sync_mut.io.process_ops.{process_run}
use app.io.mod.{env_get}
```

## Operator workflow
```bash
bin/simple test test/03_system/app/tools/feature/lsp_fmt_mcp_session_e2e_spec.spl
```

## Compatibility and limitations
Spawns real child processes for `src/app/lsp/main.spl`, `src/app/mcp/main.spl`, and
`simple test` using scoped temporary directories that are always removed after each scenario.

## Scenarios

### Live LSP, formatter idempotence, failing test exit, and MCP stdio E2E

#### live LSP stdio JSON-RPC 2.0 session

#### completes initialize, UTF-8 didOpen, shutdown, and exit with valid Content-Length framing

- Build Content-Length framed LSP session including non-ASCII UTF-8 didOpen text
- Run live src/app/lsp/main.spl over stdio and collect framed output
- Assert clean exit code 0, valid framing, capabilities response, and shutdown response
   - Expected: cleaned is true
   - Expected: code equals `0`
   - Expected: stdout does not contain `"error":`


<details>
<summary>Executable SSpec</summary>

Runnable source: 22 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Build Content-Length framed LSP session including non-ASCII UTF-8 didOpen text")
val init_msg = "{{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{{\"processId\":null,\"rootUri\":null,\"capabilities\":{{}}}}}}"
val initialized_msg = "{{\"jsonrpc\":\"2.0\",\"method\":\"initialized\",\"params\":{{}}}}"
val did_open_msg = "{{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didOpen\",\"params\":{{\"textDocument\":{{\"uri\":\"file:///tmp/lsp_utf8_e2e.spl\",\"languageId\":\"simple\",\"version\":1,\"text\":\"val greeting = \\\"안녕-Simple\\\"\\nfn add(a: i64, b: i64) -> i64:\\n    a + b\\n\"}}}}}}"
val shutdown_msg = "{{\"jsonrpc\":\"2.0\",\"id\":2,\"method\":\"shutdown\",\"params\":null}}"
val exit_msg = "{{\"jsonrpc\":\"2.0\",\"method\":\"exit\",\"params\":null}}"
val payload = frame_jsonrpc(init_msg) + frame_jsonrpc(initialized_msg) + frame_jsonrpc(did_open_msg) + frame_jsonrpc(shutdown_msg) + frame_jsonrpc(exit_msg)

step("Run live src/app/lsp/main.spl over stdio and collect framed output")
val (stdout, _stderr, code, cleaned) = run_framed_stdio_entry("src/app/lsp/main.spl", payload, "simple-lsp-e2e-")

step("Assert clean exit code 0, valid framing, capabilities response, and shutdown response")
expect(cleaned).to_equal(true)
expect(code).to_equal(0)
expect(stdout).to_start_with("Content-Length: ")
expect(count_valid_content_length_frames(stdout)).to_be_greater_than(1)
expect(stdout).to_contain("\"id\":1")
expect(stdout).to_contain("\"capabilities\":")
expect(stdout).to_contain("\"simple-lsp\"")
expect(stdout).to_contain("\"id\":2")
expect(stdout).to_contain("\"result\":null")
expect(stdout.contains("\"error\":")).to_equal(false)
```

</details>

#### canonical formatter idempotence

#### satisfies fmt(fmt(src)) == fmt(src) byte-for-byte on structs, functions, and comments

- Prepare a Simple source fixture containing comments, a struct, and functions
- Format the fixture once and then format the formatted output a second time
   - Expected: first_res.is_ok() is true
   - Expected: second_res.is_ok() is true
- Assert byte-for-byte idempotence and preservation of fixture constructs
   - Expected: second equals `first`
   - Expected: second.byte_len() equals `first.byte_len()`


<details>
<summary>Executable SSpec</summary>

Runnable source: 20 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Prepare a Simple source fixture containing comments, a struct, and functions")
val fixture = "# Fixture header comment\nstruct Point:\n    x:  i64\n    y:  i64\n\n# Compute Manhattan distance from origin\nfn manhattan(p: Point) -> i64:\n    val dx =   p.x\n    val dy =   p.y\n    dx + dy\n\nfn greet() -> text:\n    val msg = \"안녕-Simple\"\n    msg\n"

step("Format the fixture once and then format the formatted output a second time")
val formatter = make_formatter()
val first_res = formatter.format_source(fixture)
expect(first_res.is_ok()).to_equal(true)
val first = first_res.unwrap()

val second_res = formatter.format_source(first)
expect(second_res.is_ok()).to_equal(true)
val second = second_res.unwrap()

step("Assert byte-for-byte idempotence and preservation of fixture constructs")
expect(first).to_contain("struct Point:")
expect(first).to_contain("fn manhattan(p: Point) -> i64:")
expect(first).to_contain("# Compute Manhattan distance from origin")
expect(first).to_contain("\"안녕-Simple\"")
expect(second).to_equal(first)
expect(second.byte_len()).to_equal(first.byte_len())
```

</details>

#### test runner failing spec exit code

#### returns a nonzero exit code when an executed spec fails

- Create an isolated temporary failing spec file
   - Expected: scope != "" is true
   - Expected: file_write(failing_spec, spec_source) is true
- Execute the failing spec through the Simple test runner
- Assert cleanup succeeded and the test runner exited nonzero
   - Expected: cleaned is true
   - Expected: code != 0 is true
   - Expected: saw_failure_report is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 20 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Create an isolated temporary failing spec file")
val scope = match secure_temp_dir(get_temp_dir(), "simple-fail-spec-e2e-"):
    Ok(path): path
    Err(_reason): ""
expect(scope != "").to_equal(true)
val failing_spec = scope + "/intentional_failure_spec.spl"
val spec_source = "use std.spec.{{describe, it, expect}}\n\ndescribe \"Intentional failure probe\":\n    it \"fails with an expectation mismatch\":\n        expect(1 + 1).to_equal(3)\n"
expect(file_write(failing_spec, spec_source)).to_equal(true)

step("Execute the failing spec through the Simple test runner")
val simple_bin = resolve_simple_binary()
val (stdout, stderr, code) = process_run(simple_bin, ["test", failing_spec])
val cleaned = dir_remove_all(scope)

step("Assert cleanup succeeded and the test runner exited nonzero")
expect(cleaned).to_equal(true)
expect(code != 0).to_equal(true)
val combined = stdout + "\n" + stderr
val saw_failure_report = combined.contains("failed=1") or combined.contains("1 failed") or combined.contains("FAIL")
expect(saw_failure_report).to_equal(true)
```

</details>

#### live MCP stdio JSON-RPC session and EOF shutdown

#### serves framed initialize and tools/list then exits cleanly on stdin EOF

- Build Content-Length framed MCP initialize, initialized, and tools/list session
- Run live src/app/mcp/main.spl over stdio until stdin EOF
- Assert clean exit code 0 on EOF with valid protocolVersion, serverInfo, and tools frames
   - Expected: cleaned is true
   - Expected: code equals `0`
   - Expected: stdout does not contain `"error":`


<details>
<summary>Executable SSpec</summary>

Runnable source: 20 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Build Content-Length framed MCP initialize, initialized, and tools/list session")
val init_msg = "{{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{{\"protocolVersion\":\"2025-06-18\",\"capabilities\":{{}},\"clientInfo\":{{\"name\":\"e2e-spec\",\"version\":\"1.0\"}}}}}}"
val initialized_msg = "{{\"jsonrpc\":\"2.0\",\"method\":\"notifications/initialized\",\"params\":{{}}}}"
val tools_list_msg = "{{\"jsonrpc\":\"2.0\",\"id\":2,\"method\":\"tools/list\",\"params\":{{}}}}"
val payload = frame_jsonrpc(init_msg) + frame_jsonrpc(initialized_msg) + frame_jsonrpc(tools_list_msg)

step("Run live src/app/mcp/main.spl over stdio until stdin EOF")
val (stdout, _stderr, code, cleaned) = run_framed_stdio_entry("src/app/mcp/main.spl", payload, "simple-mcp-e2e-")

step("Assert clean exit code 0 on EOF with valid protocolVersion, serverInfo, and tools frames")
expect(cleaned).to_equal(true)
expect(code).to_equal(0)
expect(stdout).to_start_with("Content-Length: ")
expect(count_valid_content_length_frames(stdout)).to_be_greater_than(1)
expect(stdout).to_contain("\"protocolVersion\":\"2025-06-18\"")
expect(stdout).to_contain("\"serverInfo\":")
expect(stdout).to_contain("\"simple-mcp-full\"")
expect(stdout).to_contain("\"tools\":[")
expect(stdout).to_contain("\"inputSchema\":")
expect(stdout.contains("\"error\":")).to_equal(false)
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


## Related Documentation

- **Requirements:** `doc/02_requirements/feature/simple_1_0_production_readiness.md`
- **Plan:** `doc/03_plan/release/1.0.0/simple_1_0_production_readiness_2026-12-06.md`
- **Design:** `doc/05_design/simple_1_0_production_readiness_design.md`


</details>
