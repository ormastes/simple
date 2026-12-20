# Mcp Stdio Integration Specification

> Tests covering MCP Protocol Runtime.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 16 | 16 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Mcp Stdio Integration Specification

## Scenarios

### MCP Protocol Runtime

#### detects JSONL and framed transport independently for consecutive messages

- Send JSONL, framed, then JSONL pings on one native stdin stream
   - Expected: send_mcp(input) equals `jsonl_first + mcp_msg(framed_body) + jsonl_last`


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Send JSONL, framed, then JSONL pings on one native stdin stream")
val jsonl_first = mcp_ping_reply("61")
val framed_body = "{" + "\"jsonrpc\":\"2.0\",\"id\":62,\"result\":" + "{" + "}" + "}"
val jsonl_last = mcp_ping_reply("63")
val input = mcp_jsonl(mcp_ping_body("61")) + mcp_msg(mcp_ping_body("62")) + mcp_jsonl(mcp_ping_body("63"))
expect(send_mcp(input)).to_equal(jsonl_first + mcp_msg(framed_body) + jsonl_last)
```

</details>

#### checks complete frame boundaries instead of counting header strings

- Reject truncated lengths, invalid lengths and trailing bytes in captured server output
   - Expected: has_valid_content_length_frames(valid) is true
   - Expected: has_valid_content_length_frames("Content-Length: 1\r\n\r\n" + body + mcp_msg(body)) is false
   - Expected: has_valid_content_length_frames("Content-Length: -1\r\n\r\n" + body + mcp_msg(body)) is false
   - Expected: has_valid_content_length_frames("Content-Length: 999\r\n\r\n" + body + mcp_msg(body)) is false
   - Expected: has_valid_content_length_frames("Content-Length: 18446744073709551618\r\n\r\n" + body + mcp_msg(body)) is false
   - Expected: has_valid_content_length_frames(valid + "unexpected stdout") is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Reject truncated lengths, invalid lengths and trailing bytes in captured server output")
val body = "{" + "}"
val valid = mcp_msg(body) + mcp_msg(body)
expect(has_valid_content_length_frames(valid)).to_equal(true)
expect(has_valid_content_length_frames("Content-Length: 1\r\n\r\n" + body + mcp_msg(body))).to_equal(false)
expect(has_valid_content_length_frames("Content-Length: -1\r\n\r\n" + body + mcp_msg(body))).to_equal(false)
expect(has_valid_content_length_frames("Content-Length: 999\r\n\r\n" + body + mcp_msg(body))).to_equal(false)
expect(has_valid_content_length_frames("Content-Length: 18446744073709551618\r\n\r\n" + body + mcp_msg(body))).to_equal(false)
expect(has_valid_content_length_frames(valid + "unexpected stdout")).to_equal(false)
```

</details>

#### rejects non-object JSONL roots and still handles the following request

- Send an invalid JSON value followed by a correlated ping over real stdin
   - Expected: output equals `invalid_reply + mcp_ping_reply("43")`


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Send an invalid JSON value followed by a correlated ping over real stdin")
val invalid_roots = ["[]", "null", "true", "7", "\"text\""]
val invalid_reply = "{" + "\"jsonrpc\":\"2.0\",\"id\":null,\"error\":" + "{" + "\"code\":-32600,\"message\":\"Invalid Request\"" + "}" + "}" + "\n"
for invalid_root in invalid_roots:
    val output = send_mcp(mcp_jsonl(invalid_root) + mcp_jsonl(mcp_ping_body("43")))
    expect(output).to_equal(invalid_reply + mcp_ping_reply("43"))
```

</details>

#### does not answer no-ID requests or promote nested IDs into request IDs

- Send two notifications followed by one correlated ping
   - Expected: output equals `mcp_ping_reply("37")`


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Send two notifications followed by one correlated ping")
val no_id = "{" + "\"jsonrpc\":\"2.0\",\"method\":\"ping\"" + "}"
val nested = "{" + "\"jsonrpc\":\"2.0\",\"method\":\"initialize\",\"params\":" + "{" + "\"clientInfo\":" + "{" + "\"id\":\"nested-client\"" + "}" + "}" + "}"
val output = send_mcp(mcp_jsonl(no_id) + mcp_jsonl(nested) + mcp_jsonl(mcp_ping_body("37")))
expect(output).to_equal(mcp_ping_reply("37"))
```

</details>

#### does not dispatch a nested method instead of the root method

- Put a known method inside params of an unknown root request
   - Expected: output contains `"id":"root-method"`
   - Expected: output contains `"code":-32601`
   - Expected: output does not contain `"result":`


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Put a known method inside params of an unknown root request")
val params = "{" + "\"method\":\"ping\",\"id\":99" + "}"
val output = send_mcp(generic_request("root-method", "not/a/method", params))
expect(output.contains("\"id\":\"root-method\"")).to_equal(true)
expect(output.contains("\"code\":-32601")).to_equal(true)
expect(output.contains("\"result\":")).to_equal(false)
```

</details>

#### rejects an explicit null ID without inventing initialize ID one

- Send an invalid null-ID MCP request
   - Expected: output contains `"id":null`
   - Expected: output contains `"code":-32600`
   - Expected: output does not contain `"id":"1"`
   - Expected: output does not contain `"result":`


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Send an invalid null-ID MCP request")
val request = "{" + "\"jsonrpc\":\"2.0\",\"id\":null,\"method\":\"initialize\"" + "}"
val output = send_mcp(mcp_jsonl(request))
expect(output.contains("\"id\":null")).to_equal(true)
expect(output.contains("\"code\":-32600")).to_equal(true)
expect(output.contains("\"id\":\"1\"")).to_equal(false)
expect(output.contains("\"result\":")).to_equal(false)
```

</details>

#### decodes escaped protocol key and method spellings

- Resolve JSON Unicode escapes before selecting the ping handler
   - Expected: send_mcp(mcp_jsonl(request)) equals `mcp_ping_reply("41")`


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Resolve JSON Unicode escapes before selecting the ping handler")
val request = "{" + "\"jsonrpc\":\"2.0\",\"id\":41,\"me\\u0074hod\":\"pi\\u006eg\"" + "}"
expect(send_mcp(mcp_jsonl(request))).to_equal(mcp_ping_reply("41"))
```

</details>

#### builds the Windows stdin command with native separators

<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val command = match mcp_stdin_command("bin/simple_mcp_server.cmd", "C:/temp-scope/input.txt", true):
    Ok(value): value
    Err(reason): reason
expect(command).to_equal("bin\\simple_mcp_server.cmd < C:\\temp-scope\\input.txt")
```

</details>

#### rejects Windows variable expansion and injected command delimiters

<details>
<summary>Executable SSpec</summary>

Runnable source: 16 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val expansion_rejected = match mcp_stdin_command("C:/%MCP%/server.exe", "C:/input.txt", true):
    Ok(value): false
    Err(reason): reason.contains("expansion")
val newline_rejected = match mcp_stdin_command("C:/server.exe\nwhoami", "C:/input.txt", true):
    Ok(value): false
    Err(reason): reason.contains("line breaks")
val spaced_input_rejected = match mcp_stdin_command("C:/server.exe", "C:/private scope/input.txt", true):
    Ok(value): false
    Err(reason): reason.contains("spaces")
val spaced_server_rejected = match mcp_stdin_command("C:/Program Files/MCP/server.exe", "C:/input.txt", true):
    Ok(value): false
    Err(reason): reason.contains("spaces")
expect(expansion_rejected).to_equal(true)
expect(newline_rejected).to_equal(true)
expect(spaced_input_rejected).to_equal(true)
expect(spaced_server_rejected).to_equal(true)
```

</details>

#### quotes apostrophes in POSIX stdin paths

<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val command = match mcp_stdin_command("/private/MCP's/server", "/private/input.txt", false):
    Ok(value): value
    Err(reason): reason
expect(command).to_equal("exec '/private/MCP'\"'\"'s/server' < '/private/input.txt'")
```

</details>

<details>
<summary>Advanced: reads editor MCP arguments only from params.arguments</summary>

#### reads editor MCP arguments only from params.arguments

**Manual warnings:**
- unused step metadata: Operator prepares an editor note (expected a following executable manual step)
- unused step metadata: Operator prepares a scoped-argument editor note (expected a following executable manual step)


- Operator prepares an editor note
   - API capture: after_step
   - Evidence: API response verified by 2 expected checks
   - Expected: "secure_temp_dir: " + reason equals ``
   - Expected: file_write(path, "# MCP Note\n\nhello editor\n") is true
- Operator opens and reads the note through the safe editor tools
   - API capture: after_step
   - Evidence: API response verified by 10 expected checks
   - Expected: output contains `"name":"editor.open_file"`
   - Expected: output contains `"name":"editor.read_buffer"`
   - Expected: output contains `"name":"editor.list_open_files"`
   - Expected: output does not contain `"name":"editor.edit"`
   - Expected: output does not contain `"name":"editor.search"`
   - Expected: output does not contain `"name":"editor.diagnostics"`
   - Expected: output contains `"opened " + path`
   - Expected: output contains `hello editor`
   - Expected: output contains `path`
   - Expected: output does not contain `"error":`
- Operator prepares a scoped-argument editor note
   - API capture: after_step
   - Evidence: API response verified by 2 expected checks
   - Expected: "secure_temp_dir: " + reason equals ``
   - Expected: file_write(path, "# Scoped Argument\n\nfrom arguments\n") is true
- Operator verifies editor.open_file reads params.arguments.path
   - API capture: after_step
   - Evidence: API response verified by 4 expected checks
   - Expected: output contains `"opened " + path`
   - Expected: output contains `from arguments`
   - Expected: output does not contain `wrong_top_level`
   - Expected: output does not contain `"error":`


<details>
<summary>Executable SSpec</summary>

Runnable source: 46 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# Host-portable note scope (no raw /tmp writes).
val scope = match secure_temp_dir(get_temp_dir(), "simple-mcp-editor-"):
    Ok(dir): dir.replace("\\", "/")
    Err(reason):
        expect("secure_temp_dir: " + reason).to_equal("")
        ""
val path = scope + "/simple_mcp_editor_note.md"
expect(file_write(path, "# MCP Note\n\nhello editor\n")).to_equal(true)
val init = "{\"jsonrpc\":\"2.0\",\"id\":\"1\",\"method\":\"initialize\",\"params\":{\"protocolVersion\":\"2025-06-18\",\"capabilities\":{},\"clientInfo\":{\"name\":\"spec\",\"version\":\"1.0\"" + "}" + "}" + "}"
val list_req = "{\"jsonrpc\":\"2.0\",\"id\":\"2\",\"method\":\"tools/list\",\"params\":{}}"
val list_req2 = "{\"jsonrpc\":\"2.0\",\"id\":\"2b\",\"method\":\"tools/list\",\"params\":{}}"
val open_req = "{\"jsonrpc\":\"2.0\",\"id\":\"3\",\"method\":\"tools/call\",\"params\":{\"name\":\"editor.open_file\",\"arguments\":{\"path\":\"" + path + "\"" + "}" + "}" + "}"
val read_req = "{\"jsonrpc\":\"2.0\",\"id\":\"4\",\"method\":\"tools/call\",\"params\":{\"name\":\"editor.read_buffer\",\"arguments\":{" + "}" + "}" + "}"
val files_req = "{\"jsonrpc\":\"2.0\",\"id\":\"5\",\"method\":\"tools/call\",\"params\":{\"name\":\"editor.list_open_files\",\"arguments\":{" + "}" + "}" + "}"
val input = mcp_jsonl(init) + mcp_jsonl("{\"jsonrpc\":\"2.0\",\"method\":\"initialized\",\"params\":{}}") + mcp_jsonl(list_req) + mcp_jsonl(list_req2) + mcp_jsonl(open_req) + mcp_jsonl(read_req) + mcp_jsonl(files_req)
val output = send_mcp(input)
expect(output.contains("\"name\":\"editor.open_file\"")).to_equal(true)
expect(output.contains("\"name\":\"editor.read_buffer\"")).to_equal(true)
expect(output.contains("\"name\":\"editor.list_open_files\"")).to_equal(true)
expect(output.contains("\"name\":\"editor.edit\"")).to_equal(false)
expect(output.contains("\"name\":\"editor.search\"")).to_equal(false)
expect(output.contains("\"name\":\"editor.diagnostics\"")).to_equal(false)
expect(output.contains("opened " + path)).to_equal(true)
expect(output.contains("hello editor")).to_equal(true)
expect(output.contains(path)).to_equal(true)
expect(output.contains("\"error\":")).to_equal(false)
val _removed_editor = dir_remove_all(scope)

# Host-portable note scope (no raw /tmp writes).
val scope = match secure_temp_dir(get_temp_dir(), "simple-mcp-editor-"):
    Ok(dir): dir.replace("\\", "/")
    Err(reason):
        expect("secure_temp_dir: " + reason).to_equal("")
        ""
val path = scope + "/simple_mcp_editor_scoped_arg_note.md"
expect(file_write(path, "# Scoped Argument\n\nfrom arguments\n")).to_equal(true)
val init = "{\"jsonrpc\":\"2.0\",\"id\":\"1\",\"method\":\"initialize\",\"params\":{\"protocolVersion\":\"2025-06-18\",\"capabilities\":{},\"clientInfo\":{\"name\":\"spec\",\"version\":\"1.0\"" + "}" + "}" + "}"
val open_req = "{\"jsonrpc\":\"2.0\",\"id\":\"2\",\"method\":\"tools/call\",\"params\":{\"name\":\"editor.open_file\",\"path\":\"/tmp/wrong_top_level.md\",\"arguments\":{\"path\":\"" + path + "\"" + "}" + "}" + "}"
val read_req = "{\"jsonrpc\":\"2.0\",\"id\":\"3\",\"method\":\"tools/call\",\"params\":{\"name\":\"editor.read_buffer\",\"arguments\":{" + "}" + "}" + "}"
val input = mcp_jsonl(init) + mcp_jsonl("{\"jsonrpc\":\"2.0\",\"method\":\"initialized\",\"params\":{}}") + mcp_jsonl(open_req) + mcp_jsonl(read_req)
val output = send_mcp(input)
expect(output.contains("opened " + path)).to_equal(true)
expect(output.contains("from arguments")).to_equal(true)
expect(output.contains("wrong_top_level")).to_equal(false)
expect(output.contains("\"error\":")).to_equal(false)
val _removed = dir_remove_all(scope)
```

</details>


</details>

#### advertises and dispatches the safe shared editor MCP subset

**Manual warnings:**
- unused step metadata: Operator prepares an editor note (expected a following executable manual step)


- Operator sends the initialized notification and lists tools
   - Protocol capture: after_step
   - Evidence: protocol response verified by 7 expected checks
   - Expected: exec_evidence.body contains `input: initialize, initialized, tools/list`
   - Expected: protocol_evidence.body contains `params: jsonrpc=2.0; method=tools/list; id=2`
   - Expected: protocol_evidence.body contains `response fields: protocolVersion=2025-06-18; result.tools=present; error=absent`
   - Expected: output contains `"protocolVersion":"2025-06-18"`
   - Expected: output contains `"result":{"tools":[`
   - Expected: output contains `"name":"debug_create_session"`
   - Expected: output does not contain `"error":`
- Operator prepares an editor note
   - API capture: after_step
   - Evidence: API response verified by 2 expected checks
   - Expected: "secure_temp_dir: " + reason equals ``
   - Expected: file_write(path, "# MCP Note\n\nhello editor\n") is true
- Operator opens and reads the note through the safe editor tools
   - API capture: after_step
   - Evidence: API response verified by 10 expected checks
   - Expected: output contains `"name":"editor.open_file"`
   - Expected: output contains `"name":"editor.read_buffer"`
   - Expected: output contains `"name":"editor.list_open_files"`
   - Expected: output does not contain `"name":"editor.edit"`
   - Expected: output does not contain `"name":"editor.search"`
   - Expected: output does not contain `"name":"editor.diagnostics"`
   - Expected: output contains `"opened " + path`
   - Expected: output contains `hello editor`
   - Expected: output contains `path`
   - Expected: output does not contain `"error":`


<details>
<summary>Executable SSpec</summary>

Runnable source: 60 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val init = "{\"jsonrpc\":\"2.0\",\"id\":\"1\",\"method\":\"initialize\",\"params\":{\"protocolVersion\":\"2025-06-18\",\"capabilities\":{},\"clientInfo\":{\"name\":\"spec\",\"version\":\"1.0\"" + "}" + "}" + "}"
val req = "{\"jsonrpc\":\"2.0\",\"id\":\"2\",\"method\":\"tools/list\",\"params\":{}}"
val req2 = "{\"jsonrpc\":\"2.0\",\"id\":\"2b\",\"method\":\"tools/list\",\"params\":{}}"
val input = mcp_jsonl(init) + mcp_jsonl("{\"jsonrpc\":\"2.0\",\"method\":\"initialized\",\"params\":{}}") + mcp_jsonl(req) + mcp_jsonl(req2)
val output = send_mcp(input)
val exec_evidence = capture_exec_detailed(
    "MCP stdio tools/list execution",
    "bin/simple_mcp_server",
    "stdio JSON-RPC over stdin",
    "initialize, initialized, tools/list",
    "initialize result and tools/list result",
    "stderr redirected during protocol smoke",
    0
)
val protocol_evidence = capture_api_protocol_fields(
    "MCP tools/list protocol exchange",
    "JSON-RPC",
    "stdio:tools/list",
    ["jsonrpc", "method", "id"],
    ["2.0", "tools/list", "2"],
    ["transport"],
    ["stdio"],
    ["protocolVersion", "result.tools", "error"],
    ["2025-06-18", "present", "absent"]
)
expect(exec_evidence.body.contains("input: initialize, initialized, tools/list")).to_equal(true)
expect(protocol_evidence.body.contains("params: jsonrpc=2.0; method=tools/list; id=2")).to_equal(true)
expect(protocol_evidence.body.contains("response fields: protocolVersion=2025-06-18; result.tools=present; error=absent")).to_equal(true)
expect(output.contains("\"protocolVersion\":\"2025-06-18\"")).to_equal(true)
expect(output.contains("\"result\":{\"tools\":[")).to_equal(true)
expect(output.contains("\"name\":\"debug_create_session\"")).to_equal(true)
expect(output.contains("\"error\":")).to_equal(false)

# Host-portable note scope (no raw /tmp writes).
val scope = match secure_temp_dir(get_temp_dir(), "simple-mcp-editor-"):
    Ok(dir): dir.replace("\\", "/")
    Err(reason):
        expect("secure_temp_dir: " + reason).to_equal("")
        ""
val path = scope + "/simple_mcp_editor_note.md"
expect(file_write(path, "# MCP Note\n\nhello editor\n")).to_equal(true)
val init = "{\"jsonrpc\":\"2.0\",\"id\":\"1\",\"method\":\"initialize\",\"params\":{\"protocolVersion\":\"2025-06-18\",\"capabilities\":{},\"clientInfo\":{\"name\":\"spec\",\"version\":\"1.0\"" + "}" + "}" + "}"
val list_req = "{\"jsonrpc\":\"2.0\",\"id\":\"2\",\"method\":\"tools/list\",\"params\":{}}"
val list_req2 = "{\"jsonrpc\":\"2.0\",\"id\":\"2b\",\"method\":\"tools/list\",\"params\":{}}"
val open_req = "{\"jsonrpc\":\"2.0\",\"id\":\"3\",\"method\":\"tools/call\",\"params\":{\"name\":\"editor.open_file\",\"arguments\":{\"path\":\"" + path + "\"" + "}" + "}" + "}"
val read_req = "{\"jsonrpc\":\"2.0\",\"id\":\"4\",\"method\":\"tools/call\",\"params\":{\"name\":\"editor.read_buffer\",\"arguments\":{" + "}" + "}" + "}"
val files_req = "{\"jsonrpc\":\"2.0\",\"id\":\"5\",\"method\":\"tools/call\",\"params\":{\"name\":\"editor.list_open_files\",\"arguments\":{" + "}" + "}" + "}"
val input = mcp_jsonl(init) + mcp_jsonl("{\"jsonrpc\":\"2.0\",\"method\":\"initialized\",\"params\":{}}") + mcp_jsonl(list_req) + mcp_jsonl(list_req2) + mcp_jsonl(open_req) + mcp_jsonl(read_req) + mcp_jsonl(files_req)
val output = send_mcp(input)
expect(output.contains("\"name\":\"editor.open_file\"")).to_equal(true)
expect(output.contains("\"name\":\"editor.read_buffer\"")).to_equal(true)
expect(output.contains("\"name\":\"editor.list_open_files\"")).to_equal(true)
expect(output.contains("\"name\":\"editor.edit\"")).to_equal(false)
expect(output.contains("\"name\":\"editor.search\"")).to_equal(false)
expect(output.contains("\"name\":\"editor.diagnostics\"")).to_equal(false)
expect(output.contains("opened " + path)).to_equal(true)
expect(output.contains("hello editor")).to_equal(true)
expect(output.contains(path)).to_equal(true)
expect(output.contains("\"error\":")).to_equal(false)
val _removed_editor = dir_remove_all(scope)
```

</details>

#### returns tool-level isError for unknown tool

- Operator sends a Content-Length framed initialize request
   - Protocol capture: after_step
   - Evidence: protocol response verified by 3 expected checks
   - Expected: output contains `"protocolVersion":"2025-06-18"`
   - Expected: output contains `"serverInfo":{"name":"simple-mcp-full"`
   - Expected: output does not contain `"error":`
- Operator calls an unknown tool to verify tool-level errors
   - Protocol capture: after_step
   - Evidence: protocol response verified by 3 expected checks
   - Expected: output contains `"isError":true`
   - Expected: output contains `Unknown tool`
   - Expected: output does not contain `"error":`


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val input = init_request("1")
val output = send_mcp(input)
expect(output.contains("\"protocolVersion\":\"2025-06-18\"")).to_equal(true)
expect(output.contains("\"serverInfo\":{\"name\":\"simple-mcp-full\"")).to_equal(true)
expect(output.contains("\"error\":")).to_equal(false)

val init = "{\"jsonrpc\":\"2.0\",\"id\":\"1\",\"method\":\"initialize\",\"params\":{\"protocolVersion\":\"2025-06-18\",\"capabilities\":{},\"clientInfo\":{\"name\":\"spec\",\"version\":\"1.0\"" + "}" + "}" + "}"
val req = "{\"jsonrpc\":\"2.0\",\"id\":\"2\",\"method\":\"tools/call\",\"params\":{\"name\":\"no_such_tool\",\"arguments\":{" + "}" + "}" + "}"
val input = mcp_jsonl(init) + mcp_jsonl("{\"jsonrpc\":\"2.0\",\"method\":\"initialized\",\"params\":{}}") + mcp_jsonl(req)
val output = send_mcp(input)
expect(output.contains("\"isError\":true")).to_equal(true)
expect(output.contains("Unknown tool")).to_equal(true)
expect(output.contains("\"error\":")).to_equal(false)
```

</details>

#### survives initialize followed by tools/list on the same server process

- Operator sends a Content-Length framed initialize request
   - Protocol capture: after_step
   - Evidence: protocol response verified by 3 expected checks
   - Expected: output contains `"protocolVersion":"2025-06-18"`
   - Expected: output contains `"serverInfo":{"name":"simple-mcp-full"`
   - Expected: output does not contain `"error":`
- Operator sends the initialized notification and lists tools
   - Protocol capture: after_step
   - Evidence: protocol response verified by 7 expected checks
   - Expected: exec_evidence.body contains `input: initialize, initialized, tools/list`
   - Expected: protocol_evidence.body contains `params: jsonrpc=2.0; method=tools/list; id=2`
   - Expected: protocol_evidence.body contains `response fields: protocolVersion=2025-06-18; result.tools=present; error=absent`
   - Expected: output contains `"protocolVersion":"2025-06-18"`
   - Expected: output contains `"result":{"tools":[`
   - Expected: output contains `"name":"debug_create_session"`
   - Expected: output does not contain `"error":`


<details>
<summary>Executable SSpec</summary>

Runnable source: 38 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val input = init_request("1")
val output = send_mcp(input)
expect(output.contains("\"protocolVersion\":\"2025-06-18\"")).to_equal(true)
expect(output.contains("\"serverInfo\":{\"name\":\"simple-mcp-full\"")).to_equal(true)
expect(output.contains("\"error\":")).to_equal(false)

val init = "{\"jsonrpc\":\"2.0\",\"id\":\"1\",\"method\":\"initialize\",\"params\":{\"protocolVersion\":\"2025-06-18\",\"capabilities\":{},\"clientInfo\":{\"name\":\"spec\",\"version\":\"1.0\"" + "}" + "}" + "}"
val req = "{\"jsonrpc\":\"2.0\",\"id\":\"2\",\"method\":\"tools/list\",\"params\":{}}"
val req2 = "{\"jsonrpc\":\"2.0\",\"id\":\"2b\",\"method\":\"tools/list\",\"params\":{}}"
val input = mcp_jsonl(init) + mcp_jsonl("{\"jsonrpc\":\"2.0\",\"method\":\"initialized\",\"params\":{}}") + mcp_jsonl(req) + mcp_jsonl(req2)
val output = send_mcp(input)
val exec_evidence = capture_exec_detailed(
    "MCP stdio tools/list execution",
    "bin/simple_mcp_server",
    "stdio JSON-RPC over stdin",
    "initialize, initialized, tools/list",
    "initialize result and tools/list result",
    "stderr redirected during protocol smoke",
    0
)
val protocol_evidence = capture_api_protocol_fields(
    "MCP tools/list protocol exchange",
    "JSON-RPC",
    "stdio:tools/list",
    ["jsonrpc", "method", "id"],
    ["2.0", "tools/list", "2"],
    ["transport"],
    ["stdio"],
    ["protocolVersion", "result.tools", "error"],
    ["2025-06-18", "present", "absent"]
)
expect(exec_evidence.body.contains("input: initialize, initialized, tools/list")).to_equal(true)
expect(protocol_evidence.body.contains("params: jsonrpc=2.0; method=tools/list; id=2")).to_equal(true)
expect(protocol_evidence.body.contains("response fields: protocolVersion=2025-06-18; result.tools=present; error=absent")).to_equal(true)
expect(output.contains("\"protocolVersion\":\"2025-06-18\"")).to_equal(true)
expect(output.contains("\"result\":{\"tools\":[")).to_equal(true)
expect(output.contains("\"name\":\"debug_create_session\"")).to_equal(true)
expect(output.contains("\"error\":")).to_equal(false)
```

</details>

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Source | `test/02_integration/app/mcp_stdio_integration_spec.spl` |
| Updated | 2026-12-17 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

Tests covering MCP Protocol Runtime.
- MCP Protocol Runtime

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 16 |
| Active scenarios | 16 |
| Slow scenarios | 1 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>
