# MCP, LSP and DAP servers lose non-ASCII text from stdin

**Status:** repaired in this repository, open for the copies named below.
Found 2026-12-25 on the deployed Rust seed.

## Fault

The servers read stdin with one `stdin_read_char()` per byte and joined the
results. The seed's interpreter turns each byte into text by itself
(`interpreter_extern/io/input.rs`), so "ü" arrived as two replacement
characters. The JIT and native code return the raw byte, and the joined text was
right.

`main_wasi.spl` read the body with `rt_stdin_read_line`. A body has no line end,
so the reader took the start of the next message with it.

`host_io/stdio.spl` had the same reader. `mcp/nogc_async_mut/protocol.spl` and
`fileio_main.spl` also wrote Content-Length with `.len()`, behind a function named
`..._byte_len`.

## Repair

`src/lib/nogc_sync_mut/sffi/stdin_frame.spl` reads bytes with `rt_stdin_read_byte`,
which every lane has, and decodes the finished line or body. Its callers count
in bytes. No new seed is needed. `simple_lsp_mcp` uses the readers of the main MCP
server, which have a size limit.

Input that is not UTF-8 becomes one replacement character, so that the server
answers with a parse error instead of taking it for the end of the input. The
readers of the main MCP server still return "" for it.

`stdin_read_char` itself is unchanged: it returns one byte per call in every
lane, and callers that count its calls would read past the end of a message if
it returned whole characters.

## Evidence

`test/02_integration/app/server_stdin_utf8_spec.spl` sends "ü😀!" through a real pipe
to the readers of five servers, in the interpreter and the JIT. With the old
readers both cases fail: the interpreter gives replacement characters, and in
both the WASI reader takes the next line too. A native program with the
MCP SDK reader takes two such messages, a character and a line right as well. The
servers were not built natively or as WASM.

## Open

- `src/app/llm_caret/messaging/mcp/protocol.spl` and `adapter/agent/hook_command.spl`
  have the old reader. They are frozen here and belong to
  `ormastes/simple-caret-suite`.
- `examples/10_tooling/obsidian-search/src/mcp/server.spl` has the old reader too.
- `src/compiler/90.tools/fix/main.spl` reads its answers with `stdin_read_char`; it
  expects ASCII.

A body of 1 MB takes the interpreter as long as before (6.2 s, before 6.3 to
7.4 s) with less memory (162 MB, before 177 MB).
