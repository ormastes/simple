# Windows T32 LSP MCP direct fallback uses POSIX-only owners

Bug ID: `t32_lsp_mcp_windows_portable_fallback_2026_11_30`.
Status: FIXED 2026-12-12. Fix 0652de7437c; both SSpecs re-run on windows-x86_64 (t32_json_string_fields_spec 7/7, t32_portable_tool_fallback_spec 6/6). Native end-to-end T32 acceptance remains separate.
Exclusive canonical claim: `root-coff-writer/t32-portable-20261130`.

The published `d8ae478e40288dcb92442c7f6646fa92d7dd8535` source first sends
unknown tools to a daemon using `/bin/sh` and `/tmp`, then constructs a shared
`/tmp/t32_lsp_mcp_args_<request-id>.json` file and executes `/usr/bin/timeout`.
Neither the executable nor that shared location is a native Windows contract.
A quoted or path-hostile JSON-RPC string ID is also unsuitable as a filename.
This is a source-backed diagnosis; no historical native reproduction is claimed.

The repair skips only the unsupported daemon on Windows and preserves Unix
daemon behavior. Direct execution uses `app.io.process_ops.process_run_timeout`
with the existing 8000 ms deadline. An explicitly configured native runner stays
selected even when absent; otherwise the source runtime still receives its
entrypoint before the original ID, tool name and argument-file path.
The canonical Windows facade owns its existing 64 MiB output-capture bound;
this repair does not raise a native memory gate.

The existing platform temporary-directory owner and `secure_temp_dir` create a
fresh private directory. Its fixed `arguments.json` leaf is written exclusively
as UTF-8. The ID remains argv/protocol data. Cleanup removes that known file and
attempts only nonrecursive directory removal before any backend response is
accepted. Failure remains a coherent JSON-RPC error; extra backend entries are
not recursively erased. Timeout classification follows the provider markers,
including the canonical Unix facade's exact seconds marker; ordinary exit 124
does not become timeout evidence.

Six meaningful SSpecs use the real private-file owners, distinct allocation,
UTF-8 extent/readback, failure-preserving nonrecursive cleanup, actual command
construction and timeout classification. They contain no modeled process/runtime.
They remain UNRUN until qualified execution is available.

Current-build T32 acceptance adds a controlled negative using a deliberately
absent native backend and forbidden source runtime under owned evidence paths.
The same session sends a path-hostile string request ID, requires the selected
native program's coherent backend error, checks private staging cleanup and
performs a subsequent ping. This proves a missing-executable error path, not
successful support for an unknown tool or a configured runner. Historical mode
keeps its environment and operation set. No seed or ambient runtime may execute.

Claim-protocol evidence is outside the sparse worktree at
`C:/dev/phase4-checker-evidence/t32-fallback-claim`. The original full-registry
reap was gracefully aborted with exit 130; intermediate REAPED lines described
private work-copy changes and are not successful publication evidence. The
reviewed external wrapper held the exact canonical global lease while invoking
the supported one-shard registration and exclusive-claim commands. This records
a registry performance block without changing its product helper or policy.

An additional source gap was found during owner selection: the legacy
`app.io.dir_ops.dir_remove(path, false)` unconditionally returns false and its
`is_dir` uses a POSIX shell. This repair therefore imports the existing native
`std.nogc_sync_mut.io.dir_ops` owner directly. The legacy app facade divergence
is recorded here for separate repair; it is not changed or claimed fixed.

## Escaped string IDs and source fields in the same fallback path

Review found that the existing raw JSON string extractor replaced every quote
and split at the first quoted segment. An escaped quote in the new hostile ID
therefore could not round-trip before backend matching. It also re-quoted the
still-escaped payload, requiring a fragile double-unescape workaround.

The same exclusively claimed end-to-end fallback repair now uses the existing
escape-aware `lsp_read_string_end` and returns the exact quoted substring.
`lsp_extract_id` echoes that lexical value unchanged; value-field extraction
decodes its payload once. The hostile escaped-quote challenge is unchanged.
Seven additional real SSpecs cover escaped quote/backslash IDs, verbatim Unicode
and control escapes in IDs, scalar/null distinctions, unterminated strings,
quoted multiline CMM source, literal Unicode, literal backslash-n and actual
newline/CR/tab. All seven remain UNRUN, as do the six fallback SSpecs and native
operations. Existing real multiline CMM operations remain required.

This is not a complete JSON parser. Existing decoded-value limitations for
`\uXXXX`, `\b` and `\f` remain; preserving such escapes in an echoed raw ID does
not claim that value decoding supports them. Existing key/depth selection is
also unchanged and remains a separate limitation.
