# MCPGDB non-functional requirements

These are required contracts and qualification targets, not measured results.
The canonical application entry is `src/app/mcpgdb/main.spl`; example wrappers
do not establish native startup or bundle acceptance.

- Startup must not eagerly launch GDB/clangd before the relevant explicit tool
  call. Record cold startup, warm request latency, process-tree RSS and cleanup
  with the exact native binary/provider/runtime identities; polling limits and
  Python checker durations are not performance measurements.
- Workspace and debugger state must remain distinct and private. Windows uses
  its resident owner. The known POSIX private-state writer/loader path mismatch
  remains an open limitation; a fresh empty workspace is not a state-roundtrip
  proof.
- Session teardown must observe actual process termination/EOF and release
  owned resources or report cleanup debt. A timeout or an unknown exit status
  cannot become successful cleanup.
- Dangerous debugger commands stay blocked unless the existing explicit
  authorization contract permits them. Native offline MI version/configuration
  probes do not qualify persistent debugging or target-control behavior.
- A native bundle must bind the six actual server/runner executables, original
  runner entries, producer and dependency records to one target/ABI/private root.
  GDB acquisition binds its immutable run/artifact/source/manifest/full-prefix
  pins. Missing or changed bytes must fail before protocol use; no ambient GDB,
  Rust seed or raw-source runner may replace them.
- Retain bounded input/output/status evidence for the tested scope. The current
  builder's runtime-input record describes its consumed source/runtime pool,
  target compiler and observed cache files; it does not admit a final selected
  runtime archive or arbitrary dynamic dependencies.

The current offline acceptance scope is catalogue, fresh workspace/session,
real GDB MI version/configuration and EOF cleanup. Windows resident clangd and
full persistent debugger/state behavior need separate real fixtures. See the
[detail design](../../05_design/app/mcp/mcpgdb.md).
