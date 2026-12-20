# `run src/app/mcp/main.spl` triggers a 915-file SCV source_closure build at startup (P2 perf)

**Status:** CLOSED (P2)

## 2026-12-16 Closeout (`rel100-closeout4-w3`, `440f06928e84`)

- Hardened `bin/simple_mcp_server.cmd` to probe multi-arch release directories, `build/bootstrap/mcp-package`, `SIMPLE_MCP_TOOLS_DIR`, and `%LOCALAPPDATA%\simple\bin` before source fallback; verify `.sha256` sidecars (`rc=2` on missing sidecar); fail closed (`rc=127`) when `SIMPLE_MCP_ALLOW_SOURCE_FALLBACK=0`; and isolate `SIMPLE_SCV_SNAPSHOT_ROOT` on any fallback launch.
- Verified `tools-76.1` `simple_mcp_server.exe` (`sha256: 61726095ce75cfd40b2039d95b8c397a818507f105d51ba1678cd89d54dff10f`) `--probe` (`rc=0`, `tools=189`) and stdio JSON-RPC `initialize` / `tools/list` (`78691` bytes) / `shutdown` (`rc=0`).
- Verified `test/01_unit/app/mcp/mcp_win32_wrapper_reproducer_spec.spl` (2/2 PASS) and `test/01_unit/app/mcp/mcp_win32_wrapper_prevention_spec.spl` (2/2 PASS) on `rc-1.0.0-rc.71`.

Measured 2026-12-16 (Windows, bin/release/x86_64-pc-windows-msvc/simple.exe, SIMPLE_EXECUTION_MODE=interpreter):
`simple.exe run src/app/mcp/main.spl < /dev/null` prints `[build] phase=source_closure ...` and compiles the compiler
and stdlib closure (done=915/915 after ~28.5 s, task_done 1 of 6 at that point). It was still working when a 90 s
timeout killed it. Live MCP server processes on the same host showed 3.7-8 GB working sets.

This is the likely source of the multi-GB RSS of the production simple-mcp servers (see
2026-12-16_orphaned_simple_mcp_servers_survive_dead_parent_windows), not idle caching. Not confirmed per phase.

Fix direction: the production wrapper (bin/simple_mcp_server.cmd source branch) should exec a cached compiled
artifact (code-style rule: production wrappers execute cached compiled artifacts, not raw source), then verify warm
startup, request latency and max RSS.

Side effect of the measurement: the run wrote snapshots under C:/dev/simple/build/scv/ in the shared checkout.
