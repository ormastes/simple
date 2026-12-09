# Piped-process gaps blocking the stdin-held test-oracle ports (2026-11-27)

Status: open. Source: `python_phase_census_2026-11-27.md` rows classed BLOCKED.

The earlier "process_run cannot hold stdin open" note is stale. `std.nogc_sync_mut.io.process_ops`
already provides a long-lived piped child (`process_spawn_piped_result`,
`process_write_stdin_result`, `process_read_stdout_result`, `process_is_piped_alive_result`,
`process_piped_exit_status_v1`, `process_close_piped_result`), consumed by
`src/lib/editor/services/debug_session_dap.spl`. The remaining gaps for the blocked rows:

1. **Piped stderr read.** No `process_read_stderr*` on the piped path (stderr capture exists only on
   the owned-process v3 lease, which takes its input up front and cannot be written to later). The
   LSP/MCP gate requires `stderr == ""` and the term-byte `held` case asserts empty stderr.
2. **Byte-safe piped I/O.** Piped read/write take and return `text`; the term-byte fixtures use
   `00 c3 a9 0a 0d 0a ff`-class octets and the Content-Length framing needs exact byte counts. Needs
   `[u8]` variants.
3. **Environment on the piped path.** `process_spawn_environment_overlay_native_v1` is Windows-native
   only and returns -95 under the interpreter/JIT; `process_spawn_piped_result` takes no environment.
   The MCP wrapper sets `SIMPLE_MCP_TOOL_SET=all`.
4. **Bounded read with timeout** on the piped path (the Python gates wait `select`-style up to 5 s
   for a response while stdin stays open).

Blocked rows: `test/02_integration/app/{lsp,mcp}_native_stdio_protocol_test.py`,
`test/02_integration/app/fixtures/lsp_stdio_live_protocol_linux_evidence.py`,
`test/01_unit/runtime/windows_terminal_raw_bytes/{run-term-byte-fixtures,project-controlled-provider}.py`.

Not blocked by this, only by having a runnable binary: porting needs a built pure-Simple full CLI or
the target server binary on the host to prove parity; the seed cannot run them.

## Follow-ups from gaps 1+2 (PR #12272, 2026-11-28)

- [ ] **Windows `wait_readable` stderr on split children.** `simple_piped_owner_wait_readable_v1` (runtime_process.c, Windows) still returns `PIPED_WAIT_NOT_PIPED_V1` (-3) for stream 2 even when the child was spawned by `rt_process_spawn_piped_split_v1` and has `stderr_read`. Callers must not trust -3 there until it waits on `stderr_read`.
- [ ] **No stdin close.** There is no `rt_process_close_stdin_v1`, so `process_piped_exchange_bytes_v1` only suits children that know their input length (`head -c N`) or read none. Add the extern in all three lanes (C, Rust observer, interpreter).
- [ ] **POSIX C lane never executed.** The POSIX owner hooks and split spawn (incl. Apple `posix_spawn` stderr wiring) were `clang -fsyntax-only` checked against x86_64-linux-musl only. Run `process_piped_stderr_bytes_spec.spl` on Linux and macOS natively.


## Apple M4 Darwin POSIX Verification & Fix (2026-12-09, Wave 4)

- **Host:** Apple M4 (`aarch64-apple-darwin`, macOS 26.5 `BuildVersion 25F71`, 24 GiB RAM)
- **Implemented `rt_process_close_stdin_v1` / `simple_piped_owner_close_stdin_v1` across:**
  - `src/runtime/runtime.h`, `src/runtime/runtime_process_observer_private.h`, `src/runtime/runtime_process.c` (POSIX `s_proc_lock` + Windows `SRWLOCK` paths)
  - `src/compiler_rust/runtime/src/piped_process_observer.rs`, `src/compiler_rust/compiler/src/pipeline/native_project/piped_observer.rs`, `src/compiler_rust/compiler/src/interpreter_extern/system.rs` & `mod.rs`, `src/compiler_rust/compiler/src/codegen/{jit_sffi_bridges.rs,jit.rs,runtime_sffi.rs}`
  - `src/compiler/70.backend/backend/stage4_symbol_closure.spl`
  - `src/lib/nogc_sync_mut/io/process_ops.spl` (`process_close_stdin_result` and stdin EOF close in `process_piped_exchange_bytes_v1`)
  - Added `cat` EOF test case in `test/01_unit/lib/nogc_sync_mut/io/process_piped_stderr_bytes_spec.spl` and native C selfcheck `src/runtime/test/process_piped_split_stdin_close_selfcheck.c`.
- **Checks:**
  - `src/runtime/test/process_piped_split_stdin_close_selfcheck.c` (spawns `cat; printf err-after-eof >&2`, writes 7 bytes with NUL/UTF-8/CRLF, calls `rt_process_close_stdin_v1`, reads stdout/stderr bytes & exit status): **PASS** (`-std=gnu11 -O2 -Wall -Wextra -Werror`).
  - `sh scripts/check/check-c-runtime-compiles-push.shs`: 450 files compiled cleanly (only pre-existing Linux/x86 failures).
  - `cargo check -p simple-compiler`: exit 0.
  - Note: prebuilt `simple` interpreter lacks `rt_process_spawn_piped_split_v1` (`process_piped_stderr_bytes_spec.spl` is native-only and needs Wave 5 Stage3 rebuild to bind the new C runtime symbol in `simple_runtime`).
