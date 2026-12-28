# Wave 4Q — CI Platform-Tools Fixes & Stage-2 Compiler Verification Evidence (2026-12-27)

- Host: `linux_x86_64`
- Branch: `work/fix-compiler-mcp-wave4q-20261227`
- Commit 1 (`source_sha`): `91a77386a5db309e112b3a1d3d71ba5a984333a5`
- Fresh Rust seed binary (`sha256`): `586f409f94ab6dc63875951e0f36a477ad76280581c541c0ddcce0bf13fab590`
- Admitted Stage-2 `rc.86` binary (`sha256`): `0314897dd5bc847f11696cc7af0ca54b3c6daad219ca74337dae3b35b9f06930`

## 1. Live CI Platform-Tools Blockers (Run 52102575367)

1. **`simple_mcp_server` (`src/app/mcp/main.spl`)**:
   - Disassembled CI artifact `platform-tools-darwin-arm64-s1` (`bin/simple_mcp_server`, `2577 KB`, Mach-O arm64, built by `rc.88` Rust seed LLVM `--profile=prod --release --strip`).
   - Root cause proven in `_app__mcp__main___mcp_read_message`: `const _MCP_MAX_CONTENT_LENGTH: i64 = FRAME_MAX_CONTENT_LENGTH` (a cross-module `const` alias) was constant-folded to `0` by LLVM release codegen (`100021a6c: cmp x0, #0x0; b.gt 0x100021ac0`), causing every non-empty header line (`Content-Length: 75`) to fail with `JSONL line exceeded 64 MiB limit`, and making `content_length <= 0 or content_length > 0` unconditionally true so LLVM DCE deleted `_mcp_read_chars` / `stdin_read_chars_text` from the binary.
   - Fix: changed `src/app/mcp/main.spl:557` to literal `const _MCP_MAX_CONTENT_LENGTH: i64 = 67108864` (matching `FRAME_MAX_CONTENT_LENGTH`).
   - Verified native build (`1 compiled, 447 cached, 0 failed`), `nm` confirms `app__io__minimal_runtime_ops__stdin_read_chars_text` present, and live `smoke_tool_on_host` initialize payload exits 0 with valid `Content-Length: 279\r\n\r\n{"jsonrpc":"2.0","id":1,"result":{"protocolVersion":"2025-06-18",...}}`.
   - Specs: `mcp_max_content_length_literal_spec.spl` (2/2 PASS), `mcp_write_message_wire_stdout_spec.spl` (2/2 PASS), `mcp_stdio_linear_framing_spec.spl` (6/6 PASS).
2. **`spm` (`src/app/pkg/storage.spl`)**:
   - Replaced `Result.map_err` on lines 42 & 45 with explicit `match` arms.
   - Native build: `381 compiled, 0 failed`, `spm --help` exit 0. Spec: `storage_roots_spec.spl` (5/5 PASS).
3. **`t32_cli` (`examples/10_tooling/trace32_tools/t32_cli/cli_shell.spl`)**:
   - Rewrote `shell_parse_int` to parse ASCII digits via `s.byte_at(i)` instead of optional `ch.to_int() - 48`.
   - Native build: `319 compiled, 0 failed`, `t32_cli --help` exit 0. Spec: `cli_shell_parse_int_spec.spl` (2/2 PASS).
4. **`simple_build_runner` (`src/compiler/30.types/type_infer/inference_expr.spl`)**:
   - Replaced `sides.0.ok()` / `sides.1.ok()` on lines 2143-2144 with explicit `match` arms so Stage-2 MIR lowering succeeds.
   - Spec: `plus_merge_option_operand_match_spec.spl` (1/1 PASS).

## 2. `stage2_compile_llvm_fails_with_empty_error_2026-12-23` (CLOSED — `fixed`)

Verified directly on admitted Stage-2 `rc.86` (`0314897dd5bc847f11696cc7af0ca54b3c6daad219ca74337dae3b35b9f06930`) under `MemoryMax=6G`:
- Reproducer: `SIMPLE_LIB=src <rc.86> compile test/fixtures/repro/vpclean_l3/stage2_struct_push.spl --format=native --backend=llvm -o struct_push` -> `COMPILE_RC=0`, `./struct_push` prints `a` (`RUN_RC=0`).
- Forced failure 1 (`--lto`): `LTO_RC=1`, prints `Error: compile --backend=llvm does not support --lto; use native-build --lto=thin, or remove the option`.
- Forced failure 2 (missing source): `MISSING_RC=1`, prints `Error: Source file not found: test/fixtures/repro/vpclean_l3/does_not_exist_wave4q.spl`.
- Specs on fresh seed (`586f409f...`):
  - `test/01_unit/app/compile/llvm_compile_in_process_spec.spl`: 10/10 PASS
  - `test/01_unit/compiler/driver/compile_delegation_guard_spec.spl`: 9/9 PASS

## 3. `public_summary_reparse_memory_unmeasured_stage2_2026-12-23` (CLOSED — `fixed`, `verification`)

All three open verification points completed on admitted Stage-2 `rc.86` (`0314897dd5bc847f11696cc7af0ca54b3c6daad219ca74337dae3b35b9f06930`):

1. **Stage-2 native Peak RSS measurement (`summary_rss_bench.spl` compiled via `rc.86 compile --format=native --backend=llvm`, timed with `/usr/bin/time -v`)**:

| Mode | Iterations | Parity | User time | Max RSS (KB) |
|---|---:|---|---:|---:|
| `skip` (no summary re-parse isolation) | 200 | PASS | 0.00 s | 2844 |
| `skip` (no summary re-parse isolation) | 1000 | PASS | 0.00 s | 5064 |
| `project` (`project_public_summary_v1`) | 200 | PASS | 0.02 s | 13344 |
| `project` (`project_public_summary_v1`) | 1000 | PASS | 0.09 s | 60496 |

- Baseline `skip` slope: `(5064 - 2844) / 800 = 2.78 KB/file`.
- `project` slope: `(60496 - 13344) / 800 = 58.94 KB/file`.
- Net summary re-parse isolation growth: **`56.17 KB/file`** (5.6x above the unmeasured 10 KB/file estimate, i.e., ~176 MB across 3134 files when executed outside a transient scope).
- **Cause**: `flat_pool_state_take()` calls `reset_all_pools()`, allocating ~66 fresh empty pool arrays plus a 536-byte `FlatPoolState` snapshot struct and lexer/parser/span/token buffers inside `parse_module_silent_checked`, none of which are freed when the caller is outside a transient scope.
- **Severity**: P3 (bounded linear growth, ~176 MB at 3134 files, well below the 6 GB budget and non-fatal).

2. **Native Stage-2 pool restoration parity**:
   `parity=PASS` after both 200 and 1000 native `project_public_summary_v1` calls (`named_type_find("RetainedFoo")`, `named_type_find("Type_0") == -1`, `named_type_names.len()`, `span_pool_start.len()`, and `named_type_current_module` all identically preserved).
3. **Disassembly inspection of `flat_pool_state_install` in `rc.86` `simple-runtime` (`0xa28ff0..0xa29a37`)**:
   - `llvm-objdump-23` confirmed all 67 fields of `FlatPoolState` (`0x218` bytes) are copied verbatim via `cmovneq offset(%r9), %reg; movq %reg, offset(%rax)` and restored into module globals via plain 64-bit word loads/stores (`movq offset(%r8), %reg; leaq <global>(%rip), %dst; movq %reg, (%dst)`).
   - Zero reads through any stored owner word, zero RC retain/release calls on any pool array; `rt_free` is invoked solely on the temporary 536-byte `FlatPoolState` struct copy.
4. **Unit specs on fresh seed (`586f409f...`)**:
   - `test/01_unit/compiler/cache/public_summary_validation_parse_isolation_spec.spl`: 2/2 PASS
   - `test/01_unit/compiler/frontend/summary_reparse_type_owner_spec.spl`: 2/2 PASS

## 4. Remaining Open Stage-2 Observations (Honest Non-Closure)

- **`stage2_run_large_program_segv_in_hir_2026-12-23` (remains `open`)**:
  `rc.86 run src/app/check/main.spl hi.spl` under `MemoryMax=6G` + `timeout 240s` lowered 208 of 452 modules at 3320536 KB peak RSS with 0 signals before timeout (`rc=124`). Original 2026-12-23 `12300caf` SIGSEGV root cause remains unconfirmed.
- **`stage2_run_unbound_rt_exit_and_thread_spawn_isolated_2026-12-23` (remains `open`)**:
  `rc.86 run rt_exit_probe.spl` completed with 0 unbound extern errors for `rt_exit`; seed specs `interpreter_program_args_and_exit_spec.spl` (10/10 PASS) and fail-closed `interpreter_run_abi_tcp_thread_spec.spl` (9/9 PASS) both pass. `rt_thread_spawn_isolated` remains blocked on `blk_c11_hir_interp_thread_isolation`.
