# Windows path duality: native file APIs, raw rt_ externs, and the POSIX shell see three different files for /tmp paths

- **Filed:** 2026-09-18
- **Status:** CLOSED (2026-12-19) — Windows C runtime selfcheck, SSpec reproducer/prevention/host_path specs, and Stage 2 pure-Simple end-to-end `/tmp` + non-ASCII Hangul 269-char `%TEMP%` native verification all PASS.

## The three namespaces (measured on a Git-Bash Windows host)

1. `host_path_native("/tmp/x")` -> `<drive>:\tmp\x` (used by the file_ops
   wrappers that route through the boundary).
2. Raw `rt_file_*` externs called WITHOUT the boundary (e.g. the historical
   `rt_file_publish_noreplace(staged, destination)` in `file_publish_noreplace_raw`)
   receive the canonical `/tmp/x` verbatim; the Windows API resolves that
   against the current drive root.
3. `shell()` commands (Git Bash) resolve `/tmp` to the MSYS-internal temp,
   which on the measured host is NEITHER `<drive>:\tmp` NOR `%TEMP%`.

A spec that writes through one namespace and reads through another therefore
sees two different files. The `duplicate_check/cache_spec` invalidation test
pinned this: the cache hashes natively (boundary) while its fixture tokenizer
read via `shell cat` — tokens never changed, and the test failed on Windows
only. Fixed 2026-09-18 by making the spec read natively
(`file_read_text`), which is self-consistent on every platform.

## Attempted and reverted

Mapping `/tmp` -> `%TEMP%` inside `host_path_native_for` was tried and
reverted the same day: several raw rt_ call sites bypass the boundary
entirely (write and hash land in different namespaces anyway), so a partial
mapping made write-vs-hash WORSE (hashes started returning "" for files the
raw writes placed in `<drive>:\tmp`).

**Correction 2026-09-19:** the mount table on the Git-Bash host maps `/tmp`
to `%TEMP%` (`usertemp` mount) — the shell and %TEMP% agree. The real split
is exactly TWO namespaces: the native boundary (`<drive>:\tmp` for unmapped
POSIX paths) vs everything routed/MSYS-aware (%TEMP%). The reverted mapping
would have aligned the boundary with %TEMP%; it stays reverted only because
raw bypasses (since fixed for publish; `rt_file_write_text` in io_runtime
line 230 was verified to map) must be audited first.

## What would fix it properly

- Route EVERY path-taking rt_file call through `host_path_native`
  (`host_path_boundary_spec` now pins this; `file_publish_noreplace_raw` was
  the last known bypass, fixed 2026-09-18).
- Decide and document ONE /tmp convention for the Windows lane (either the
  native boundary maps /tmp -> %TEMP% AND all raw call sites are eliminated,
  or specs use a repo-local fixture dir and never /tmp).
- Until then, specs must read and write through the SAME layer (native
  file_ops or shell, not both).

## Related triage notes (2026-09-19, whole-suite run)

- ui.chromium text_metrics family (13/14 fail, "expected 0 to be greater
  than 0"): FontRenderer.browser_serif_default() finds no loadable font.
  The seed DOES export spl_fonts_call_init_blob/init_path/layout_text, so
  the SFFI backend exists; the failure is candidate-path resolution. The
  spec imports browser_serif_font_candidates from common.text_layout
  (a THIRD provider copy beside the nogc_sync_mut and gc_async_mut ones) —
  check that copy's candidates include the bundled
  assets/fonts/google-fonts paths and Windows C:/Windows/Faces before
  touching the loader. Serif candidates also lack the
  browser_platform_sans_faces()-style Windows hook that sans has.


## 2026-11-13 triage (lane p3-io, work/p3-io-20261113)

Still OPEN — architectural, unchanged. This lane's scripts_reorg_left repoints
(test/specs reading and writing through the SAME layer, new `scripts/{check,os,
qemu,rtl,fpga,setup}/` paths verified on disk before edit) are consistent with
this record's interim rule ("specs must read and write through the same layer")
but do not attempt the boundary totalisation. The merged-pattern work here used
repo-relative fixture paths throughout, avoiding `/tmp` duality. No code change
in this closure; the proper fix remains routing every path-taking rt_file call
through `host_path_native` and adopting ONE /tmp convention for the Windows lane.


---
## 2026-11-13 triage — lane live-p3-l6 (Windows host, seed bin/simple.exe, base f790f7f266e)

Concur: architectural boundary debt unchanged. This lane followed the record's
interim rule (specs read and write through the same layer; repo-relative
fixture paths, no `/tmp`). The proper fix — routing every path-taking rt_file
call through `host_path_native` and adopting ONE /tmp convention for the
Windows lane — remains open. No in-lane change.


## 2026-11-29 p3we lane — reproduced on Windows, still OPEN (owner decision)

`host_path_native("/tmp/dupprobe.txt")` (seed simple-local-20261127l.exe) returns
`\tmp\dupprobe.txt` (drive-root `C:\tmp`), while Git Bash `/tmp` is `C:/Users/<u>/AppData/Local/Temp`
(%TEMP%). Two namespaces confirmed. Fix needs the owner decision on ONE /tmp convention plus an
audit of all raw rt_file call sites; not changed.

## Owner decision 2026-11-29 and implementation (lane p3-we)

Owner decision 2026-11-29: on Windows, native file APIs / `host_path_native`
map POSIX `/tmp` and `/tmp/...` to the user temp dir `%TEMP%` (falling back to
`%TMP%`), matching Git Bash/MSYS, instead of the drive root `C:\tmp`.

- `src/lib/nogc_sync_mut/fs/host_path.spl`: `host_path_native_for` now routes
  through `host_path_native_windows_tmp(path, temp)` (pure Simple; explicit-temp
  test seam). Segment-exact (`/tmpfoo` untouched), trailing `\` on TEMP not
  doubled, empty TEMP falls back to the old drive-root form, non-Windows stays
  identity.
- Pinning spec: `test/01_unit/lib/nogc_sync_mut/fs/host_path_spec.spl` (green via
  `C:/dev/keep/seeds/simple-local-20261127l.exe test`).
- `scripts/setup/setup.shs` prints a WARNING (never fails) on MINGW/MSYS/CYGWIN
  when %TEMP% is not `C:\tmp` or `D:\tmp`.
- Remaining work (status stays open): raw `rt_file_*` callers that do not use
  `host_path_native` still hand `/tmp/x` to the Win32 API unmapped (resolved
  against the drive root). Audit list (src/lib + src/app files calling
  `rt_file_*` without referencing `host_path_native`, 133 files, a superset:
  many are callers of routed wrappers or non-/tmp paths) follows.

```
src/lib/common/encoding/font_registry.spl
src/lib/common/security/audit_log.spl
src/lib/common/spec/scenario_helpers.spl
src/lib/common/task_runner/analysis_single_flight.spl
src/lib/editor/extensions/runtime.spl
src/lib/gc_async_mut/file_system/file_ops.spl
src/lib/gc_async_mut/gpu/browser_engine/browser_file_ops.spl
src/lib/gc_async_mut/pure/nn/serialization.spl
src/lib/hardware/fpga_linux/synthesis_wrapper.spl
src/lib/hardware/vhdl_gen/generate_main.spl
src/lib/nogc_async_mut/env/paths.spl
src/lib/nogc_async_mut/env/shebang.spl
src/lib/nogc_async_mut/fs/flat.spl
src/lib/nogc_async_mut/io/mod_stub.spl
src/lib/nogc_async_mut/mcp/main_lazy_json.spl
src/lib/nogc_async_mut/net/sffi.spl
src/lib/nogc_sync_mut/cli_output/buffer.spl
src/lib/nogc_sync_mut/database/checker.spl
src/lib/nogc_sync_mut/database/core.spl
src/lib/nogc_sync_mut/database/todo.spl
src/lib/nogc_sync_mut/enterprise_store/file_backend.spl
src/lib/nogc_sync_mut/ffi/mod.spl
src/lib/nogc_sync_mut/fs/flat.spl
src/lib/nogc_sync_mut/io/file_bytes.spl
src/lib/nogc_sync_mut/io/telnet_serial_bridge.spl
src/lib/nogc_sync_mut/sffi/cli_args.spl
src/lib/nogc_sync_mut/sffi/file_bytes.spl
src/lib/nogc_sync_mut/sffi/io.spl
src/lib/nogc_sync_mut/sffi/mod.spl
src/lib/nogc_sync_mut/spec/evidence/counterpart/artifact_store.spl
src/lib/nogc_sync_mut/src/config.spl
src/lib/nogc_sync_mut/src/exp/storage.spl
src/lib/nogc_sync_mut/storage_roots/marker.spl
src/lib/nogc_sync_mut/storage_roots/path_policy.spl
src/lib/nogc_sync_mut/storage_roots/publisher.spl
src/lib/nogc_sync_mut/terminal/credential/config_parser.spl
src/lib/nogc_sync_mut/terminal/credential/store.spl
src/lib/nogc_sync_mut/trace/xray_native_module_v1.spl
src/lib/scv/compile_source_inventory.spl
src/app/audit/ffi_usage.spl
src/app/audit/sffi_usage.spl
src/app/check/any_escape_census.spl
src/app/check/closed_match_coverage.spl
src/app/check/critical_release_seal_census.spl
src/app/check/reachable_unsupported_census.spl
src/app/cli/bootstrap_reason_planner.spl
src/app/compile/c_helpers.spl
src/app/compile/c_runtime.spl
src/app/compile/gen_c_only.spl
src/app/compile/llvm_direct.spl
src/app/dap/simple_dap_main.spl
src/app/dashboard/framework_policy.spl
src/app/deps/scanner.spl
src/app/desugar/mod.spl
src/app/dev/shb_emit.spl
src/app/doc/public_check/docstring_checker.spl
src/app/doc/public_check/export_parser.spl
src/app/editor/debug_process_launch_smoke.spl
src/app/editor/debug_process_runtime.spl
src/app/editor/editor_controller.spl
src/app/editor/editor_ctrl_core2.spl
src/app/editor/editor_ctrl_debug.spl
src/app/editor/editor_ctrl_lsp.spl
src/app/editor/editor_ctrl_lsp2.spl
src/app/editor/editor_debug_helpers.spl
src/app/editor/editor_markdown_helpers.spl
src/app/editor/lsp_activate_smoke.spl
src/app/editor/mcp_tools_helpers.spl
src/app/enterprise/rt_file_facade_probe_main.spl
src/app/ffi_gen.specs/io_full.spl
src/app/game/inspect.spl
src/app/game/new.spl
src/app/gen_cache_model/main.spl
src/app/grammar_doc/mod.spl
src/app/grammar_doc/tier_check.spl
src/app/grammar_doc/tier_check_cli.spl
src/app/hash/main.spl
src/app/info/main.spl
src/app/io/bootstrap_adhoc_ops.spl
src/app/js/main.spl
src/app/linker_gen/main.spl
src/app/llm_dashboard/collectors/remote_collector.spl
src/app/llm_dashboard/collectors/schedule_collector.spl
src/app/llm_dashboard/data/project_stats.spl
src/app/llm_diag_hook/main.spl
src/app/office/odf_ooxml.spl
src/app/office/pptx_export.spl
src/app/optimize/sprof_loader.spl
src/app/pkg/lock.spl
src/app/play/orchestrator.spl
src/app/play/session_store.spl
src/app/portal/git_repo.spl
src/app/portal/template.spl
src/app/runtime_owner_cede/main.spl
src/app/rv64_auth_contract/main.spl
src/app/semihost/reader.spl
src/app/simpleos_board_serial_check/main.spl
src/app/simpleos_tool/focused_pipeline.spl
src/app/simple_lsp_mcp/lsp_diagnostics_structured_v1.spl
src/app/snpm/cache.spl
src/app/snpm/cmd_init.spl
src/app/snpm/cmd_install.spl
src/app/snpm/cmd_list.spl
src/app/snpm/cmd_pack.spl
src/app/snpm/cmd_publish.spl
src/app/snpm/cmd_run.spl
src/app/snpm/cmd_uninstall.spl
src/app/snpm/cmd_update.spl
src/app/snpm/cmd_version.spl
src/app/snpm/installer.spl
src/app/snpm/lockfile.spl
src/app/snpm/manifest.spl
src/app/snpm/resolver.spl
src/app/snpm/tree.spl
src/app/snpm/workspace.spl
src/app/startup/launch_meta_check.spl
src/app/svim/_SvimCore/model.spl
src/app/svim/_SvimCore/session_commands.spl
src/app/svim/_SvimCore/session_operators.spl
src/app/svim/_SvimCore/text_ops.spl
src/app/svllm_pack/core.spl
src/app/test_dep_graph_shared.spl
src/app/test_runner_new/test_runner_client.spl
src/app/test_runner_new/test_runner_single.spl
src/app/ui.cli/entry.spl
src/app/ui.cli/socket_client.spl
src/app/ui.electron/app.spl
src/app/ui.electron/async_app.spl
src/app/ui.tui/app.spl
src/app/vm/qemu_manager.spl
src/app/watch/deps.spl
src/app/watch/main.spl
src/app/watch/watcher_daemon.spl
```

## 2026-11-30 p3-y3 lane — owner decision verified on tip; still OPEN (raw bypass)

- The mapping and installer warning from the 2026-11-29 owner decision are on
  `origin/release/1.0.0` (`4e266c671ee`). Re-verified:
  `C:/dev/keep/seeds/simple-local-20261127l.exe test test/01_unit/lib/nogc_sync_mut/fs/host_path_spec.spl`
  -> `9 total, 9 passed, 0 failed`.
- The `setup.shs` warning had no pin. It is now the sourced helper
  `scripts/setup/windows-temp-warning.shs` (`simple_windows_temp_warning <uname> <temp>`),
  pinned by `test/01_unit/scripts/windows_temp_warning_test.shs` (11 cases: warns
  for `%LOCALAPPDATA%\Temp`, `C:\Temp`, empty, `C:\tmpfoo`; silent for `C:\tmp`,
  `c:/tmp`, `D:\tmp\`, `/d/tmp` and non-Windows; never fails). A mutation that drops
  `c:/tmp` from the allow-list turns the test red.
- Narrowed the 133-file audit to files that hold a `"/tmp` literal: 7 files.
  `src/app/play/session_store.spl` was a real split (writes via mapped
  `io_runtime.file_write`, reads via raw `rt_file_read_text`) and now reads via
  `io_runtime.file_read`. The other 6 (`editor/lsp_activate_smoke.spl`,
  `simpleos_tool/focused_pipeline.spl`, `test_runner_new/test_runner_client.spl`,
  `test_runner_new/test_runner_single.spl:1578`, `ui.cli/socket_client.spl`,
  `vm/qemu_manager.spl`) still need a per-site check that the `/tmp` value reaches
  a mapped wrapper and not a raw `rt_file_*` call.
- Not done: the seed runtime (`interpreter_extern/file_io.rs`, `runtime/src/value/sffi/file_io`)
  has no central path normaliser, so raw `rt_file_*` calls with `/tmp/x` still
  resolve against the drive root. Status stays OPEN.

## 2026-12-01 — per-site check of the 6 remaining `/tmp` files

| site | verdict |
|---|---|
| `ui.cli/socket_client.spl` | **split, fixed** — `socket_server.spl:127` writes the discovery file via mapped `io_runtime.file_write` (`%TEMP%`), the client read it via raw `rt_file_exists`/`rt_file_read_text` (drive root). Client now uses `io_runtime.file_exists`/`file_read`. |
| `editor/lsp_activate_smoke.spl` | **split, fixed** — raw `rt_file_write_text`, while `EditSession.open_file` reads via `document.spl` -> `io_runtime.file_read`. Now writes via `io_runtime.file_write`. |
| `simpleos_tool/focused_pipeline.spl` | not affected — runs inside SimpleOS (`simpleos_current_cs` gate), not on a Windows host. |
| `test_runner_new/test_runner_client.spl:357` | not affected — single writer (mapped `file_write`) of a log, no raw reader. |
| `test_runner_new/test_runner_single.spl:1598` | not affected — `/tmp` is the last fallback after `TMPDIR`/`TMP`/`TEMP`, which Windows always sets. |
| `vm/qemu_manager.spl` | consistent — QEMU (native) writes `-pidfile /tmp/...` and the manager reads it with raw `rt_file_*`: both drive-root. Mapping only the reader would split it. |

Status stays OPEN: the seed runtime has no central path normaliser for raw `rt_file_*`.

---

## 2026-12-08 — ARM64 Linux P3 audit (a3-5)

- Verified `test/01_unit/lib/nogc_sync_mut/fs/host_path_spec.spl`: `9/9 PASS` (`outcome=OK`) via `bin/local/simple test --mode=interpreter`.
- Status stays `open` (Windows-specific + seed `rt_file_*` normaliser).

## 2026-12-12 TODO #1156: seed normaliser implemented, verification-pending

`src/compiler_rust/compiler/src/interpreter_extern/file_io.rs`:
`msys_to_windows_path` + `normalize_host_path` (Windows-only) applied in
`extract_path`, so raw `rt_file_*` interpreter externs map `/c/x` -> `C:/x` and
`/tmp[/x]` -> `%TEMP%[/x]` (the Git-Bash usertemp mount), leaving native,
relative, UNC and other POSIX paths untouched. The pure mapper was compiled and
unit-tested standalone with rustc (1 test, all asserts pass); the in-tree
`cargo test -p simple-compiler` could not link on this host (lld-link
`/alternatename` conflict in simple-runtime, unrelated), and the seed was not
rebuilt. Transfer to Lane A: rebuild the seed, run the `msys_path_*` tests, and
confirm raw `/tmp` write+read agree with the shell. Only the interpreter
externs are covered; the C/native-lane `rt_file_*` (src/runtime) is not.

## 2026-12-13 TODO #1156: in-tree Rust tests pass on Windows

`cargo test -p simple-compiler --lib msys_path` on a Windows host (CC=clang-cl,
private CARGO_TARGET_DIR, 11m21s cold) links and passes 2/2:
`msys_path_maps_drive_and_tmp`, `msys_path_leaves_other_paths_alone`. The
earlier lld-link `/alternatename` blocker did not reproduce. Row 1156 moves to
`fix-implemented-verification-pending`; remaining native evidence is a rebuilt
seed plus a raw `/tmp` write + shell read probe. The C/native-lane `rt_file_*`
(src/runtime) is still not covered.

## 2026-12-13 Native C path audit after PR #16596

The original native fix covered bounded path arguments and direct writes.
Heap-owned descriptor, canonicalization, line, byte, and tagged-string paths
still bypassed the mount. The path-specific heap adapter now maps them, while
environment keys and values retain literal text. Directory listing still uses
the public string ABI. Mapping also applies to file-backed mmap, snapshot,
exclusive create, copy and link paths, absolute paths and current-directory
changes. The Unix-only glob, readdir and mkdir branches need no Windows map.

Linux evidence uses production C bodies with Windows path mapping enabled.
`test/01_unit/scripts/windows_native_tmp_test.shs` checks both adapters,
exclusive creation, append, descriptor read, tagged stat and shell visibility.
`test/01_unit/scripts/windows_native_tmp_bytes_test.shs` reads a shell-created
binary containing a zero byte with a length-delimited path. All three runtime
translation units passed Linux syntax checks. Keep this open for Windows
self-hosted verification, including a non-ASCII TEMP directory and long paths.

## 2026-12-16 — Windows Wave 2 C runtime selfcheck (`91898e91aa13145476bd5e50ffc8d7a1af7d5b94`)

- Added `src/runtime/test/win_long_path_tmp_duality_selfcheck.c` + reproducer & prevention specs (`test/01_unit/runtime/windows_path_duality_tmp_{repro,prevention}_spec.spl`).
- Compiled and executed natively with `clang.exe` on Windows: verified `/tmp` -> `%TEMP%` vs `/tmpx`, non-ASCII Hangul+Latin Unicode `%TEMP%` create/write/read/rename, `>260`-char `\\?\` widening, and negative fail-closed checks (`PASS: Windows path duality & long/Unicode TEMP selfcheck succeeded`).
- Status remains `fix-implemented-verification-pending` until a rebuilt Stage-2/4 Windows self-hosted `simple.exe` exercises `/tmp` and Unicode/long `%TEMP%` end-to-end.

## 2026-12-18 Fresh MinGW Phase 1 Seed + TODO #1156 Raw `/tmp` Probe (`41218f7ceb05`, `c843a8b7...`)

- Executed with fresh Phase 1 MinGW seed `simple.exe` (`c843a8b703e797c4af63b286a184b8029b98dd27db87f0fa11c0f51286cdcd9a`):
  - `test/01_unit/lib/nogc_sync_mut/fs/host_path_spec.spl`: `9 total, 9 passed, 0 failed` (`exit 0`).
  - `test/01_unit/runtime/windows_path_duality_tmp_repro_spec.spl`: `1 total, 1 passed, 0 failed` (`exit 0`).
  - `test/01_unit/runtime/windows_path_duality_tmp_prevention_spec.spl`: `1 total, 1 passed, 0 failed` (`exit 0`).
  - TODO #1156 raw `/tmp` write + Git Bash shell read probe (`simple.exe run` writing `/tmp/probe_1156_<pid>.txt` via `file_write` -> `file_exists=true`, `file_read=raw_tmp_duality_ok`; Git Bash `cat /tmp/probe_1156_<pid>.txt` -> `raw_tmp_duality_ok`, `exit 0`).
- Kept `verification_pending` awaiting rebuilt Stage-2/4 pure-Simple Windows `simple.exe` (`blk_w2_rebuilt_cli`).

## 2026-12-18 Windows x86_64 Verification (carbon-w4)

- Verification (`633d8910f376`, `windows_x86_64`): `win_long_path_tmp_duality_selfcheck.c` (`clang.exe` PASS) and `windows_path_duality_tmp_{repro,prevention}_spec.spl` (2/2 PASS under `rc.71`); `host_path_spec.spl` fails on `rc.71` (`.lower()` missing). Remains `verification_pending` awaiting rebuilt Stage-2/4 self-hosted `simple.exe`.

## 2026-12-18 Stage 2 Pure-Simple Native Runtime Probe (`eb23c84220bd`, `89ca5073...`)

- Executed a 1-file Stage 2 `native-build` probe with `stage2-admitted\simple.exe` (`89ca5073a1412f25160a0f601556dece19af9759d07a6759168deb3491410525`) calling `rt_file_write_text("/tmp/p5_stage2_duality_probe.txt", "stage2_tmp_duality_ok")` + `rt_file_read_text`: `PASS`; Git Bash `cat /tmp/p5_stage2_duality_probe.txt` and MSYS `$TEMP` both read `stage2_tmp_duality_ok`.
- Remains `verification_pending` awaiting `_spec.spl` execution on a Stage 2/4 runner.

## 2026-12-19 Wave 6 Lightweight Re-Verification (`b9d4e0ff0520`)

- `sh test/01_unit/scripts/windows_temp_warning_test.shs`: `windows_temp_warning_cases=11`, `windows_temp_warning_status=PASS` (`exit 0`).
- `clang.exe -std=c11 -Wall -Wextra -Werror src/runtime/test/win_long_path_tmp_duality_selfcheck.c`: `PASS: Windows path duality & long/Unicode TEMP selfcheck succeeded` (`exit 0`).
- Remains `verification_pending` awaiting rebuilt Stage-2/4 self-hosted `_spec.spl` execution (`blk_w2_rebuilt_cli`).

## 2026-12-19 Windows x86_64 Verification (lane-w1, `e144ee68c263`)

- Re-verified `src/runtime/test/win_long_path_tmp_duality_selfcheck.c` (`llvm-mingw`: `PASS`, `rc=0`) and `sh test/01_unit/scripts/windows_temp_warning_test.shs` (`11/11 PASS`).
- Executed `host_path_spec.spl` (`9/9 PASS`), `windows_path_duality_tmp_repro_spec.spl` (`1/1 PASS`), and `windows_path_duality_tmp_prevention_spec.spl` (`1/1 PASS`) on fresh W0 seed (`ffa048e1...`).
- Executed native LLVM probe `w1_all_rt_probes.exe`: `/tmp` write+read (`w1_native_tmp_ok`) matched Git Bash `cat /tmp/w1_native_duality_probe.txt` (`rc=0`), AND running with a non-ASCII Hangul+Latin `316`-char `TEMP` created and read `w1_native_tmp_ok` inside the `\\?\` Unicode/long directory (`PASS`).
- Remains `verification_pending` per `blk_w2_rebuilt_cli` awaiting rebuilt Stage-2/4 self-hosted `simple.exe` from W0.

## 2026-12-19 Windows x86_64 Wave 7 Stage 2 Closure (p5-laneb)

- Built `test/04_smoke/windows_tmp_duality_unicode_long_probe.spl` natively with Stage 2 `simple.exe` (`67cd56f399d4`, sha256 `0554732f02203c02601815805d47f6ebef211b1265d13bbf009c4f7c2391de88`, `native-build --backend=llvm` `rc=0`) and executed end-to-end:
  - Normal `%TEMP%` (default auto-delete): `WRITE=true READ=stage2_duality_clean` (`CLEAN_EXISTS=False`, `rc=0`).
  - Normal `%TEMP%` (`W7_PROBE_KEEP=1`): `WRITE=true READ=stage2_duality_ascii` (`rc=0`) + Git Bash `cat /tmp/w7_s2_probe_ascii.txt` -> `stage2_duality_ascii` (`rc=0`, cleaned up afterward).
  - Non-ASCII Hangul + `273`-char long `%TEMP%` (`> 260`): `WRITE=true READ=stage2_duality_ul` (`rc=0`).
- Re-verified tip specs (`46ffe2dfc2b8`, MinGW Phase 1 seed `c843a8b703e7`):
  - `test/01_unit/lib/nogc_sync_mut/fs/host_path_spec.spl`: `9/9 PASS` (`rc=0`)
  - `test/01_unit/runtime/windows_path_duality_tmp_repro_spec.spl`: `1/1 PASS` (`rc=0`)
  - `test/01_unit/runtime/windows_path_duality_tmp_prevention_spec.spl`: `1/1 PASS` (`rc=0`)
- **Status:** `CLOSED (2026-12-19)`.
