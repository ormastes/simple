# Full-CLI qualification blocker: `rt_cli_*` and hosted runtime symbols have no core-C definition

- **Date:** 2026-11-30
- **Status:** OPEN (24 December 2026: 34 of the 36 `rt_` functions of `sffi/cli.spl` have no C definition). Before that: hosted core-C symbols (`rt_write_u32s_strided_to_raw`, `rt_cpu_arch_name`, `rt_font_load_array`, `rt_term_poll`, `rt_term_read_timeout`, plus `87edcfa20f3` mmap/`rt_cli_run_tests`) and narrow `cli_args` tool/parser migrations landed; P4 `--library-units-dynlib` hand-link & seed-only `sffi/cli.spl` (`32` `rt_cli_*`/`rt_compile_to_native*`) + `src/os` baremetal symbol triage pending.
- **Area:** full CLI (`src/app/cli/main.spl`) against the core-C runtime

## Measured (P4 hand link, frozen tree `be698e8279c`)

After every Simple module resolves, these symbols remain undefined. They have
no definition in the core-C runtime, and no C source in `src/runtime/`
defines them. They are Rust-seed handlers or hosted Rust-only runtime.

The P4 binary is linked with `-Wl,--allow-shlib-undefined` (coordinator
decision, tagged workaround), so they are left unresolved. Any path that
reaches one of them fails at call time.

**`rt_cli_*`: 34 symbols.** These are pure-Simple CLI paths still bound to
seed Rust handlers.

```
rt_cli rt_cli_dispatch_rust rt_cli_handle_compile rt_cli_handle_diagram
rt_cli_handle_linkers rt_cli_handle_run rt_cli_handle_web rt_cli_run_brief
rt_cli_run_check rt_cli_run_code rt_cli_run_constr rt_cli_run_diff
rt_cli_run_feature_gen rt_cli_run_fix rt_cli_run_fmt rt_cli_run_gen_lean
rt_cli_run_info rt_cli_run_lex rt_cli_run_lint rt_cli_run_mcp
rt_cli_run_migrate rt_cli_run_query rt_cli_run_repl rt_cli_run_replay
rt_cli_run_sffi_gen rt_cli_run_spec_coverage rt_cli_run_spec_gen
rt_cli_run_spipe_docgen rt_cli_run_task_gen rt_cli_run_tests
rt_cli_run_todo_gen rt_cli_run_todo_scan rt_cli_run_verify rt_cli_watch_file
```

**Hosted leftovers: 13 symbols.**

```
rt_alloc_page_aligned rt_compile_to_native rt_compile_to_native_with_opt
rt_cpu_arch_name rt_font_load_array rt_gui_blend_span8 rt_madvise_raw
rt_mem_read_u32_boxed rt_mem_write_u32_boxed rt_mlock rt_msync_flags
rt_munlock rt_wait_u16_change
```

## What qualification needs

Each `rt_cli_*` call site needs a pure-Simple implementation (or a removed
call). Each hosted leftover needs a core-C or pure-Simple owner. Until then,
the hand-linked P4 is a diagnostic full CLI and not a qualified one. The
sanity results for the paths it does run are in the status doc
(`doc/03_plan/agent_tasks/simple_orchestrator_status_20261126.md`).

**`simple_core` pure-Simple definitions: 3 symbols.**

```
rt_term_poll rt_term_read_timeout rt_write_u32s_strided_to_raw
```

They are defined only in `src/runtime/simple_core/core_process.spl:435-439`
and `src/runtime/simple_core/core_array_ops.spl:677`. The first two are stubs
that return `0` and `""`; the third is real code. P3a compiled both modules
(measured, P4 lane), but the objects cannot join a core-C link:

- the definitions come out mangled, e.g.
  `runtime.simple_core.core_process.rt_term_poll`;
- the objects carry undefined references into the simple_core runtime's own
  ABI, and core-C defines none of them:
  - `core_array_ops`: `array_cap`, `array_items`, `array_ptr`,
    `register_array`, `set_array_len`, `normalize_index`,
    `rt_simple_core_transient_note`, and others;
  - `core_process`: `rt_simple_core_argv_array_new_owned` and
    `rt_simple_core_argv_array_push_owned`.

That code is coherent only in a simple-core runtime build. Linking it here
would either fail or mix two array ABIs. No C twin was added, because a second
implementation of `rt_write_u32s_strided_to_raw` would have no owner. These
three symbols stay unresolved, like the rest of this list.

## Update (2026-12-07, Batch A1-7)

- Confirmed commit `87edcfa20f3` already added `rt_madvise_raw`, `rt_msync_flags`, `rt_mlock`, `rt_munlock` in `src/runtime/runtime_legacy_core.c` and standalone `rt_cli_run_tests` / `rt_cli_run_file` in `src/runtime/runtime_native.c`.
- Added core-C hosted definitions and `src/runtime/runtime.h` declarations for all 5 remaining hosted symbols:
  - `rt_write_u32s_strided_to_raw` in `src/runtime/runtime_native.c`
  - `rt_cpu_arch_name` and `rt_font_load_array` in `src/runtime/runtime_core_host_services.c`
  - `rt_term_poll` and `rt_term_read_timeout` in `src/runtime/runtime_terminal.c`
- Migrated narrow parser/tool entrypoints (`src/lib/nogc_sync_mut/cli/standalone_parser.spl`, `src/lib/nogc_async_mut/cli/standalone_parser.spl`, `src/compiler/90.tools/fix/accessor_fix_main.spl`, `src/compiler/90.tools/perf/main.spl`, `src/compiler/90.tools/perf/optimizer.spl`) from `std.sffi.cli` to `cli_args`.
- Verified locally: `rt_write_u32s_to_raw_selfcheck` PASS, `check-runtime-no-duplicate-rt-symbols.shs` PASS (2167 symbols / 43 objects, 0 duplicated), `check-runtime-link-completeness.shs` on the 5 hosted `.spl` owners PASS (`missing=0`), plus `test/01_unit/runtime/hosted_runtime_c_abi_symbols_spec.spl` (5/5) and `test/01_unit/app/cli/narrow_cli_args_import_spec.spl` (1/1).
- Pending verification: P4 `--library-units-dynlib` shared-library link (`libsimple-std.so`, which still compiles `src/lib/nogc_sync_mut/sffi/cli.spl`'s 32 seed-only `rt_cli_*`/`rt_compile_to_native*` decls and 6 `src/os` baremetal symbols).

## 2026-12-18 Windows Verification (Lane 4, `Simple v1.0.0-rc.1`)

- **Host / Binary:** `windows_x86_64`, `source_sha=9767541118618aa891bf2b684ce41f355148a056`, `C:\dev\simple\bin\release\x86_64-pc-windows-msvc\simple.exe run` (`SIMPLE_LIB=src`, `SIMPLE_EXECUTION_MODE` unset)
- **Measured results:**
  - `test/01_unit/app/cli/narrow_cli_args_import_spec.spl`: FAIL (`rc=0`, `134.06s`, `0/1`: `Expected  to contain cli_args` — `rt_file_read_text` returned empty/nil)
  - `test/01_unit/runtime/hosted_runtime_c_abi_symbols_spec.spl`: FAIL (`rc=0`, `139.35s`, `0/5`: `Expected  to contain ...` — `rt_file_read_text` returned empty/nil)
- **Disposition:** Kept `verification_pending`. Both specs failed on `rc.1`, and P4 `--library-units-dynlib` / `rt_cli_*` / baremetal symbol qualification remains pending.
