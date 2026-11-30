# Full-CLI qualification blocker: `rt_cli_*` and hosted runtime symbols have no core-C definition

- **Date:** 2026-11-30
- **Status:** OPEN (P1). **Blocks full-CLI qualification** of a pure-Simple P4.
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
