# Editor rewind audit: what e274cd33719 removed under src/app/editor and src/lib/editor

**Date:** 2026-12-08
**Status:** 2 items restored, 6 listed without a change (reasons below)
**Stacked on:** PR #15529 (`work/editor-controller-spec-red-20261208`), which restored
same-span selection preservation (`ccab10fb12b`) and the fold cursor-ride (`cd25580ff88`)
**Spec:** `test/03_system/gui/editor_rewind_e274_restore_spec.spl`

## Method

`git diff e274cd33719~1 e274cd33719 -- src/app/editor src/lib/editor`: 77 files,
+1727 / -2592. Each removed line (more than 8 characters, not a comment) was
checked against the same file on the base: 1865 removed lines, ~400 still absent.
Each absent line was grouped into an item. Each item was traced with
`git log -S` to the commit that added it, then compared with its current form.
Most absent lines are not lost features. They are lines that later commits wrote
differently: `.slice(a, len)` byte cuts (`d32f59d93f5`), DAP/LSP process I/O moved to
`process_ops`, and DrawIR SDL rendering restored by `148bf2ed6f2`.
Function level: 110 functions were removed. 25 were re-added in the same commit.
Of the 85 left, 71 are back in the same file, 10 are back in another file
(`rt_process_*` externs), and 4 are still missing (rows 1-2 and row 9 below).

## Table

| # | Removed item | Origin commit | Present on base? | Spec coverage | Action |
|---|--------------|---------------|------------------|---------------|--------|
| 1 | `markdown.toggle_bold` palette route + `EditorController._markdown_toggle_bold` (dispatches the typed kernel handler; refuses non-markdown docs) | `035e419d5aa` | NO. The palette fell to `md_commands_dispatch`, which reports "markdown command unavailable" | new spec, 2 scenarios | **RESTORED** |
| 2 | `_editor_markdown_replace_line` helper (`editor_markdown_helpers.spl`) | `035e419d5aa` | NO | through row 1 | **RESTORED** |
| 3 | Controller host with the typed markdown handlers registered | `035e419d5aa` (moved into `extension_host_with_builtin_handlers()` in lib) | lib helper present; the controller still called `extension_host_with_builtins()` | through row 1 | **RESTORED** (calls the lib helper) |
| 4 | Rename/workspace-edit preview conflict **reason** span (`workspace-edit-conflict-reason`) in `gui_shell.spl` + `gui_shell_render.spl` | `ccab10fb12b` ("rename-conflict badge dropped its reason") | NO (badge only) | new spec; `editor_gui_spec.spl:558` checks only a substring | **RESTORED** |
| 5 | Same-span selection preservation (controller + `editor_ctrl_lsp.spl`) | `ccab10fb12b` | yes (#15529) | `editor_controller_spec` | none |
| 6 | Fold cursor-ride | `cd25580ff88` | yes (#15529) | `editor_controller_spec` | none |
| 7 | Quick-fix "diagnostics available" via `markdown.provide_diagnostics` dispatch instead of direct `md_diagnose` | `035e419d5aa` | NO | the status text is the same either way, so no spec can show the difference | list only |
| 8 | GUI task toggle via `markdown.toggle_task` dispatch (`gui_shell_core.spl`) | `035e419d5aa` | NO (direct `md_assist_toggle_task`) | same as row 7 | list only |
| 9 | Removal of wildcard `activate_event("*")` at GUI init | `035e419d5aa` | NO. Later the profile plan `610229eb0a8` (REQ-CARET-EXT-003) deliberately keeps `"*"` for the `editor` profile | — | list only. Conflicts with the newer design |
| 10 | `gui_shell_present_frame_sdl(...) -> bool` (forwards the SDL present result) | `95191367339` | NO (wrapper returns unit; lib `gui_sdl_present_frame -> bool` is present) | needs a live SDL window; both callers ignore the result | list only |
| 11 | `simpleos_settings_schema() -> [ConfigFieldDescriptor]` | `f119f8b7120` | NO. The base declares `-> [SettingDescriptor]`, a type that no longer exists anywhere in `src/` | only a source-text check (`editor_settings_platform_spec.spl:53`); nothing calls it, and the interpreter does not reject the unknown return type | list only. A real dangling type, but no spec can fail on it |
| 12 | Wrapped I/O (`std.io_runtime` / `app.io.mod` / `env_ops`) replaced by direct `rt_*` externs in `debug_process_runtime.spl`, `editor_ctrl_lsp.spl`, `tui_main.spl`, smoke drivers | `ec35449db2c` and the no-direct-rt migration | partly (`editor_extension_roots`, `editor_path_text_helpers` re-wrapped; `debug_process_runtime`, `editor_ctrl_lsp`, `tui_main` still direct) | behaviour is the same; the `no-direct-rt` ratchet covers this, not a spec | list only |
| 13 | Span-append scan migration (`run_start` slices instead of per-char `char_at` concat) in `editor_json_helpers`, `debug_session_dap_protocol`, `debug_session_registry`, `lsp_result_panel`, `md_search`, `diagnostics`, `completion`, `preview_pane`, `command_palette` | `38eab98f352` | NO in these files | performance only; output is the same | list only. Candidate for a perf follow-up |
| 14 | Lib config/platform/settings_schema/keybindings, `gui_backend`, `gui_sdl_bridge` DrawIR renderer, dock-layout accessors, custom-editor status segments (GUI + TUI), TUI theme from config, DAP `poll_messages` | various | yes (restored later or written differently, e.g. `editor_debug_dap_client_poll_messages`) | — | none |

## Red / green (seed `src/compiler_rust/target/bootstrap/simple run`)

- `editor_rewind_e274_restore_spec.spl` without the restore:
  `outcome=ERROR executed=3 passed=0 failed=3`. Failure messages: "markdown command
  unavailable" (x2) and the conflict-reason assertion false.
- With the restore: `outcome=OK executed=3 passed=3 failed=0`.
- `editor_controller_spec.spl`: `passed=92 failed=2`, the same as the #15529 baseline
  (the two call-hierarchy hydration reds).
- `markdown_extension_slice_spec.spl`: `passed=6 failed=0`.
- `editor_gui_spec.spl`: `passed=64 failed=16` before AND after. The failing sets are
  identical, so nothing is new. Its "renders rename preview conflicts" case is red on
  both sides, probably for a separate reason that was not confirmed. Its JSON literal
  ends in `...14}},...}]}}`, and `}}` is the escape for a single literal `}`, so the
  preview probably never parses (the W-STR-BRACE-001 class). The new spec builds that literal with a `close` variable, as
  #15529 does.
