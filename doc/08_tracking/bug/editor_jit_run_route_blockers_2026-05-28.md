## Triaged 2026-09-13 — LEFT OPEN, blocked by masking HIR-lowering issue

Status: OPEN (reopened 2026-12-23, vpclean-l1). Strict JIT still demotes with hybrid-interp-splice. See `doc/08_tracking/evidence/vpclean_l1_2026-12-23.md`.

Previous status: wait-verify (2026-12-22 Wave Q2 ARM64: `font_atlas_pixel_count` and `font_atlas_pixel_at` exported from `src/lib/nogc_sync_mut/text_layout/font_types.spl`; `editor_jit_import_resolution_spec.spl` 4/4 PASS; strict-JIT `src/app/editor/main.spl --version` exits 0 printing `Simple Editor v0.1.0` with 0 `font_atlas_pixel*` visibility errors (all 10 cleared), still logging `[engine-demotion] reason=hybrid-interp-splice` across 103 `rt_*/spl_*` externs; waiting-for `src/compiler_rust` `jit.rs` extern bridge and items 1/2)

Previously (2026-09-13): OPEN, RE-TRIAGED 2026-09-13 — the three filed items are NO LONGER OBSERVABLE because an EARLIER blocker now masks them. Measured on Windows x86_64 with seed `bin/simple` v1.0.0-rc.1: `SIMPLE_LIB=$(pwd)/src bin/simple run src/app/editor/main.spl -- --tui` exits 1 and the only JIT diagnostics emitted are `[jit-fallback] HIR lowering error: Unsupported feature: cannot infer field type while lowering gui_shell_run_sdl: struct ANY field window_title [in src/app/editor/main.spl]: whole module dropped to the interpreter (expect ~100-1000x slowdown)` followed by the matching `[INFO] JIT compilation failed, falling back to interpreter`. Neither `Copy: source vreg VReg(5) not found` (item 1) nor `rt_compile_to_native_with_opt` (item 2) appears at all — HIR lowering aborts the whole module before codegen runs, so those two cannot be confirmed either fixed or still broken from this repro. Item 3 was NOT re-verified: `codegen/instr/calls.rs` has been restructured since filing (`func_name_raw` at :3076, `sffi_name` at :3104-3105, `let func_name: Status: - partial (item 3 fixed; item 1 diagnostic tooling added; item 2 deferred)str = func_name_raw;` at :3109) and the cited line numbers 2362-2369 no longer point at the described code. Left OPEN, with the new masking blocker (`ANY`-typed `window_title` field inference in `gui_shell_run_sdl`) as the actionable next step; it must be cleared before items 1 and 2 can be re-measured.

---

# Bug: JIT (`bin/simple run`) route blockers for the editor

- **ID:** editor_jit_run_route_blockers
- **Severity:** P2
- **Date:** 2026-05-28
- **Area:** compiler / Cranelift JIT codegen + interpreter-extern bridge
- **Status:** OPEN, re-triaged 2026-09-13 — see the Status line at the top of this file; the three filed items are masked by an earlier HIR-lowering blocker and could not be re-measured.

## Summary

Running the editor (and similar code) via the Cranelift JIT (`bin/simple run`)
hits several distinct blockers. The native-build (AOT) route is unaffected —
these are JIT-path-only.

## 1. VReg(5) codegen stub-fallback (JIT-only)

`file_modified_time` fails JIT codegen with `Copy: source vreg VReg(5) not
found` and is replaced by an empty stub (`SIMPLE_NO_STUB_FALLBACK=1` makes it a
hard error). Native AOT compiles the same function fine, so the bug is in the
JIT codegen Copy/vreg value-map population, not the MIR. Effect: file watcher
silently no-ops under JIT.

Repro: `SIMPLE_LIB=$(pwd)/src bin/simple run src/app/editor/main.spl -- --tui`
(stub-fallback line appears early in stderr).

## 2. JIT cannot resolve interpreter-extern symbols

After the runtime-symbol name-list gaps were closed, the editor JIT reaches
`rt_compile_to_native_with_opt`, which is an `insert_simple!`-registered
interpreter-host extern (`compiler/src/interpreter_extern/`) with no C-ABI
runtime symbol and an ABI mismatch (tuple `(bool,text)` return / `&[Value]`
args). The JIT has no bridge to call interpreter-externs. Architectural —
needs a JIT↔interpreter-extern bridge design.

## 3. calls.rs alias-map emits un-aliased name

`instr/calls.rs:2362-2369` applies the rt-alias map to the lookup name
(`sffi_name`) but emits the un-aliased `func_name_raw` into the relocation, so
codegen-facing aliases (`rt_file_delete`→`rt_file_remove`,
`rt_print`→`rt_print_value`, `sys_get_args`→`rt_get_args`, ...) miss. Worked
around locally with `#[export_name]` wrappers; the proper fix is to emit the
aliased name.

## Impact / workaround

The editor (and code using these paths) cannot run via JIT today; use the
native-build route. Items 1 and 3 are tractable; item 2 needs design.

## Related work status (2026-05-29)

- `rt_native_eq`/`rt_native_neq` export fix — landed on main.
- 692 runtime-symbol name-list additions + alias wrappers — implemented locally,
  **held** (conflicts with a concurrent `runtime_symbols.rs` refactor on main;
  needs reconcile before landing).
- VReg(5) investigation (item 1) — **diagnostic tooling added** (2026-05-29).
  Auto-dump now fires on any "source vreg" compile error, printing post-inline
  MIR to stderr without needing `SIMPLE_NO_STUB_FALLBACK=1` or `SIMPLE_DUMP_MIR`.
  Also added `SIMPLE_DUMP_MIR=<name-filter>` env var for targeted pre-compile
  MIR inspection.
  Static analysis ruled out: (a) missing `vreg_values.insert` in any MirInst
  codegen arm; (b) broken `terminator.uses()` / `inst.uses()` in liveness.
  Revised root-cause hypothesis: the "JIT-only" framing likely reflects DCE
  omitting `file_modified_time` from the AOT editor build rather than a backend
  divergence — `compile_function_body` and `inline_small_pure_functions` are
  shared. The bug surfaces after multi-level inlining (e.g. `file_exists_mock`
  → `file_exists` → caller chain) introduced by the "inline non-tail calls" fix
  (commit 4a97bf5). The Copy-from-Return VReg synthesised by `remap_terminator`
  in mir_inline.rs may land in a cross-block position that the Variable-based
  SSA sync does not yet handle correctly for every callee shape.
  Root cause is NOT yet confirmed empirically.
  Next step: run `SIMPLE_LIB=$(pwd)/src bin/simple run src/app/editor/main.spl
  -- --tui` against the seed binary; the auto-dump will print the exact MIR and
  the undefined VReg's defining instruction (or lack thereof). Do NOT add a
  silent fallback to `compile_copy` — that would silently propagate garbage.
- Item 2 (interpreter-extern bridge) — **architectural, skip** for now. The JIT
  has no mechanism to call `insert_simple!`-registered interpreter-host externs
  (ABI mismatch: tuple return / `&[Value]` args). Needs design before any fix.
- Item 3 (alias-map emits un-aliased name) — **fixed** (2026-05-29).
  Root cause: `referenced_call_names` only inserted raw call names, so when
  Simple code calls e.g. `rt_file_delete`, `referenced_names` had
  `"rt_file_delete"` but not `"rt_file_remove"`. `declare_runtime_functions`
  therefore skipped `rt_file_remove` in `runtime_funcs`. The
  `runtime_funcs.get(sffi_name)` lookup at compile_call line 2616 returned None,
  falling through to the cross-module path which emitted the un-aliased symbol.
  Fix: extracted the alias table into `sffi_alias_target()` in `calls.rs` and
  added alias-target insertion to `referenced_call_names` in `common_backend.rs`.
  The `sffi_name` match in `compile_call` now delegates to `sffi_alias_target()`
  to keep both in sync. Aliases route through the 2616 branch (with correct
  text-arg expansion via `text_arg_indices`) instead of the cross-module path.

## See also

- `doc/08_tracking/feature/editor_markdown_editing_subsystem_2026-05-28.md`
  (editor render path — separate, native-route concern).
- `doc/08_tracking/bug/seed_octal_string_escape_misdecode_2026-05-28.md`.

---

## Triage 2026-11-25 (p2w2-ab lane, Windows x86_64, pinned seed `bin/simple.exe` v1.0.0-rc.1, release/1.0.0 @ eb3c9c25f74)

Re-ran the repro `SIMPLE_LIB=src bin/simple.exe run src/app/editor/main.spl -- --tui`:

- The 2026-09-13 masking blocker (`ANY`-typed `window_title` field inference
  in `gui_shell_run_sdl`) is **gone** — that HIR-lowering error no longer
  appears.
- A **new** earlier blocker now masks items 1 and 2: `[jit-fallback] HIR
  lowering error: ambiguous call to 'md_dispatch_motion': 2 co-compiled
  definitions (src/app/editor/md_dispatch.spl, src/lib/editor/view/md_editing.spl)
  ... [compiler_cross_module_private_symbol_collision]` — the whole module is
  dropped to the interpreter before codegen runs, so `Copy: source vreg
  VReg(5) not found` (item 1) and `rt_compile_to_native_with_opt` (item 2)
  still cannot be confirmed fixed or broken from this repro.
- Item 3 remains fixed (2026-05-29 note above); items 1 and 2 live in the
  Rust seed's Cranelift JIT (`codegen/instr/calls.rs`, vreg value-map) and an
  interpreter-extern bridge design respectively — both are Rust-seed-only /
  architectural and out of scope for a pure-Simple bounded fix.

**Classification: SKIP (still OPEN).** Actionable next step is now: resolve
the `md_dispatch_motion` duplicate-definition collision between
`src/app/editor/md_dispatch.spl` and `src/lib/editor/view/md_editing.spl`
(selective import or rename), then re-measure items 1 and 2.


---

## 2026-11-27 W4-9 Fix & Verification Update (Windows Seed Host)

- **Code changes (strict `src/app/editor/**` + `test/01_unit/app/editor/**` scope):**
  - Replaced `use app.editor.md_dispatch.*` wildcards and ambiguous calls in `src/app/editor/editor_ctrl_core.spl`, `editor_controller.spl`, `editor_ctrl_core2.spl`, `commands.spl`, `editor_ctrl_diagnostics.spl`, `editor_ctrl_lsp.spl`, `editor_ctrl_lsp2.spl`, `editor_ctrl_wiki.spl`, and `gui_shell_core.spl` with selective imports of `std.editor.view.md_editing.{md_dispatch_motion, md_apply_result}`, `std.editor.services.md_diagnostics.{md_diagnose}`, `std.editor.extensions.builtin.md_commands.{md_buffer_content}`, `std.editor.services.md_doc_stats.{md_compute_stats}`, and `app.editor.md_dispatch.{md_buffer_content, md_update_preview, md_update_preview_with_wiki}` (preserving `src/app/editor/md_dispatch.spl`'s public API).
  - Added `src/app/editor/editor_jit_helpers.spl` (`app_editor_layout_with_group`, `app_md_lsp_change_active`, `app_palette_show`, `app_palette_selected`, `app_palette_select_next`, `app_palette_select_prev`) and direct field reads on `ExtensionCommandEntry` / `ExtensionCommandInvocation` to eliminate all 10 semantic private-fn visibility errors when loading `src/app/editor/main.spl` under strict JIT.
  - Added `test/01_unit/app/editor/editor_jit_import_resolution_spec.spl` (with `@engine-reach: interpreter-only`).
- **Verbatim Windows verification:**
  - `SIMPLE_EXECUTION_MODE=jit SIMPLE_JIT_STRICT=1 simple.exe run src/app/editor/main.spl --version` -> ZERO ambiguous-call or semantic visibility errors; executed entrypoint printing `Simple Editor v0.1.0` (`STRICT_JIT_RC=0`), while still logging `[engine-demotion] reason=hybrid-interp-splice detail=<95 GPU/SDL/OpenGL/WebGPU/OneAPI/Font/DAP/OwnedProcess rt_* externs>`.
  - `test/01_unit/app/editor/editor_jit_import_resolution_spec.spl`: `outcome=OK declared>=4 executed=4 passed=4 failed=0` (`RC=0`).
  - `tui_split_owner_imports_spec.spl`: `6 passed, 0 failed`; `phase2_editor_type_imports_spec.spl`: `3 passed, 0 failed`; `keybinding_dispatch_spec.spl`: `3 passed, 0 failed`; `md_toggle_bold_spec.spl`: `13 passed, 0 failed`; `editor_hardening_spec.spl`: `56 passed, 3 failed` (pre-existing Windows `is_err` on `bool` for `write_frame`/`start_simple_adapter`).
- **Status:** `fix-implemented-verification-pending` (`waiting-for:` `src/compiler_rust` items 1/2 native Cranelift `VReg(5)` / ABI extern support and eliminating `hybrid-interp-splice` extern fallback outside this slim sparse worktree).

## Verification Update (2026-12-22, Wave P2, `linux_aarch64`, `F_BASE=5f1e910f36e351bc89c58959a4b08dbde7eb362b`)

- **Disposition:** HELD `verification_pending`.
- Frozen seed (`sha256: b971462491a23d668f82529274bed61f1fa738cad10d7ef8bcfbb326270668d5`):
  - `test/01_unit/app/editor/editor_jit_import_resolution_spec.spl` (`--mode=interpreter`): `4/4 PASS` (`rc=0`).
  - `SIMPLE_LIB=src SIMPLE_EXECUTION_MODE=jit SIMPLE_JIT_STRICT=1 <tip-seed> run src/app/editor/main.spl --version`: **`rc=1`**!
    - Emitted `[engine-demotion] reason=hybrid-interp-splice` covering `103` `rt_*/spl_*` extern symbols.
    - Failed semantic visibility checks with 10 errors for private fn `font_atlas_pixel_at` (3 callers) and `font_atlas_pixel_count` (7 callers) in `src/lib/nogc_sync_mut/text_layout/font_types.spl` imported by `src/lib/gc_async_mut/gpu/engine2d/*.spl`.
- **Remaining blockers:** preserved `blk_p5a_w3_thor` (`src/compiler_rust/compiler/src/codegen/jit.rs` `hybrid-interp-splice` extern bridge and items 1/2) plus new `blk_p2_b4_font_atlas_visibility` (`src/lib/nogc_sync_mut/text_layout/font_types.spl`).
- Evidence: `doc/08_tracking/evidence/wave_p2_vp_bug_drain_2026-12-22.md`.

## Verification Update (2026-12-22, Wave Q2, `linux_aarch64`, `Q_BASE=6cf648788ca05b658d01734fd5a251a34648fc90`)

- **Disposition:** HELD `verification_pending`.
- **Fix:** Added `export font_atlas_pixel_count, font_atlas_pixel_at` in `src/lib/nogc_sync_mut/text_layout/font_types.spl` (preserving all 6 grandfathered functions in `scripts/check/private_import_baseline.txt` and avoiding bare-primitive `pub fn` additions).
- Frozen seed (`<tip-seed>`, `sha256: b971462491a23d668f82529274bed61f1fa738cad10d7ef8bcfbb326270668d5`):
  - `test/01_unit/lib/nogc_sync_mut/text_layout/font_atlas_pixel_visibility_spec.spl`: `2/2 PASS` (`rc=0`) in both interpreter and strict-JIT modes.
  - `test/01_unit/app/editor/editor_jit_import_resolution_spec.spl` (`--mode=interpreter`): `4/4 PASS` (`rc=0`).
  - `SIMPLE_LIB=src SIMPLE_EXECUTION_MODE=jit SIMPLE_JIT_STRICT=1 <tip-seed> run src/app/editor/main.spl --version`: **`rc=0`**, printed `Simple Editor v0.1.0`.
    - All 10 `font_atlas_pixel_at` / `font_atlas_pixel_count` semantic visibility errors are eliminated (`0` matches in stderr).
    - Still logs `[engine-demotion] reason=hybrid-interp-splice` covering `103` `rt_*/spl_*` extern symbols.
- **Remaining blocker:** `blk_p5a_w3_thor` (`src/compiler_rust/compiler/src/codegen/jit.rs` `hybrid-interp-splice` extern bridge and items 1/2). Removed resolved `blk_p2_b4_font_atlas_visibility`.
- Evidence: `doc/08_tracking/evidence/wave_q2_font_atlas_visibility_fix_2026-12-22.md`.
