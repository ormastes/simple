# BUG: winit GUI window composites but is not registered with the macOS window server / accessibility layer

- **Date:** 2026-07-06
- **Severity:** HIGH — blocks ALL live GUI interaction on macOS (clicks, typing, drag, programmatic control)
- **Status:** verification_pending
- **Area:** GUI / winit runtime / macOS launch path
- **Fix owner:** GuiRenderer / spl_winit work (task #25)
- **Related:** `doc/08_tracking/bug/macos_winit_window_not_displayed_2026-05-28.md` (predecessor: window not displayed at all; this bug is the residue after the .app-bundle workaround makes it display)

## 2026-09-22 delegated restart audit

The isolated winit branch was recovered at `d98cb8fdc85` with its real-input
regression intact. Current admitted pure-Simple full-CLI GUI provenance is
still required before execution. No new native failure or pass is claimed,
and the record remains open. The regression manual at
`doc/06_spec/03_system/app/gui/feature/macos_window_registration_spec.md`
records installed observer tools and the newly identified monitoring gap:
LaunchServices does not make the GUI application a descendant of the shell
launcher, and its strict PID receipt arrives after AX registration. A launcher
RSS receipt cannot stand in for measured application startup/descendant RSS.

## Symptom

The widget-showcase window launched via `scripts/gui/macos-gui-run.shs` **renders and composites
on screen** (visible, correct pixels — evidence `build/showcase-evidence/standalone_screen.png`;
`CGWindowListCopyWindowInfo` lists the surface `onscreen=true, layer=0`), but the owning process
has **no application-level activation/accessibility registration** — the compositor knows the
surface, the Aqua session does not know the app:

1. **User-confirmed:** the window cannot be dragged and does not respond to any interaction
   (clicks never land — the window never becomes frontmost/key).
2. **Programmatic raise/position fails silently:** System Events sees no process named
   `"SimpleGui"` and no process by `unix id` even while `ps`/`pgrep` show it alive
   (`osascript` → "no process for pid …"). The launcher's own nudge loop
   (`scripts/gui/macos-gui-run.shs:93-111`, name-based `tell application "SimpleGui"`)
   silently no-ops on the same query, so the window is left behind other windows under load.
3. **Screen-recording/allowlist layer can't bind it:** computer-use
   `request_access(["SimpleGui"])` → denied `not_installed` (throwaway bundle id
   `com.simple.gui.run.$$` under `/var/folders`, never LaunchServices-installed).
4. **Consequence:** real OS input (CGEvent via `cliclick`) cannot be delivered to the app —
   the click lands on whatever window IS frontmost. Titlebar drag does not move the window
   (see drag-regression evidence below).

## Repro

```sh
# from repo root, macOS (needs src/compiler_rust/target/gui/debug/simple built with --features gui)
SIMPLE_TIMEOUT_SECONDS=200 scripts/gui/macos-gui-run.shs examples/06_io/ui/widget_showcase_gui.spl
# window appears (composited) after ~20-40 s (debug driver, interpret mode), then:
osascript -e 'tell application "System Events" to count windows of (processes whose name is "SimpleGui")'
#   -> error / empty: process invisible to accessibility layer
cliclick dd:460,130 w:300 dm:530,170 dm:610,210 w:200 du:610,210   # titlebar drag
# -> window does not move; clicks/typing never land in the app
```

## Evidence (build/showcase-evidence/)

- `standalone_screen.png` — window composited on-screen, full widget gallery (render itself OK).
- `click_before.png`, `standalone_before_click.png`, `standalone_after_click.png` — injection
  attempts: window not frontmost / not raisable, CGEvent clicks land elsewhere.
- `drag_before.png` / `drag_after.png` + `drag_test.txt` + `drag_after_windowlist.txt` —
  explicit titlebar-drag regression test (EXECUTED, FAIL as expected today):
  window-server bounds `X=200 Y=120 520x692` before AND after a real CGEvent titlebar drag
  of (+150,+80) — **delta (0,0)**; the mouse-down was instead routed to the occluded window
  behind (menu bar flipped SimpleGui → Terminal). `CGWindowListCopyWindowInfo` DOES see the
  window (`onscreen=true, layer=0`) — the surface is composited; what's missing is the
  process-level activation/AX registration, so no input routing. This pair is the
  regression check for the #25 fix: after the fix the window must move by the drag delta
  and keep frontmost.
- `standalone_launch_cmd*.out` — launcher outputs incl. silent nudge no-op.
- Launcher nudge code: `scripts/gui/macos-gui-run.shs:93-111`.

## Root-cause direction

The CLI-spawned GUI driver never sets an **NSApplication activation policy** — a plain
`NSApplicationActivationPolicyProhibited`-equivalent process owns the window, so the Aqua
session composites the surface but does not register it as an interactive application:
no Dock/app-switcher entry, no accessibility (AX) tree, cannot become frontmost/key, no
mouse/keyboard routing. The `.app`-bundle wrapper (macos-gui-run.shs) was enough to make
the window *display* (2026-05-28 bug) but not to register it for *interaction*.

**Fix (owned by GuiRenderer/spl_winit, task #25):**
- Set activation policy **Regular** (`NSApp.setActivationPolicy(.regular)`) in the winit
  runtime before the first window is mapped, and call
  `NSApp.activate(ignoringOtherApps:)` after map.
- Then the launcher nudge can be made deterministic (and should target the launched PID,
  not the process name, since examples-safety re-execs an isolated child).

## Regression test (for #25)

Re-run the drag repro above; PASS criteria:
1. `System Events` finds the process and `count of windows` >= 1;
2. titlebar CGEvent drag moves the window by the drag delta (compare
   `drag_before.png`/`drag_after.png` window bounding boxes);
3. a CGEvent click on the "Run" button increments the on-frame `Clicks` counter
   (`SIMPLE_EVT_LOG` shows `[widget-showcase] input left_button …`).

## 2026-09-21 scoped registration audit

At baseline `6a7a22ddc37`, both winit providers already configure activation
policy Regular; the dynamic provider also activates the app and orders its
window frontmost/key. A new pure-Simple live regression fixture removes the
widget showcase dependency:
`test/03_system/app/gui/feature/macos_window_registration_spec.spl`.
Its procedure and limitations are recorded in
`doc/06_spec/03_system/app/gui/feature/macos_window_registration_spec.md`.

The installed release-path binary could not execute the canonical launcher
invocation: it exited before a window with `No source file specified for
interpret mode`. With bootstrap delegation disabled, it identifies itself as
a Rust seed and cannot parse the current imported `process_ops.spl`. Therefore
this audit does not claim a new live PASS or change the bug status. Qualification
still needs a current pure-Simple runtime; no full bootstrap was attempted.

## 2026-11-04 live macOS run (lane 4) — non-qualifying (strict_evidence=0)

Host macOS 26 arm64; tree release/1.0.0 `1ebaf7d1e1f`; `libspl_winit.dylib` built
from that tree's `src/runtime/spl_winit`; launcher
`scripts/gui/macos-gui-run.shs` with `SIMPLE_GUI_BINARY` = seed `/Users/ormastes/.local/share/simple-seeds/release100-7a0e6fe516f-20261031/simple`
(receipt `macos_gui_run_pid_receipt_v3`, `strict_evidence=0`, selected ==
bundled hash `f923ed0f…62aa9`).
- AX finds exactly one window "Simple registration regression" for the launched PID.
- Real cliclick titlebar drag moved AX position 700,206 -> 850,286 (exactly +150,+80).
- Screen capture shows the window composited with the fixture's 0x204466 fill.
- Instrumented copy of the fixture received Moved(2), MouseButton(20 press),
  Keyboard(10, keycode 81 press) from real input: presented/moved/clicked/q all true.
- AX press of the native close button delivers CloseRequested (loop exits in ~1 s).
- The physical cliclick on the close button did not produce CloseRequested in
  three runs. A macOS screen-recording privacy prompt was over the traffic-light
  area during these runs (it was not dismissed: that is a user security choice),
  so the physical close-click result is inconclusive, not a provider defect.
Registration + input delivery are demonstrated live; qualification still needs
the strict receipt from an admitted pure-Simple full-CLI (Lane 1) and an
unobstructed close click. Status: open (source repair live-confirmed except close-click).


## Apple M4 Host Verification (2026-12-09, Wave 4)

- **Host:** Apple M4 (`aarch64-apple-darwin`, macOS 26.5 `BuildVersion 25F71`, 24 GiB RAM)
- **Source & build verification:**
  - `src/runtime/spl_winit/src/lib.rs` sets both `NSApplicationActivationPolicy::Regular` (line 446) and `ActivationPolicy::Regular` (lines 613–614); `src/runtime/hosted_cocoa.c:254` and `src/runtime/hosted/cocoa.rs:234` also set `NSApplicationActivationPolicyRegular` / `Regular`.
  - `cargo check --manifest-path src/runtime/spl_winit/Cargo.toml`: **PASS** (exit 0 on macOS 26.5).
  - Note: `build/sffi/libspl_winit.dylib` is not prebuilt in `/Users/ormastes/simple/build/sffi/` (only `libspl_metal.dylib` is present), and `scripts/audit/winit-lifecycle-contract.shs` fails its grep pattern at line 42 (`stored_events.remove(&ev).is_some() as i64`) because `src/runtime/spl_winit/src/lib.rs:1299` returns bool `ps.inner.stored_events.remove(&ev).is_some()`. Live Window Server launch remains unbuilt (`libspl_winit.dylib` absent).


## 2026-12-09 Apple M4 Fix & Verification (`work/mac-fix-bugs-20261209`)

- **Fix applied (`scripts/audit/winit-lifecycle-contract.shs`):** Updated stale grep assertions at lines 42-44 (`'stored_events.remove(&ev).is_some()'` and `'ps.loop_id != el'`) to match `src/runtime/spl_winit/src/lib.rs:721-724,1299`, where `rt_winit_event_free` returns `bool` and `rt_winit_event_loop_free` guards against `ps.loop_id != el` from `next_native_id()`.
- **Audit & unit checks:**
  - `sh scripts/audit/winit-lifecycle-contract.shs` -> `PASS: Winit lifecycle ownership propagates status without extra calls or retained memory` (`EXIT=0`).
  - `cargo test --manifest-path src/runtime/spl_winit/Cargo.toml` -> `7 passed; 0 failed` (`EXIT=0`).
  - `sh scripts/build/build_spl_winit.shs` -> staged `build/sffi/libspl_winit.dylib` (`codesign --verify` ok, SHA-256 `ea7c1d8b08a92a0a31ce08aec6271b2ee30d3d1c0831750743bc21841d492ea5`, `EXIT=0`).
  - `hosted_cocoa_frame_selfcheck.c` + `src/runtime/hosted_cocoa.c` -> `COCOA_FRAME_SELFCHECK_PASS` (`EXIT=0`).
- **Interpreter boundary:** `test/03_system/app/gui/feature/macos_window_registration_spec.spl` fails in the Dec 7 prebuilt interpreter (`--mode=interpreter`) on `unbound extern function: spl_dlopen` (`EXIT=1`); full WindowServer AX registration requires running a `.app`-bundled native binary via `scripts/gui/gui-run.shs`.
- **Recommendation:** Keep `open` until live native `.app` WindowServer AX registration check is run under an interactive GUI session (or update DB once `macos_window_registration_spec.spl` passes natively).

## 2026-12-18 Wave 4 Batch A Fixes & macOS/Metal Verification (`work/carbon-macos-gui-metal-fixes-rel-20261218`)

- **Fixed `ffi_gen.specs` module name collision:** Removed stale duplicate `src/app/ffi_gen/specs/module_gen_spec.spl` (and empty directory `src/app/ffi_gen/specs/`) and retained `use std.text.{NL}` in canonical `src/app/ffi_gen.specs/module_gen_spec.spl`. After this fix, `check-macos-gui-live-window-evidence.shs` (`compile --format=smf src/app/ui_shared_mdi/live_window.spl`) advances cleanly past `load_sources` (`17027/17027` files loaded, `0` failed, collision gone).
- **Fixed `SIMPLE_PROJECT_ROOT` fallback in entrypoint admission (`src/app/compiler_entrypoint/source_authority.spl`, `src/app/compiler_entrypoint/admission.spl`):** Added fail-closed `compiler_source_authority_resolve_checkout_root_from_v1` / `compiler_source_authority_resolve_checkout_root_v1` so when `cwd` is not a valid git checkout (e.g., `cwd=/` under macOS LaunchServices `open -n`), admission falls back to `SIMPLE_PROJECT_ROOT` after validating against path traversal (`..`/`.`), relative paths, filesystem roots (`/`), control characters (`\0`, `\n`, `\r`, `|`), symlinks/missing/file paths (`dir_is_real_no_follow`), and non-git directories (`source-inventory-root-not-git`), while still preferring a valid git checkout `cwd` when present. Added unit test `test/01_unit/app/compiler_entrypoint/admission_project_root_spec.spl` (`4 passed, 0 failed` in `--mode=interpreter`).
- **Exact remaining blockers in `check-macos-gui-live-window-evidence.shs` (`rc=1`, `reason=live-artifact-compile-failed`):**
  1. `simple compile --format=smf src/app/ui_shared_mdi/live_window.spl` runs whole-repo `parse` across all `17027` files in `src/` (no `--entry-closure` scoping in `cli_compile_pure_simple`), failing on pre-existing unparsed files elsewhere under `src/` (e.g., `src/runtime/startup/baremetal/*/start.spl`, `src/lib/core/*`, `src/compiler/35.semantics/*`, `src/app/lsp/*`).
  2. The Dec 17 prebuilt binary `/Users/ormastes/simple/bin/release/aarch64-apple-darwin-macho/simple` does not yet contain the rebuilt `admission.spl`/`source_authority.spl` change (no LLVM `native-build` performed in this batch); re-deploying the pure-Simple binary after merge is required for `open -n` (`cwd=/`) to exercise the new `SIMPLE_PROJECT_ROOT` fallback natively.
- **macOS Aqua/Metal/Mach-O sweep:** `macos-gui-run.shs --self-test` PASS, `macos_gui_run_contract_test.shs` PASS (6/6), `winit-lifecycle-contract.shs` PASS, `macho_subsections_dead_strip_darwin_test.shs` PASS, `coff_macho_alias_subsection_gc_spec.spl` PASS (3/3), `metal_glyph_outline_raster_spec.spl` PASS (2/2), `gpu_offload_metal_lane_spec.spl` PASS (3/3), `wm_retained_web2d_perf_receipt_spec.spl` PASS (5/5). Status remains `open` (aligned with `.sdn`).

## 2026-12-18 Wave 4 Lane W4-5 Entry-Closure SMF Scoping & Live Gate Verification (`work/carbon-macos-gui-live-smf-rel-20261218`)

- **Fixed `compile` CLI / `cli_compile_pure_simple` whole-repo loading (`src/app/io/_CliCompile/compile_opt_and_driver.spl`):**
  - Added `--entry-closure` (default for single-file pure-Simple `compile`), `--whole-source` (explicit opt-out), and `--source <dir>` / `--source=<dir>` option parsing to `cli_compile`, rejecting incompatible `--entry-closure` + `--whole-source` and `--whole-source` + `--source` combinations.
  - Scoped `cli_compile_pure_simple` by saving/restoring `SIMPLE_NATIVE_BUILD_ENTRY` and `SIMPLE_NATIVE_BUILD_ENTRY_CLOSURE` via `native_build_env_saved_v1` / `native_build_env_restore_v1`, exporting `entry_path` and `SIMPLE_NATIVE_BUILD_ENTRY_CLOSURE="0"` during compilation (and resolving `--source` roots via `_native_build_entry_closure` / `native_build_closure_snapshot_root_v1` / `native_build_closure_source_roots_v1` when specified), so single-file `compile --format=smf` no longer bulk-loads all 17,027 files under `src/`.
- **Fixed `scripts/check/check-macos-gui-live-window-evidence.shs` SMF invocation:**
  - `prepare_live_artifact()` now exports `SIMPLE_LIB="${SIMPLE_LIB:-src}"`, `SIMPLE_NATIVE_BUILD_ENTRY="$SAMPLE_SPL"`, and `SIMPLE_NATIVE_BUILD_ENTRY_CLOSURE=0` (plus passes `--entry-closure` whenever `"$SIMPLE_BIN" compile --help` advertises it, preserving compatibility with the Dec 17 prebuilt binary while automatically enabling the CLI flag on rebuilt binaries).
- **Added unit/contract tests:**
  - `test/01_unit/scripts/macos_gui_live_window_evidence_contract_test.shs` (`PASS — macos_gui_live_window_evidence_contract_test (2 cases checked)`).
  - `test/01_unit/app/compile/cli_compile_entry_closure_contract_spec.spl` (`3 passed, 0 failed` under `--mode=interpreter`).
- **Live macOS verification (`SIMPLE_FILE_WORKERS=2`, prebuilt Dec 17 `/Users/ormastes/simple/bin/release/aarch64-apple-darwin-macho/simple`):**
  - `sh scripts/check/check-macos-gui-live-window-evidence.shs` -> `exit 1` (`macos_gui_live_window_evidence_status=fail`, `macos_gui_live_window_evidence_reason=live-artifact-compile-failed`, `macos_gui_live_window_evidence_mdi_titlebar_contract_status=pass` with all 5 markup/css checks `true`):
    - **Before fix:** `compile --format=smf src/app/ui_shared_mdi/live_window.spl` loaded all 17,027 `src/` files and failed whole-repo parse on unrelated files.
    - **After fix:** `source_closure` scoped strictly to **279** modules (`parse`: `279/279`, `hir`: `279/279`, `mir`: `279/279`, `borrow_check`: `279/279`, `process_async`/`optimize_mir`/`weave_aop`: `279/279`) and reached `phase=smf_package` (`driver_aot_smf_output.spl:283`), failing closed cleanly on host Mach-O packaging: `error: SMF packaging needs ELF object code, but the backend produced a Mach-O object for this host target`.
  - `sh scripts/gui/macos-gui-run.shs --self-test` -> `PASS`.
  - `sh test/01_unit/scripts/macos_gui_run_contract_test.shs` -> `PASS — macos_gui_run_contract_test (6 cases checked)`.
- **Remaining gap:** Live macOS SMF packaging/execution remains blocked on ELF-only `compile_to_smf` (plus slim-core lacking `smf-run` and local `libspl_winit.dylib` / rebuilt binary deployment). Status remains `open` (aligned with `.sdn`).

## 2026-12-18 Wave 5 Lane 1 Mach-O SMF Packaging & Shared MDI Gate Fix (`work/carbon-macho-smf-packaging-rel-20261218`)

- **Mach-O 64-bit SMF packaging (`src/compiler/80.driver/`):**
  - Updated `smf_elf_parser.spl`, `driver_aot_smf_output.spl`, and `smf_writer.spl` to support Mach-O 64-bit little-endian `MH_OBJECT` (`0xFEEDFACF`, `LC_SEGMENT_64`) `__TEXT,__text` extraction and fail-closed validation via `smf_object_packaging_error`.
  - Ignores debug/metadata non-code sections (`__LD,__compact_unwind`, `__DWARF`, `__LLVM`, `__eh_frame`, `__compact_unwind`, `__gcc_except_tab`), fails closed on non-code section relocations (`__DATA`, `__TEXT,__cstring`, etc.), malformed Mach-O headers, COFF headers (`0x64 0x86`, `0x64 0xAA`), and unknown headers while preserving ELF64 support.
  - Patch-bumped `compiler_driver` (`1.33.8` -> `1.33.9`) in `config/build/carbon_lib_packs.sdn` and resealed `.xxh3_2da0fc1a971164c1.csm`.
- **Shared MDI & live-window source gate (`src/app/ui_shared_mdi/main.spl`, `test/01_unit/scripts/macos_gui_live_window_gate_source_spec.spl`):**
  - Routed `ui_shared_mdi/main.spl` browser iframe markup through `shared_mdi_browser_iframe_html(browser_url)` to sanitize/escape `SIMPLE_BROWSER_URL`.
  - Updated `macos_gui_live_window_gate_source_spec.spl` to check `winit_present_rgba_u32` and `rt_winit_window_present_staged(win.handle, w, h)` in `window_winit.spl` and cleared `@tag:in-development`.
- **Verification (`SIMPLE_FILE_WORKERS=2 --no-db --mode=interpreter`):**
  - `test/01_unit/compiler/driver/smf_macho_packaging_spec.spl`: `6 passed, 0 failed`
  - `test/01_unit/scripts/macos_gui_live_window_gate_source_spec.spl`: `7 passed, 0 failed`
  - `smf_elf_rela_text_section_spec.spl` (`7/7`), `smf_elf_relocated_data_section_spec.spl` (`9/9`), `smf_record_parts_scoped_codegen_spec.spl` (`1/1`), `smf_elf_passthrough_spec.spl` (`5/5`)
  - `sh scripts/gui/macos-gui-run.shs --self-test`, `sh test/01_unit/scripts/macos_gui_run_contract_test.shs` (`6 cases`), `sh test/01_unit/scripts/macos_gui_live_window_evidence_contract_test.shs` (`2 cases`) -> `PASS`
- **Remaining gap:** Rebuilding/deploying the host `simple` binary with the updated SMF driver + `smf-run` / multi-module object merging / `libspl_winit.dylib` for full end-to-end WindowServer SMF execution remains open. `Status: open` (aligned with `.sdn`).

## 2026-12-21 GPU Separated Lane — Multi-Part SMF Validation & Packaging (`IMPL_SHA=84b4d3bc83478281388d6a97ea01e24de2943196`)

- Added `pub fn smf_object_spool_part_names_v1` (`src/compiler/80.driver/driver_build/smf_object_spool_v1.spl`) and `smf_package_spooled_parts_v1` (`src/compiler/80.driver/driver_aot_smf_output.spl`) to validate every spooled module `.o` part via `smf_object_packaging_error` before assembly, extract and concatenate `.text` / `__TEXT,__text` across all sorted parts for multi-module `code_only` SMF output, and fail closed on corrupt parts or multi-part `elf_embedded`/`reloc_sections`.
- Added `test/01_unit/compiler/driver/smf_multipart_packaging_spec.spl`.
- Verified: `macos-gui-run.shs --self-test` **PASS**, `macos_gui_run_contract_test.shs` **PASS** (6 cases), `macos_gui_live_window_evidence_contract_test.shs` **PASS** (2 cases), `winit-lifecycle-contract.shs` **PASS**, `smf_macho_packaging_spec.spl` **6/6 PASS**, `smf_multipart_packaging_spec.spl` **3/3 PASS**, `macos_gui_live_window_gate_source_spec.spl` **7/7 PASS**.
- Status: **verification_pending** (pending live macOS Aqua WindowServer check with rebuilt binary and `libspl_winit.dylib`). Evidence: `doc/08_tracking/evidence/gpu_lane_rel100_2026-12-21.md`.
