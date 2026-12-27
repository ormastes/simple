# Carbon Parallel Web/GUI & Four-Theme Execution Plan (2026-12-26)

- **Target Branches:** `ormastes/simple` `release/1.0.0`, `ormastes/simple-browser` `main`, `ormastes/simple-os` `main` (frozen `src/os/**`, `examples/09_embedded/simple_os/**`, and `src/app/browser/**` backports in `simple` require `Allow-Frozen-Legacy-Update: <repo>` + forward port)
- **Baseline SHA:** `636ff8bbbd` (includes `#21137` / `15a896dbfb`)
- **Upstream References:** `doc/03_plan/ui/web_gui_handover_2026-12-25.md`, `doc/08_tracking/handover/theme_four_config_handover_2026-12-25.md`, `doc/03_plan/ui/web_gui_theme_replan_2026-12-25.md`
- **Linux Host Profile:** Ubuntu 26.04.1 LTS GUI (`gnome-shell`, active `wayland-0` + XWayland `X0`/`X1`), AMD Ryzen AI MAX+ 395 (`16C / 32T`), `61 GiB` usable Linux RAM (`~57 GiB` idle available; `~64 GiB` UMA assigned to Radeon 8060S Strix Halo iGPU), `8 GiB` swap, `1.7 TB` NVMe free, hardware RADV Vulkan `1.4.354` (`AMD Radeon 8060S Graphics (RADV STRIX_HALO)`, Mesa `26.2.4`, `VK_KHR_wayland_surface`/`VK_KHR_xcb_surface`/`VK_EXT_headless_surface`) + software `llvmpipe` (`LLVM 22.1.2`)
- **Execution Policy:** Disposable per-lane worktrees off target tip; real source fixes first; same-seed base-vs-head spec evidence; `build-carbon-libs.shs --check-versions` fail-closed pack discipline; Tracking v2 §9 + `check-bug-close-evidence.shs` (`2` distinct existing `_spec.spl` paths); single-writer `todo_db.sdn` consolidation (`todo_receipts_<lane>.json` in parallel lanes); independent exact-SHA Fable/Carbon diff review before every `--match-head-commit` merge.

---

## Wave & Lane Matrix

| Lane | Wave | Repo / Target | Scope | Primary Tracking / Branch Ref | Memory Tier | Status |
|---|---|---|---|---|---|---|
| `W0-A` | 0 | `simple` `release/1.0.0` | `/ui/*` JSON byte `Content-Length`, `/ui/resume` UTF-8 JSON reader, `check-text-len-unit-mix.shs` empty-segment & CRLF imports | PRs `#20664` (`b047448b57`), `#20675` (`064c5ff23a`), `a6b2a1e156` (`ui_web_auth_json_field_breaks_non_ascii_text_2026-12-25` closed) | Light | `done` |
| `W0-B` | 0 | `simple` `release/1.0.0` | Aqua `shape.css` validation fix + 3 UI bug records | PR `#20670` (`1c5ca7d4dc`; `theme_aqua_family_shape_css_validation_issues_2026_12_22` closed) | Light | `done` |
| `W0-C` | 0 | `simple` `release/1.0.0` | Web WM page connect proof, `simpleos_web_wm.md` 7 dead links, `wm.js` `Copied` guard, replan & server bug records | PRs `#20672` (`dadd523a1f`), `#20680` (`a497dee5e3`), `#20959` (`0ee06f3a6a`), `#21074` (`1e36575320`) | Light | `done` |
| `W0-D` | 0 | `simple` `release/1.0.0` | Shared WM server multi-connection multiplexing + HTTP/WS FD close | PR `#20987` (`540982c89d`; `shared_wm_server_answers_one_connection_at_a_time_2026-12-25` closed) | Light | `done` |
| `W0-E` | 0 | `simple` `release/1.0.0` | `backend_entry_web.spl` native build (`patch_wire`/`snapshot_wire` `E-OPTION-ARG`, `server.spl` `779 -> 321` module decoupling, pure-Simple `async_ws_mask_bytes`, 3.9 MB native binary E2E) | PR `#21009` (`39dbacb779`; `web_wm_entry_native_build_fails_2026-12-25` -> `verification`) | Medium | `done (P4 verify queued)` |
| `W0-F` | 0 | `simple` `release/1.0.0` | Strip `_SIMPLE_STACK_SET` in owned-process child spawns across Windows + POSIX/Linux/Darwin/group-broker | PRs `#20995` (`168adea8d7` / `8078b27dc7`; `windows_owned_process_child_inherits_stack_marker_2026-12-25` closed) & `#21094` (`605735b659`) | Light | `done` |
| `W0-G` | 0 | `simple` `release/1.0.0` | 4-theme WM structural adapter CSS + `wm_theme_quality_report` + `web_wm_modern_shell_spec.spl` reconciliation | PR `#21137` (`15a896dbfb`; `wm_page_shell_unstyled_under_package_sheet_2026-12-25` closed) | Light | `done` |
| `W0-H` | 0 | `simple` `release/1.0.0` | Hosted WM retained frame-timing samples + desktop/SimpleOS theme-switch kept-sheet drop | PRs `#21004` (`01ec75f881`), `#21076` (`484d656262`, port of `simple-os#337`) | Light | `done` |
| `W1-A` | 1 | 3 repos (**100% Linux execution**; old disk custody only) | Path A: push/copy 26 valid `work/*` branches from old `C:/dev/wt-*` disk (git/USB/SCP/NTFS) -> run Waves 2–3 on Linux Ubuntu GNOME + RADV Vulkan / `llvmpipe` (or Path B1 clean-room on Linux if owner approves) | `todo:1604` (`host_os=linux`, `backend=vulkan`, blocked only on branch custody / Path B1 approval) | Light | `blocked (custody only)` |
| `W1-B` | 1 | Out-of-band -> **100% Linux execution** (old disk custody only) | Path A: copy `handover-20261225` (71-commit bundle, WIP patches, score sheets, forward ports) & `C:/dev/keep` notes (keep `private/` out of git) -> run Wave 4 on Linux Ubuntu GNOME + RADV Vulkan / `llvmpipe` (or Path B1 clean-room on Linux if owner approves) | `todo:1605` (`host_os=linux`, `backend=vulkan`, blocked only on bundle custody / Path B1 approval) | Light | `blocked (custody only)` |
| `W1-C` | 1 | `simple` `release/1.0.0` (Linux + owner text decisions) | Non-screen owner decisions (`private/` publication, SimpleOS knobs + CUDA/oneAPI allowlist `2f3cfdb3d6a58`, Top-100 manifest, block-end release `5664bed61c3`) + Phase-4 Linux RC closure of `web_wm_entry_native_build_fails_2026-12-25` *(27/30 Fable re-audit unblocked in `W5-2a`)* | `todo:1606` (`common`, `stage=stage4`, blocked on decisions / Linux Phase-4 RC) | Light | `blocked` |
| `W1-D` | 1 | **Windows physical screen (ONLY true Windows item)** | User on-screen Windows theme & WM sign-off requiring a physical Windows monitor: 4-theme look (`liquid_light`, `liquid_dark` white switch knob `7b104ec79f8ce`, `glass_light`, `glass_dark`), fullscreen (`f11`/`page`) Windows host WM (non-blocking to Linux Waves 2–5) | `todo:1607` (`host_os=windows`, blocked on user Windows screen check) | Light | `blocked (Windows-only)` |
| `W1-L` | 1 | `simple` `release/1.0.0` (**Linux Ubuntu GUI + RADV Vulkan**) | **Path B0 — Runnable on Linux TODAY (zero Windows disk):** PR `#20577` unrun Step-1 specs (`simple_gui_liquid_theme_rendering_spec`, `draw_ir_v2_v3_pixel_parity_spec`, `draw_ir_web_renderer_event_ancestry_spec`, `electron_app_run_test.js`), live RADV Vulkan + GNOME Wayland/XWayland + Firefox `#21137` 4-theme WM verification, and in-tree `todo:1600` / `todo:1594` | `work/rel100-linux-b0-gui-vulkan-verify-20261226` | Light/Medium | **`ready on Linux today`** |
| `W2-1` | 2 | `simple` `release/1.0.0` | JS runtime cross-session clone isolation; run 12 failing specs on base + finish 171-spec head/base run + Fable review | `work/js-runtime-clone-isolation-20261224` (`b90283caa0c`) | Medium | `gated on W1-A (or B1-2)` |
| `W2-2` | 2 | `simple` `release/1.0.0` | Window restore, snap & drag faults; rebase over `#20672`/`#20987`/`#21137`, live Linux Firefox restore/peek/close check + Fable review | `work/wm-restore-faults-20261224` (`822124d909c`) | Light | `gated on W1-A (or B1-2)` |
| `W2-3` | 2 | `simple` `release/1.0.0` | Single owner thread per UI session; rebase `server.spl` onto `#20672` (`@allow`) + `#20987` + `#21009`, resolve `fb81df6cd34` `FIX FIRST`, run real TLS & native binary | `work/ui-session-single-owner-20261223` (`e321d344f8e`) | Medium | `gated on W1-A (or B1-2)` |
| `W2-4` | 2 | `simple` `release/1.0.0` | Keyed widget-ID UI changelog diff; audit `session.spl:821` `surfaces.update_tree` outline sync & replaced-root false `move` + 37-spec parity | `work/ui-changelog-keyed-diff-20261224` (`dbe6e514b5c`) | Light | `gated on W1-A (or B1-1)` |
| `W2-5` | 2 | `simple` `release/1.0.0` | JS plain-object keys & array methods; finish 103-spec sweep (triage 6 non-clean specs starting with `js_string_code_unit_engine_spec` 12/13) + final report | `work/js-plain-object-array-methods-20261223` (`a682bb91721`) | Medium | `gated on W1-A (or B1-2)` |
| `W2-6` | 2 | `simple-browser` `main` | Subresource pump empty-queue end; diff against `main` `00b7629` (already 4/4, 11/11, 8/8 green) on commit & parent; land only if live delta remains | `work/subresource-pump-end-20261225` (`76617a4537d`) | Light | `gated on W1-A (green on main)` |
| `W3-1` | 3 | `simple` + `simple-os` | Single web painter: mark incomplete frames across all 4 consumers (replace `pixels.len()` checks), drop `web_render_api.spl` dead code, fix `text_painter.spl` quoted font list, classify pixel deltas | `work/web-renderer-single-painter-20261223` (`5c1042c0fac` / `45c352508ff`) | Medium | `gated on W1-A (or B1-1)` |
| `W3-2` | 3 | `simple` `release/1.0.0` | CPU 2D text style step 1: fix 2 broken spec helper calls, confirm `draw_ir_adv.spl:3579` non-text style-copy leak fix, repair 1/5 failing mixed rect+text memory case | `work/cpu-2d-text-style-20261225` (`d381b771c19`) | Medium | `gated on W1-A (or B1-1)` |
| `W3-3` | 3 | `simple` `release/1.0.0` | DOM Mutation & Intersection Observers: verify all 4 blocker fixes and resolve Promise-mediated self-triggering callback hang (>2400 s) | `work/dom-mutation-intersection-observer-20261222` (`8a9da1a7fd9`) | Medium | `gated on W2-1` |
| `W3-4` | 3 | `simple-os` `main` | SimpleOS kernel release functions: reconcile with `main` `rt_free`, guard shared payload-1 enums, add `SIMPLEOS_HEAP_CHECK`, link-map proof, wide `rt_option_release_local`, fresh `rt_string_replace`, `>= 40` QEMU repaints `<= 110 MB` | `work/kernel-release-functions-20261224` (`acbdf090` / `7dcc4710` vs `473d20ef`) | Medium (QEMU) | `gated on W1-A (or B1-3)` |
| `W4-1` | 4 | `simple` `release/1.0.0` | Two-animation-engines merge: preserve release WAAPI script animations (`element.animate`, `document.timeline`) and theme multi-animation lists + CSS transitions across 7 `browser_engine`/`web` files | `work/rel100-theme-anim-merge-20261226` (from `W1-B` bundle or `B1-3`) | Medium | `gated on W1-B, W3-1` |
| `W4-2` | 4 | `simple` `release/1.0.0` | Caret prerequisite build & spec verification (**must land before `W4-3`**) | Caret `8e02bbcfa5a6a` -> clean release branch | Heavy (`~23–28 GiB`) | `gated on W1-B` |
| `W4-3` | 4 | `simple` `release/1.0.0` | Theme renderer core + 5 raster/placeholder/opacity/glass-shadow fixes as new commits on release tip (enforce `draw_ir_adv.spl` knockout & single-side clip rules; CPU + RADV Vulkan + Electron 42.5.0 parity) | `dc62f4e756155` + `357ecdd`/`1209599`/`5f9375a`/`026a442`/`dff7d1b` | Heavy (`~25–30 GiB`) | `gated on W4-1, W4-2, W3-2` |
| `W4-4` | 4 | `simple` `release/1.0.0` | Glass & clip atomic pair (never split; 21/21 clip examples, drop duplicate `knockout_post` free, keep `helpers/plain_colour_box.spl`) | `e3dbcb64c577f` + `e29187dcdb895` | Heavy (`~20–25 GiB`) | `gated on W4-3` |
| `W4-5` | 4 | `simple` `release/1.0.0` | Layout & next-round polish (70 Electron layout comparisons, fonts, colour tables `engine.spl`, light layers, radius, hover; `>= 90` `THEME_SCORE_SHEET` floor) | `bfd6d9b02ab0e`..`63d25cf76d61f` + `272fbe6`..`25a84db` | Heavy (`~20–25 GiB`) | `gated on W4-4` |
| `W4-6` | 4 | `simple` + `simple-os` | Desktop host WM (Linux Ubuntu GNOME GUI + RADV Vulkan + CPU-only; Windows on-screen `f11`/`page` & visual sign-off tracked separately in `W1-D`/`todo:1607`) + SimpleOS QEMU OVMF WM (<= 3 approved boots, forward port remaining 68/93 frozen changes) | `6bd25bf714e3b`..`a14ff3df00f0c` + `4f4efef7ebcb5` | **Extreme Solo (`~48 GiB`)** | `gated on W4-5, W3-4, W1-C` |
| `W5-1` | 5 | 3 repos | Drain post-fixes web backlog (`W3-Post` 13 branches) + Top-100 hash-manifested site corpus rendering/CSS/JS/DOM/memory qualification | `work/cpu-2d-font-plan-*` .. `work/wm-frame-pixels-*` | Medium/Heavy | `gated on W3, W4, W1-C` |
| `W5-2a` | 5 | `simple` `release/1.0.0` | **Path B0 — Runnable on Linux TODAY:** Complete independent Fable re-check of remaining 27/30 Opus-reviewed web/GUI PRs already on GitHub (`#18658`, `#18470`, `#18629` done) | `work/rel100-web-fable-reaudit-20261226` | Light | **`ready on Linux today`** |
| `W5-2b` | 5 | `simple` `release/1.0.0` | **Path B0 (post-P4 Linux):** Re-verify `backend_entry_web.spl` native build on admitted Linux Phase-4 self-hosted binary (`wt-rel100-bootstrap` or Phase-4 GH RC) to close `web_wm_entry_native_build_fails_2026-12-25` | `work/rel100-web-wm-p4-close-20261226` | Medium | `ready on Linux post-P4` |
| `W5-3` | 5 | `simple` `release/1.0.0` | Single-writer `todo_db.sdn` closure consolidation (`todo:1604`..`1607` + wave receipts), reseal, and final tracking gate verification | `work/rel100-web-theme-todo-close-20261226` | Light | `final wave` |
| `W6-1` | 6 | `simple` `release/1.0.0` | **Desktop Floating Studio Dock, Top-Right Status Icons & Running Widgets (`liquid_light` default):** `data-wm-taskbar-style="dock"` (`56px/44px/26px`, divider, patent-clean lift, glass tooltip, active dot) + `compact`/`icon-text` modes; `16x16` `currentColor` status SVGs + `tnum` clock; `.wm-desktop-widget` Background Tasks & System Telemetry across 4 configs (`doc/05_design/ui/desktop_dock_status_icons_and_widgets_carbon_2026-12-27.md`) | `work/rel100-taskbar-dock-and-desktop-widgets` | Light/Medium | **`ready on Linux today`** |
| `W6-2` | 6 | `simple` `release/1.0.0` | **Example-to-Showcase HTML/CSS/JS Unification & Deduplication (`liquid_light` default):** single-source `tools/theme-four-config/showcase_shell.js` (`compose.js` `fullCss()` + `html_css_wm_adapter.spl` + `motion_runtime.js` `simple-render` hydration) reused by `capture.js`, `theme_gallery_{widgets,css,run}.js`, live-bitmap checks, `bridge.js`/`bridge_envelopes.js`, and `tools/electron-shell/*` (zero HTML/CSS/JS rewrite) | `work/rel100-showcase-shell-example-reuse` (or co-landed with `W6-1`) | Light/Medium | **`ready on Linux today`** |
| `W7-1` | 7 | `simple` `release/1.0.0` (**macOS `aarch64` Metal + Linux Vulkan + CPU**) | **Pure-Simple Widget Controls & Data/Layout Example Apps on `cpu`/`vulkan`/`metal` (+ `cpu_simd`):** `nogc_async_mut` default family priority, chrome-free Pure-Simple apps (`examples/06_io/ui/pure_simple_examples/{shared_runner,shared_data_layout,widget_controls_app,widget_data_layout_app}.spl`), **zero `#wm-taskbar` & zero `.wm-top-menu-bar`**, 7 interactive states, 4 themes (`liquid_light` default), Golden Layering Law, SFNT AA, backend provenance (`doc/05_design/ui/pure_simple_widget_example_apps_carbon_2026-12-27.md`) | `work/rel100-pure-simple-widget-examples` | Light/Medium | **`ready on macOS & Linux today`** |
| `W7-2` | 7 | `simple` `release/1.0.0` (**macOS `aarch64` Metal + Linux Vulkan + CPU**) | **Unified All-Widgets Checker App (`all_widgets_check_app.spl`):** complete 43-`WidgetKind` schema coverage (42 pure app-canvas kinds across 4 tabs + optional in-app `Menubar`, 4 `LayoutKind`s, 7 interactive states) across `liquid_light` (default), `liquid_dark`, `aqua_light`, `aqua_dark` with **zero desktop taskbar/top-menu chrome** and `--capture-all-themes` contact sheets | `work/rel100-pure-simple-widget-examples` (co-landed with `W7-1`) | Light/Medium | `gated on W7-1` |
| `W7-3` | 7 | `simple` `release/1.0.0` (**macOS `aarch64` Metal + Linux Vulkan + CPU**) | **Cross-Backend Pixel Parity & Carbon 30-Point Verification across `cpu`/`cpu_simd`/`vulkan`/`metal`:** fail-closed `--strict-backend` provenance receipts (`requested_backend`, `resolved_backend`, `readback_source`, `device_identity`, `gpu_frame_complete`), `SIMPLE_ARRAY_FREE_QUARANTINE=1` readback release audit, pixel-delta matrix (`>= 99.2%` within `<= 2/255`), and `30/30` Carbon `>= 9.0/10` PNG sign-off | `work/rel100-pure-simple-widget-backend-parity` | Medium | `gated on W7-1, W7-2` |
| `W8-1` | 8 | `simple` `release/1.0.0` (**macOS `aarch64-apple-darwin` Native**) | **Pure-Simple macOS Host WM Core Shell & Metal/Winit Chrome (`liquid_light` default, Zero Electron):** `GuiRenderer` (`libspl_winit.dylib`, `GUI_SURFACE_APPKIT=4` CSD) + persistent `Engine2D` (`metal` via `libspl_metal.dylib`, `vulkan`, `cpu_simd`, `cpu`), top menu bar with top-left **Simple Prism** brand icon + top-right `16x16` monochrome vector status tray & `tnum` clock, configurable floating Studio Dock (`dock` default `56/44/26` pt \| `icon-text` \| `compact`, independent DHO spring lift, zero fish-eye wave), and desktop background Tasks & Telemetry widgets (`doc/05_design/ui/pure_simple_host_wm_macos_carbon_2026-12-27.md`) | `work/rel100-pure-simple-macos-host-wm-core` | Medium | **`gated on Wave 7 (W7-1..W7-3)`** |
| `W8-2` | 8 | `simple` `release/1.0.0` (**macOS `aarch64-apple-darwin` Native**) | **Managed Multi-Window Hosting of Wave 7 Example Apps & Studio Apps with Dock/Status-Icons/Desktop-Widgets:** `HostCompositor` + `MacosHostWmSession` (`nogc_async_mut`) hosting chrome-free Wave 7 widget apps (`controls_forms`, `data_collections_layout`, `workspace_overlays`, `all_widgets_checker`) alongside Studio apps (`simple_browser`, `cs` [Caret Studio], `ide`, `office`) inside opaque `0px`-blur `--app-content-well` viewports | `work/rel100-pure-simple-macos-host-wm-apps` | Medium | `gated on W8-1, Wave 7` |
| `W8-3` | 8 | `simple` `release/1.0.0` (**macOS `aarch64-apple-darwin` Native**) | **Host WM Performance, Retina HiDPI `@2x` Scaling & Carbon 30-Point Verification on `aarch64-apple-darwin`:** native physical `@2x` Retina `Engine2D` backing surfaces + synchronized logical pointer hit-testing, `< 16.0 ms` full composite, `< 4.0 ms` `stage_blit_rect` dirty-rect drag (`0 ms` lag), `LiquidBlurCache` `< 0.5 ms` hit, and Pure-Simple `30/30` Carbon `>= 9.0/10` audit (zero Electron) | `work/rel100-pure-simple-macos-host-wm-verify` | Medium | `gated on W8-1, W8-2, Wave 7` |
| `W9-SOSIX` | 9 (A–D) | `simple` `release/1.0.0` + `simple-os` `main` | **Zero-Diff Host & SimpleOS WM Unification via Performance-Oriented SOSIX:** `0` separate host WM source files (`host_compositor_core.spl`, `hosted_entry.spl`, `wm_desktop_live.spl` mock core, `simple_gui_hosted_wm.spl` retired into single `Compositor` + `DesktopShell`), 100% OS differences behind `os.sosix.*` (`SosixBufferRef` zero-copy GPU/SHM handoff, `SosixDisplayPresentFence` async pipelining, `DirtyRegion` `< 4 ms` drag p99), PR `#21539` 2-layer compliance, and `wm-single-codebase-guard.shs` (`doc/03_plan/ui/host_and_simpleos_wm_sosix_zero_diff_unification_plan_2026-12-27.md`) | `work/rel100-carbon-wm-sosix-unify-plan` -> Waves A–D | Medium | **`active (Wave A in rel100-real-host-wm)`** |

---

## Linux vs. Windows Responsibility Matrix & Path A / Path B Decision Tree

### Why Items 1 (`todo:1604`) & 2 (`todo:1605`) Do NOT Require Windows Execution

| Item / Lane | Build, Test & GUI/Vulkan Execution Host | Why Windows Was Mentioned | True Windows Runtime Required? |
|---|---|---|---|
| **Item 1 — `todo:1604` (`W1-A` -> Waves 2–3)** | **100% Linux** (Ubuntu 26.04.1 LTS GNOME `wayland-0`/XWayland + RADV Vulkan `AMD Radeon 8060S` + `llvmpipe` + Firefox) | **Git branch custody only:** 26 `work/*` branches in `C:/dev/wt-*` were committed locally and never pushed to GitHub | **NO** (file/git transfer only, or Path B1 clean-room on Linux) |
| **Item 2 — `todo:1605` (`W1-B` -> Wave 4)** | **100% Linux** (Ubuntu 26.04.1 LTS GNOME `wayland-0`/XWayland + RADV Vulkan `AMD Radeon 8060S` + `llvmpipe` + CPU-only + QEMU) | **Bundle custody only:** `handover-20261225` (71-commit git bundle + WIP patches) sits on the old disk | **NO** (file copy only, or Path B1 clean-room on Linux) |
| **`W1-L` & `W5-2a` (Path B0)** | **100% Linux** | None — all commits and PRs are already on `origin/release/1.0.0` / GitHub | **NO — runnable on Linux TODAY** |
| **Item 3 — `todo:1606` (`W1-C` & `W5-2b`)** | **100% Linux** + owner text decisions | None — waits on owner policy answers and Linux Phase-4 self-hosted binary (`wt-rel100-bootstrap` / GH RC) | **NO** |
| **Item 4 — `todo:1607` (`W1-D`)** | **Windows physical display (user)** | Actual human visual check of 4 themes + fullscreen `f11`/`page` Windows host WM on a Windows monitor | **YES — ONLY Windows-only item** (does not block Linux Waves 2–5) |

### Two Linux-First Execution Paths

1. **Path A — One-Time Custody Transfer -> 100% Linux Execution *(Recommended whenever the old disk/PC is reachable)*:**
   - **Step A1 (One-time file/git transfer, zero Windows builds):** Push the 26 valid `work/*` branches (`git push`) or copy git bundles + `handover-20261225` off the old disk via git remote, USB drive, SCP/SMB, or a read-only Linux NTFS mount (keeping `handover-20261225/private` and corpus archives out of git).
   - **Step A2 (100% Linux execution):** Execute Waves 2–4 (`W2-*`, `W3-*`, `W4-*`) and `W3-Post` entirely on this Linux Ubuntu GNOME + RADV Vulkan host under the `61 GiB` RAM guardrails, preserving ~97 existing commits (including the 722-file renderer/caret/glass/layout stack).

2. **Path B — Pure Linux-Only Execution *(Zero Windows disk / zero Windows host access)*:**
   - **Path B0 — Start Immediately on Linux TODAY *(Zero Windows disk, zero rewrite risk)*:**
     1. **`W5-2a`:** Run independent Fable re-checks on the remaining 27/30 older Opus-reviewed web/GUI PRs on GitHub.
     2. **`W1-L`:** Run PR `#20577` unexecuted Step-1 final-head suites (`test/03_system/app/ui/feature/simple_gui_liquid_theme_rendering_spec.spl`, `test/02_integration/ui/draw_ir_v2_v3_pixel_parity_spec.spl`, `test/03_system/app/ui.browser/feature/draw_ir_web_renderer_event_ancestry_spec.spl`, `test/01_unit/app/ui.electron/electron_app_run_test.js`), live RADV Vulkan + GNOME Wayland/XWayland checks (`test/01_unit/lib/gc_async_mut/gpu/engine2d/backend_vulkan_device_glass_blur_spec.spl`, `scripts/check/check-gui-vulkan-window.shs`, `scripts/check/check-linux-hosted-wm-live-window-evidence.shs`, `test/03_system/gui/linux_hosted_wm_live_window_spec.spl`), live Firefox + native `backend_entry_web` (`#21009`) 4-theme WM verification after `#21137`, and in-tree open items `todo:1600` (`browser_engine/net/tls.spl:312` SAN-only match) and `todo:1594` (`ui.web/ui_session.spl` WS session admission).
     3. **`W5-2b`:** As soon as `wt-rel100-bootstrap` or a Linux Phase-4 GH RC finishes, compile `src/app/ui/backend_entry_web.spl` natively to close `web_wm_entry_native_build_fails_2026-12-25`.
   - **Path B1 — Owner-Approved Clean-Room Linux Re-Implementation *(ONLY if old disk is permanently lost/unreachable AND owner explicitly authorizes)*:**
     - **Scope warning:** Unpushed artifacts span 26 branches + 71 theme/renderer commits (~722 files in Step 3). Do not rewrite blindly while Path A custody transfer remains possible.
     - **Prioritized Linux clean-room sequence if authorized:**
       1. *Tier B1-1 (Localized in-tree fixes, ~1–2 days):* `src/lib/nogc_sync_mut/ui/session.spl:821` keyed changelog outline/root-move fix -> 4-consumer incomplete-frame painter guard + `web_render_api.spl` / `text_painter.spl` fixes -> `src/lib/gc_async_mut/gpu/engine2d/draw_ir_adv.spl:3579` non-text style-copy leak fix + mixed rect/text memory spec.
       2. *Tier B1-2 (Session, observer & WM isolation, ~3–5 days):* Cross-session JS runtime clone isolation -> DOM `MutationObserver`/`IntersectionObserver` 4-blocker hardening -> single-owner UI session thread (`server.spl` + `nogc_sync_mut/ui/**`) -> Simple WM restore/drag/arrange/switcher.
       3. *Tier B1-3 (Renderer, Glass & Host/SimpleOS WM parity, multi-week):* Unified WAAPI + CSS multi-animation/transition engine -> Caret -> CPU + RADV Vulkan renderer parity -> Glass backdrop/shadow knockout + clip ownership -> Linux GNOME/RADV Vulkan/CPU host WM -> SimpleOS kernel heap release functions & QEMU OVMF WM (`<= 110 MB`, `>= 40` repaints).

---

## Wave Details & Serialization Traps

### Wave 1 — Custody vs. Linux Execution (`todo:1604`..`1605`), Non-Screen Decisions (`todo:1606`), Windows Screen Check (`todo:1607`) & Immediate Linux Lane (`W1-L`)
- **`todo:1604` (`W1-A`, `host_os=linux`, `backend=vulkan`):** 100% Linux Ubuntu 26.04.1 LTS GNOME + RADV Vulkan (`AMD Radeon 8060S`) + `llvmpipe` execution; blocked solely on one-time git branch custody transfer of the 26 valid `work/*` branches from `C:/dev/wt-*` (Path A), or explicit owner Path B1 clean-room authorization. **Do not land** `work/ui-option-nil-readers-20261224` (no defect) or `work/ui-changelog-adapter-bugs-20261224` (superseded by `W2-4`).
- **`todo:1605` (`W1-B`, `host_os=linux`, `backend=vulkan`):** 100% Linux Ubuntu 26.04.1 LTS GNOME + RADV Vulkan (`AMD Radeon 8060S`) + `llvmpipe` execution; blocked solely on one-time out-of-band custody copy of `handover-20261225` and `C:/dev/keep` notes to Linux NVMe outside git (Path A), or explicit owner Path B1 clean-room authorization. **Do not land** the 7 excluded theme SHAs (`0a590e063100c`, `e95255979bc8a`, `265533d6df455`, `99348d8388581`, `cdef7e448a783`, `afdd5dbac67d5`, `fd18b1c575881`), and hold `d9d43e81c16cc` / `008ddd4bd2d4b` until their own examples pass.
- **`todo:1606` (`W1-C`, `common`, `stage=stage4`):** Non-screen owner sign-off items: (1) `private/` folder publication method; (2) SimpleOS pointer/clock/release-click/partial-redraw + 16 CUDA/oneAPI `designed_c_only_allowlist` (`2f3cfdb3d6a58`); (3) Top-100 corpus site list and native block-end release experiment (`5664bed61c3`); plus Linux Phase-4 RC closure of `web_wm_entry_native_build_fails_2026-12-25` (`W5-2b`). Note: the 27/30 Opus PR Fable re-audit (`W5-2a`) is unblocked on Linux immediately under Path B0.
- **`todo:1607` (`W1-D`, `host_os=windows`, user on-screen check):** The **only** Windows-only item — physical Windows display checks performed by the user: Step 2 4-theme visual look + `liquid_dark` white switch knob `7b104ec79f8ce` (any edits restricted to `tools/theme-four-config/tokens.js` and `defaults.tpl.css` followed by generator pipeline + native snapshot regen + `verify_snapshots.js`), interactive/fullscreen `f11`/`page` Windows host WM verification, and real-screen Windows theme/GUI presentation sign-off.

### Waves 2–3 — Post-Fixes Backlog Queue (`W3-Post`, drained in `W5-1`)
Once `W2-1`..`W2-6` and `W3-1`..`W3-4` land, drain the 13 dependent handover branches in dependency order:
1. **CPU 2D text follow-ups (after `W3-2` & `W4-3`):** `work/cpu-2d-font-plan-20261224` (`14a02cc7bed`) -> `work/cpu-2d-glyph-patch-20261224` (`0cc7f3ae93f`).
2. **Browser session & DOM identity (after `W2-1`):** `work/browser-user-scroll-20261224` (`21ca3fba872` + `simple-browser` `7b78d3a`) -> `work/dom-moved-element-identity-20261223` (`b2be58f035c`, resolving `browser_session_runtime.spl` conflicts).
3. **Browser paint, images & corpus (after `W3-1` & `W4-3`):** `work/browser-image-budget-20261224` (`0602eeac8c0`) -> `work/browser-render-defects-20261222` (`3b273a0d867`, drop duplicate isolation/image commits) -> `work/web-paint-affine-20261223` (`4903efd4457` / `95d1653edc7`, drop `#20550` animation duplicates) -> `work/corpus-capture-hardening-20261224` (`b4b785c4fab`).
4. **WM desktop features & frame memory (after `W2-2`):** `work/wm-arrange-module-20261224` (`8811cacfaa5`) -> `work/wm-arrange-wiring-20261224` (`d1610b90a9c` / `7c8c14c6bb2`) -> `work/wm-switcher-20261224` (`ac76ca7b1ea`) -> `work/wm-frame-memory-20261224` (`7bd910176eb`) -> `simple-os` `work/wm-frame-pixels-20261224` (`3f596bfe124`, check if `simple-os` `main` already covers `desktop/shell.spl`).
5. **Tooling & owner-gated experiment:** `work/carbon-selftest-fixture-20261224` (`8d18036480e`); `work/block-end-release-experiment-20261224` (`5664bed61c3`, hold until `todo:1606` decision).

### Wave 4 — Mandatory Merge Invariants (`W4-1`..`W4-4`)
- **Two-animation-engines merge (`W4-1`):** Keep both release WAAPI script animations and theme CSS transitions / multi-animation lists across `style/animation.spl`, `simple_web_html_layout_renderer.spl`, `simple_web_html_layout_renderer_compose_support.spl`, `browser_session_runtime.spl`, `browser_session.spl`, `script/layout_readback.spl`, and `style_block_parse.spl`. Target table skips both script and transition entries; end-event keys remain distinct; `animation_layout_required` covers `__simple_waapi_` entries; script animations apply after CSS animations in list order.
- **Painter & clip traps (`W4-3`, `W4-4`):**
  1. In `src/lib/gc_async_mut/gpu/engine2d/draw_ir_adv.spl`, restore `eng.draw_image(kx, ky, kw, kh, engine2d_draw_ir_shadow_knockout_pixels(` (git's clean merge silently drops `eng.draw_image(...)` for `val shaped = ...`).
  2. Clip helpers and all clip callers must come from the same side to prevent picture double-free or leak.
  3. Land `e3dbcb64c577f` (glass) and `e29187dcdb895` (clip) strictly together, remove glass's duplicate `knockout_post` free, keep glass's `helpers/plain_colour_box.spl`, and never introduce a parameter named `skip` (rejected by the Rust seed parser).

---

## Carbon Library Pack Touch Map & Version Gate Discipline

Current baseline versions in `config/build/carbon_lib_packs.sdn` (`schema: "simple.carbon-lib-packs/v1"` at `636ff8bbbd`):

| Pack | Current Semver / ABI | Root | Touched Files & Lanes | Pack DAG Blast Radius |
|---|---|---|---|---|
| `simple_common` | `3.53.0` (`3.53`) | `src/lib/common` | `ui/{patch_wire,snapshot_wire,web_render_api}.spl`, `ui/generated/*_theme_snapshot.spl`, `color/css.spl`, `gpu/engine2d/**`, `render_scene/**`, `js/**` (`W0-B`, `W0-E`, `W3-1`, `W4-3`..`W4-5`) | **Root of all 15 other packs** (`nogc_*`, `gc_*`, `compiler_*`). Public `iface_digest` change requires semver/ABI bump and triggers full `REBUILD_AND_RELINK`; private body-only edit keeps `iface_digest` (`RELINK_ONLY`). |
| `simple_nogc_sync_mut` | `1.173.0` (`1.173`) | `src/lib/nogc_sync_mut` | `ui/session.spl`, UI surface/tree changelog & single-owner session modules, `js/**` (`W2-3`, `W2-4`) | Depended on by `compiler_front` -> `compiler_hir` -> `compiler_mir` -> `compiler_codegen`/`compiler_interp` -> `compiler_driver`. Bump semver/ABI on any exported signature/struct change. |
| `simple_gc_async_mut` | `3.56.0` (`3.56`) | `src/lib/gc_async_mut` | `gpu/browser_engine/**` (`animation.spl`, `simple_web_html_layout_renderer*.spl`, `style_block_parse.spl`, `script/layout_readback.spl`, `text_painter.spl`, `net/tls.spl`), `gpu/engine2d/draw_ir_{adv,box_effects}.spl`, `web/browser_session*.spl`, `js/**`, `gpu/browser_js_host.spl` (`W1-L`, `W2-1`, `W2-5`, `W3-1`..`W3-3`, `W4-1`..`W4-5`, `W5-1`) | **Leaf library pack** (no `compiler_*` dependency). Public interface edits still require `simple_gc_async_mut` semver + `abi_minor` bump, without invalidating `compiler_*` packs. |
| *(Secondary mirrors)* | `simple_gc_sync_mut` `1.23.0`, `simple_nogc_async_mut` `1.145.0` | `src/lib/gc_sync_mut`, `src/lib/nogc_async_mut` | `gc_sync_mut/{web,js}/**`, `nogc_async_mut/js/**` if touched by `W2-1` / `W2-5` / `W3-3` | Leaf (`simple_gc_sync_mut`) or `simple_nogc_sync_mut` + `compiler_*` (`simple_nogc_async_mut`). |
| *(Outside pack roots)* | N/A | `src/app/**`, `src/lib/js/**`, `src/os/**`, `src/runtime/**` | `src/app/ui.web/**`, `src/app/ui/**`, `src/app/wm_compare/**`, `src/os/**`, `src/runtime/**` (`W0-A`, `W0-C`, `W0-D`, `W0-F`, `W0-G`, `W0-H`, `W1-L`, `W2-2`, `W3-4`, `W4-6`) | Zero `carbon_lib_packs.sdn` bump unless a `src/lib/<pack_root>/**` public surface also changes. |

### Mandatory Pack Check & Moving-`release/1.0.0` Reseal Procedure

`scripts/build/build-carbon-libs.shs --check-versions` fails closed (PR `#20593`). Every lane touching `src/lib/**` or `src/compiler/**` must:

1. Run `sh scripts/build/build-carbon-libs.shs --plan --base origin/release/1.0.0` to classify each pack (`UP_TO_DATE`, `RELINK_ONLY`, or `VERSION_BUMP_REQUIRED`).
2. **Moving-`release/1.0.0` reseal trap:** `config/build/carbon_lib_packs.sdn` conflicts on nearly every `origin/release/1.0.0` advance. On rebase/merge, **always take `origin/release/1.0.0`'s `carbon_lib_packs.sdn` table first**, increment only the lane's `VERSION_BUMP_REQUIRED` pack(s) (`+1` `abi_minor` and minor `semver`, or `+1` `abi_major` on breaking removal), delete the superseded `config/build/carbon_lib_packs.xxh3_*.csm` sidecar, and reseal:
   ```sh
   rm -f config/build/carbon_lib_packs.xxh3_*.csm
   sh scripts/check/reseal-sdn-crc32.shs config/build/carbon_lib_packs.sdn
   sh scripts/check/check-sdn-crc32-sealed.shs --range origin/release/1.0.0..HEAD
   sh scripts/build/build-carbon-libs.shs --check-versions --base origin/release/1.0.0
   ```

---

## Linux Host Resource & Concurrency Caps (`61 GiB` Usable RAM Guardrails)

On the Ryzen AI MAX+ 395 (`16C / 32T`), `~64 GiB` of physical RAM is carved out to the Radeon 8060S iGPU, leaving **`61 GiB` usable Linux RAM (`~57 GiB` available idle) and `8 GiB` swap**. Uncapped parallel builds or `/dev/shm` writes will trigger kernel OOM. Every `simple`, `cargo`, `rustc`, `clang`, `lld`, and `qemu` invocation must run inside a bounded cgroup scope with `TMPDIR` on NVMe (`1.7 TB` free, never `/dev/shm`):

| Workload Tier | Typical Lanes | Max Parallelism | Preflight `MemAvailable` Floor | Mandatory `systemd-run --user --scope` Cap |
|---|---|---|---|---|
| **Tier 1 — Light** | Docs, CSS/JS, tracking shards, single interpreted specs (`W0-*`, `W1-*`, `W2-2`, `W2-4`, `W2-6`, `W5-2a`, `W5-3`) | `4–6` worktrees | `>= 16 GiB` | `-p MemoryMax=6G -p MemorySwapMax=0 timeout 1200` |
| **Tier 2 — Medium** | `103–171` spec sweeps, tip Rust seed build, `backend_entry_web` 321-module native build (`~3.9 GB`), live Vulkan/WM probes, SimpleOS QEMU (`W1-L`, `W2-1`, `W2-3`, `W2-5`, `W3-1`..`W3-4`, `W5-2b`) | `2–3` jobs (0 if Tier 4 active; `<= 1` alongside one Tier 3 build) | `>= 25 GiB` | `-p MemoryMax=12G -p MemorySwapMax=0 timeout 2700` |
| **Tier 3 — Heavy Native** | `W4-2` Caret (`>22.8 GB`), `W4-3` Theme Renderer (`~25 GB`), `W4-4` Glass/Raster (`>16 GB`), `W4-5` Layout (`~20–25 GB`) | **`1` recommended** alongside `<= 2` Tier 1 lanes; **`2` absolute max** only with `0` other jobs running | `>= 36 GiB` (for 1) / `>= 52 GiB` (for 2) | `-p MemoryMax=32G -p MemorySwapMax=2G timeout 5400` (`--threads=8`) |
| **Tier 4 — Extreme Solo** | `W4-6` full desktop host WM native build (`~48 GB` peak; Windows needed 48 GB cap / 72 GB free) or any Stage 3/4 compiler build | **Strictly `1` SOLO** (quiesce all other worktrees, MCP test daemons, and background runners) | `>= 54 GiB` | `-p MemoryMax=52G -p MemorySwapMax=4G timeout 7200` (`--threads=8`, reuse warm `W4-3`/`W4-5` object cache) |

Hardware Vulkan note: unlike the old host (`llvmpipe` only), this Linux host has a live RADV Vulkan device (Radeon 8060S), so `W1-L`, `W4-3`, and `W4-6` must record **both** `llvmpipe` determinism and real RADV hardware Vulkan execution receipts (plus CPU-only mode for Step 5).

---

## Mandatory Acceptance, Closure & Landing Gates

### 1. Pre-Push Blocking Gate Suite (All 18 `push_blocking=true` Gates in `config/check/must_check_gates.sdn`)
Every PR across Waves 1–5 must pass `sh scripts/check/check-push-must-pass.shs` covering all 18 blocking push gates:
1. `push-stage2-parent-runtime-inheritance` (`check-stage2-parent-runtime-inheritance.shs`)
2. `push-stage2-parent-runtime-launcher` (`check-stage2-parent-runtime-launcher.shs`)
3. `push-conflict-tree` (`check-no-conflict-tree-push.shs {range}`)
4. `push-tree-size` (`check-tree-size-push.shs --push-tip {range}`)
5. `push-conflict-markers` (`check-no-conflict-markers-push.shs {range}`)
6. `push-sdn-seal-presence` (`check-sdn-crc32-sealed.shs --no-selftest --presence`)
7. `push-sdn-row-shape` (`check-sdn-row-shape.shs --range`)
8. `push-no-monomorphization` (`check-no-monomorphization.shs --rev`)
9. `push-lib-common-no-os-import` (`check-lib-common-no-os-import.shs --rev`)
10. `push-runtime-api-regression` (`check-runtime-api-regression-push.shs --scan-only {range}`)
11. `push-private-import-baseline` (`check-private-import-baseline.shs`)
12. `push-bug-close-evidence` (`check-bug-close-evidence.shs {range}`)
13. `push-text-encoding` (`check-text-encoding-push.shs {range}`)
14. `push-primitive-api-added` (`check-primitive-api-added.shs --changed {range}`)
15. `push-nil-outside-unsafe-added` (`check-nil-outside-unsafe-added.shs --changed {range}`)
16. `push-continuity-proven-setters` (`check-continuity-proven-setters.shs --changed {range}`)
17. `push-text-len-unit-mix` (`check-text-len-unit-mix.shs --changed {range}`)
18. `push-frozen-migrated-sources` (`check-frozen-migrated-sources.shs --range {range}`)

Plus local UI/stdlib ratchets before opening a PR:
- `sh scripts/build/build-carbon-libs.shs --check-versions --base origin/release/1.0.0`
- `sh scripts/check/check-render-single-owner.shs` (enforces no duplicate CSS color parser or `source-over` blend outside `common/color/css.spl` and `common/gpu/engine2d/scalar_oracle.spl`)
- `sh scripts/check/check-nil-option-reader-mix.shs --rev HEAD --base origin/release/1.0.0`
- `sh scripts/check/check-package-sibling-import-ratchet.shs --rev HEAD --base origin/release/1.0.0`
- `sh scripts/audit/direct-env-runtime-guard.shs --working` and `sh scripts/audit/compiler-sync-io-audit.shs --check`
- `test "$(find doc/06_spec -name '*_spec.spl' | wc -l)" -eq 0`

### 2. Tracking v2 §9 Bug Closure & Single-Writer `todo_db.sdn` Gates
- **Bug closure:** Move a bug to `closed` only after real source fixes and passing execution receipts: `bug_classification` (`confidence=reviewed`, `root_owner_ref`, `review_ref`), `bug_acceptance`, `bug_acceptance_receipts` (`result=pass`, `executed_count > 0`, `source_sha`, `artifact_digest`, accurate `environment_id`), `bug_disposition=fixed`, and `close_evidence reproducer=<p1>_spec.spl prevention=<p2>_spec.spl` in `bug_investigation_logs` naming `2` distinct existing repo-relative `_spec.spl` files.
- **Verification commands:**
  ```sh
  sh scripts/check/bug-db-shard.shs check
  sh scripts/check/check-bug-status-consistency.shs
  sh scripts/check/check-bug-records-not-truncated.shs origin/release/1.0.0 HEAD
  sh scripts/check/check-bug-close-evidence.shs origin/release/1.0.0..HEAD
  sh scripts/check/check-sdn-crc32-sealed.shs --range origin/release/1.0.0..HEAD
  sh scripts/check/check-tracking-doc-registration.shs
  ```
- **Single-writer TODO rule:** Parallel lanes emit `todo_receipts_<lane>.json` only; `doc/08_tracking/todo/todo_db.sdn` is edited and resealed exclusively in dedicated single-writer tracking commits (`W1` registration / `W5-3` closure), verified with `check-todo-db-ids.shs`, `check-tracking-db-unique-ids.shs`, `check-open-bug-todos.shs`, and `check-todo-seal-sidecar-count.shs --rev HEAD` (strictly `1` `.xxh3_*.csm` sidecar).

### 3. Test Evidence & Independent Exact-SHA Review Protocol
- Compare base and head using the **same** tip seed binary; for compiled native spec binaries, parse `Results:` summary lines rather than exit code `0` alone.
- Run an independent Fable/Carbon diff review on the **exact** PR head SHA (`gh pr diff <n>`): zero `P0`/`P1` findings, no regressions, no weakened auth/origin/rate-limit/gate checks, and `wm.js` restricted to raw event forwarding and animation.
- No draft PRs, no force-push, no `--no-verify`, and never merge red checks. Land on the owning repo tip with `--match-head-commit <sha>`, then delete the remote branch and disposable worktree.

---

## Wave 6 — Desktop Floating Dock, Status Icons, Running Widgets & Single-Source Showcase Shell Reuse (`W6-1`, `W6-2`)

- **Design Authority:** `doc/05_design/ui/desktop_dock_status_icons_and_widgets_carbon_2026-12-27.md` (normative rubrics: `doc/07_guide/ui/gui_guide.md` §7 + `doc/07_guide/ui/icon_guide.md` §7).
- **Canonical Default Theme Invariant:** **`liquid_light`** (*Crystal Daylight*) is the system-wide default whenever no theme is explicitly specified (`config/themes/theme.sdn:1`, `src/lib/nogc_sync_mut/ui/theme_package.spl:97`, `tools/theme-four-config/showcase_shell.js:12`, `tools/electron-shell/simple_ide_gui_app.js:133`).

### Lane `W6-1` — Desktop Floating Studio Dock, Top-Right Vector Status Icons & Running Widgets

- **Scope:**
  1. **Default Bigger Floating Studio Dock & Configurable Modes:** Set `data-wm-taskbar-style="dock"` as the default root attribute (`56px` `.wm-taskbar-item` / `44px` squircle `.wm-taskbar-icon` [`r=10px` `liquid_*`, `r=8px` `glass_*`] / `26px` foreground vector glyph, `1px x 32px` hairline pinned/running divider, patent-clean independent `-4px` / `-3px` hover lift with **zero** neighbor fish-eye wave, floating glass hover tooltip pill, centered active pill / running dot, `--ui-taskbar-reserved-height: 88px`), plus runtime-switchable `compact` (`42px / 32px / 20px`) and `icon-text` (`44px / 28px / 18px` horizontal pill) modes and concrete `px` CSS custom properties (`--ui-taskbar-item-size`, `--ui-taskbar-icon-size`, `--ui-taskbar-glyph-size`).
  2. **Top-Right System Status Icons:** Replace plain-text `.wm-top-menu-right` items with `16x16` monochrome `currentColor` integer-snapped vector SVGs (`status_activity` live dot + tabular count, `status_wifi`, `status_battery`, `status_control_center`, `status_notifications`) and a concise `tabular-nums` clock (`09:41`), preserving `>= 28px` hit targets, `data-menu-action`, and `aria-label` accessibility (`aria-label="Battery 96%"`, etc.).
  3. **Desktop Background Running Widgets:** Upgrade `.wm-desktop-widgets` / `.wm-desktop-widget` (`--ui-desktop-widget-top: 60px` in `liquid_*`, `56px` in `glass_*`, `z-index: 12` below `.wm-window`) to live **Background Tasks** and **System Telemetry** glass cards obeying `gui_guide.md` single-pass peripheral blur, WCAG AAA/AA contrast (`>= 7.0:1` primary, `>= 4.5:1` secondary, `>= 3.0:1` borders), `transparency=off` solid fallback, and `reduced-motion` rules across `liquid_light` (default), `liquid_dark`, `glass_light`, and `glass_dark`.
- **File Ownership (`W6-1`):**
  - Four-config sources & generated CSS/glyphs: `tools/theme-four-config/{tokens.js,defaults.tpl.css,glyphs.js,chrome_model.js}`, `config/themes/theme.sdn`, `config/themes/{liquid_light,liquid_dark,glass_light,glass_dark}/base.css`, `config/themes/families/{liquid,glass}/widgets/defaults.css`, `config/themes/families/{liquid,glass}/shape.css`, `config/themes/raw/{liquid_glass,glass}/DESIGN.md`, `config/themes/app_glyphs.sdn`.
  - Simple Web WM & theme defaults: `src/app/ui.web/{html.spl,html_css.spl,html_css_wm_adapter.spl,html_modern_preview.spl,wm.js,taskbar_shell.spl,wm_bridge.spl}`, `src/lib/nogc_sync_mut/ui/theme_package.spl`.
  - Generated Simple snapshots & mirrors: `src/lib/common/ui/generated/{liquid_light,liquid_dark,glass_light,glass_dark}_theme_snapshot.spl`, `src/lib/common/ui/generated/theme_app_glyphs.spl`, `src/lib/common/ui/glass/{tokens,theme}.spl`.
  - Specs: `test/01_unit/app/ui/web_wm_modern_shell_spec.spl`, `test/01_unit/app/ui/web_theme_css_authority_spec.spl`, `test/01_unit/lib/common/ui/theme_package_spec.spl`.
- **Carbon Pack Blast Radius:**
  - **`simple_common`: `RELINK_ONLY`** — Regenerating private constant bodies in `src/lib/common/ui/generated/*_theme_snapshot.spl`, `theme_app_glyphs.spl`, and `src/lib/common/ui/glass/{tokens,theme}.spl` without modifying `ThemeDesktopChrome` or any exported function signature keeps `simple_common`'s `iface_digest` unchanged (`0` `config/build/carbon_lib_packs.sdn` semver/ABI bump, `0` rebuild of downstream `compiler_*` packs).
  - **`simple_nogc_sync_mut`: `RELINK_ONLY`** — Body-only `"liquid_light"` fallback update in `src/lib/nogc_sync_mut/ui/theme_package.spl` preserves `iface_digest`.
  - **Outside pack roots (`0` pack impact):** `src/app/ui.web/**`, `tools/theme-four-config/**`, `config/themes/**`, `test/**`.
- **Dependencies & Resource Tier:**
  - Builds directly on landed `W0-G` (`#21137`) and `W0-E` (`#21009`); **zero** dependency on `W1-A`/`W1-B` old-disk custody.
  - Coordinate `wm.js` hunks cleanly with `W2-2` (`work/wm-restore-faults-20261224`) and preserve `W1-D` (`todo:1607`) generator-only edit discipline (`tokens.js` / `defaults.tpl.css` -> `gen_*.js` -> snapshot regen).
  - Workload Tier: **Tier 1 / Tier 2 (`Light/Medium`)** — run Simple checks/specs under `systemd-run --user --scope -p MemoryMax=12G -p MemorySwapMax=0 timeout 2700`.
- **Verification Commands (`W6-1`):**
  ```sh
  node tools/theme-four-config/gen_base.js --check
  node tools/theme-four-config/gen_widgets.js --check
  node tools/theme-four-config/gen_design.js --check
  node tools/theme-four-config/glyphs.js --check
  node tools/theme-four-config/sync_static_tokens.js --check
  node tools/theme-four-config/contrast.js --min
  node tools/theme-four-config/verify_snapshots.js
  bin/simple check src/app/ui.web src/lib/common/ui src/lib/nogc_sync_mut/ui
  SIMPLE_LIB=src bin/simple test test/01_unit/lib/common/ui/theme_package_spec.spl --mode=interpreter
  SIMPLE_LIB=src bin/simple test test/01_unit/app/ui/web_theme_css_authority_spec.spl --mode=interpreter
  SIMPLE_LIB=src bin/simple test test/01_unit/app/ui/web_wm_modern_shell_spec.spl --mode=interpreter
  sh scripts/build/build-carbon-libs.shs --plan --base origin/release/1.0.0
  sh scripts/build/build-carbon-libs.shs --check-versions --base origin/release/1.0.0
  sh scripts/audit/direct-env-runtime-guard.shs --working
  sh scripts/check/check-push-must-pass.shs
  ```

### Lane `W6-2` — Example-to-Showcase HTML/CSS/JS Unification & Deduplication ("Reuse, Do Not Rewrite")

- **Scope (Closing Carbon Divergences `D1`–`D8` in `desktop_dock_status_icons_and_widgets_carbon_2026-12-27.md` §6.2):**
  1. **Single Reusable Showcase Shell (`tools/theme-four-config/showcase_shell.js`):** Establish `renderShowcaseDocument()` and `renderExampleInDesktopShell()` (`DEFAULT_THEME = "liquid_light"`, `data-wm-taskbar-style="dock"`) backed directly by `compose.js` `fullCss()` (`@font-face` `Nunito`/`Noto Sans Mono` + `html_css.spl` & `html_css_wm_adapter.spl` structural adapter + four-config package CSS) and `src/app/ui.electron/motion_runtime.js` with automatic post-font `window.dispatchEvent(new Event("simple-render"))` hydration so `.simple-tab-pill`, `.simple-scroll-fade`, `.simple-toast-timer`, and `data-ui-*` mirrors activate identically in both the Theme Showcase and every example.
  2. **Eliminate Gallery & Live-Bitmap Rewrites (`D1`, `D2`, `D4`, `D5`, `D6`):** Extend `tools/theme-four-config/compose.js` `adapterCss()` to include `src/app/ui.web/html_css_wm_adapter.spl`; route `tools/electron-live-bitmap/theme_gallery_widgets.js` (`pageHtml`), `theme_gallery_css.js`, and `theme_gallery_run.js` through `showcase_shell.renderExampleInDesktopShell` + `compose.fullCss` (dropping ~290 KB legacy fallback CSS contamination on the four configs and adding `glass_light` to the default theme list); delete duplicate regex `adapterCss()`/`packageCss()` implementations in `theme_beauty_check.js`, `theme_button_variant_check.js`, and `theme_four_config_state_check.js`.
  3. **Electron Bridge & Shell Alignment (`D7`, `D8`):** Add `'taskbar-style'` (plus `'battery-percent'`, `'clock-format'`) to `ROOT_ATTR_NAMES` in `src/app/ui.electron/bridge_envelopes.js`; unify `src/app/ui.electron/bridge.js` `.wm-titlebar` markup and optional `--showcase-shell` single-SDN wrapping with `showcase_shell.js`; replace remaining `"fluid_dark"` default theme fallbacks in `tools/electron-shell/simple_ide_gui_shell.html` (`lines 2, 901, 951`) and `simple_ide_gui_app.js` (`line 490`) with `"liquid_light"`.
- **File Ownership (`W6-2`):**
  - Shared shell & CSS composer: `tools/theme-four-config/{showcase_shell.js,compose.js,capture.js}`, `assets/icons/simple_app_logo.svg`.
  - Electron gallery & live-bitmap checks: `tools/electron-live-bitmap/{theme_gallery_css.js,theme_gallery_widgets.js,theme_gallery_run.js,theme_beauty_check.js,theme_button_variant_check.js,theme_four_config_state_check.js}`.
  - Electron runtime & shell apps: `src/app/ui.electron/{bridge.js,bridge_envelopes.js}`, `tools/electron-shell/{simple_ide_gui_app.js,simple_ide_gui_shell.html}`.
  - Unit tests: `test/01_unit/app/ui.electron/electron_app_run_test.js` (and showcase-shell parity assertions).
- **Carbon Pack Blast Radius:**
  - **`UP_TO_DATE` across all 16 Carbon packs** (or **`simple_common` `RELINK_ONLY`** when co-landed on the `W6-1` branch) — all `W6-2` files live under `tools/**`, `src/app/ui.electron/**`, `assets/**`, and `test/**`, completely outside `src/lib/<pack_root>/**` and `src/compiler/**` (`0` `carbon_lib_packs.sdn` version bump).
- **Dependencies & Resource Tier:**
  - Depends on (or co-lands directly with) `W6-1` (`showcase_shell.js` renders `W6-1`'s `56/44/26px` Dock, `16x16` status SVGs, and Background Tasks / System Telemetry widgets). Independent of `W1-A`/`W1-B`.
  - Workload Tier: **Tier 1 (`Light`)** — `-p MemoryMax=6G -p MemorySwapMax=0 timeout 1200`.
- **Verification Commands (`W6-2`):**
  ```sh
  node -c tools/theme-four-config/showcase_shell.js
  node -c tools/theme-four-config/compose.js
  node -c tools/theme-four-config/capture.js
  node -c tools/electron-live-bitmap/theme_gallery_css.js
  node -c tools/electron-live-bitmap/theme_gallery_widgets.js
  node -c tools/electron-live-bitmap/theme_gallery_run.js
  node -c src/app/ui.electron/bridge.js
  node -c src/app/ui.electron/bridge_envelopes.js
  node test/01_unit/app/ui.electron/electron_app_run_test.js
  sh scripts/build/build-carbon-libs.shs --check-versions --base origin/release/1.0.0
  sh scripts/check/check-push-must-pass.shs
  ```
  *(Plus headless/offscreen Linux Carbon 20+10 PNG audit on `capture.js scene` and `theme_gallery_run.js` outputs verifying identical `Nunito`/`Noto Sans Mono` fonts, active `window.__simpleMotion` `.simple-tab-pill`, `liquid_light` default theme, and `>= 9.0/10` on all 30 rubric items.)*

---

## Wave 7 — Pure-Simple Multi-Backend Widget Example Apps & 43-`WidgetKind` Carbon Verification (`W7-1`, `W7-2`, `W7-3`)

- **Design Authority:** `doc/05_design/ui/pure_simple_widget_example_apps_carbon_2026-12-27.md` (normative rubrics: `doc/07_guide/ui/gui_guide.md` §7 + `doc/07_guide/ui/icon_guide.md` §7).
- **Architectural Invariants:**
  1. **100% Pure-Simple Multi-Backend Rendering (`0` Electron / `0` Tauri):** Every app executes on Pure-Simple `Engine2D` across `cpu`/`software`, `cpu_simd` (ARM64 NEON / x86_64 AVX2), `vulkan`, and `metal` (`build/sffi/libspl_metal.dylib` on `aarch64-apple-darwin`) with `GuiRenderer` (`build/sffi/libspl_winit.<ext>`) for optional native window display and deterministic headless PNG + provenance SDN export.
  2. **Strict Desktop-Chrome Exclusion Law:** Standalone Wave 7 widget apps MUST exclude desktop bottom taskbar/dock (`#wm-taskbar`) and top desktop system menu bar (`.wm-top-menu-bar`) so every capture focuses strictly on theme controls, layout containers, and in-window widgets — and mounts cleanly inside Wave 8 Host WM windows with zero nested docks or duplicate system bars.
  3. **`nogc_async_mut` Default Family Priority & `liquid_light` Default Theme:** Application/session orchestration, analytical DHO spring clocks, 7-state controllers, and frame-arena lifecycles live in `src/lib/nogc_async_mut/ui/`, defaulting unconditionally to **`liquid_light`** (*Crystal Daylight*) whenever `--theme` is omitted.

### Lane `W7-1` — Pure-Simple Widget Controls & Data/Layout Example Apps on `cpu` / `vulkan` / `metal` (+ `cpu_simd`)

- **Scope:**
  1. **`nogc_async_mut` Shared Widget Runtime & Theme Painter:** Implement `WidgetAppSession`, `widget_theme_painter.spl`, and `WidgetBackendProvenanceReceipt` (`requested_backend`, `resolved_backend`, `readback_source`, `device_identity`, `gpu_frame_complete`, `simd_native_row_hits`, `frame_checksum`) in `src/lib/nogc_async_mut/ui/`, fixing `studio_chrome_v2.spl:149` fallback to `"liquid_light"`.
  2. **Three Chrome-Free Domain Example Apps (`16 + 14 + 13 = 43` `WidgetKind`s across all 4 `LayoutKind`s):**
     - `examples/06_io/ui/pure_widgets/controls_forms_app.spl` (`W7-1a` — 16 kinds: `Heading`, `Text`, `Label`, `Divider`, `Button` variants, `Input`, `Textfield`, `Textarea`, `SearchBar`, `Checkbox`, `RadioButton`, `Switch`, `Dropdown`, `SegmentedControl`, `SelectionPill`, `StatusChip`).
     - `examples/06_io/ui/pure_widgets/data_collections_layout_app.spl` (`W7-1b` — 14 kinds: `Panel`, `Card`, `List`, `Table`, `Tree`, `Treenode`, `Progress`, `Image`, `Scroll`, `Tabs`, `NavigationBar`, `TabBar`, `Menubar` [in-app only], `Statusbar`).
     - `examples/06_io/ui/pure_widgets/workspace_overlays_app.spl` (`W7-1c` — 13 kinds: `GlassTitleBar`, `Sidebar`, `CommandBar`, `WorkspaceTabs`, `UtilityRail`, `Inspector`, `EmptyState`, `CommandPalette`, `Dialog`, `SheetModal`, `ContextMenu`, `Toast`, `Tooltip`) over opaque `0px`-blur `--app-content-well`.
- **File Ownership (`W7-1`):**
  - `examples/06_io/ui/pure_simple_examples/{shared_runner.spl,shared_data_layout.spl,widget_controls_app.spl,widget_data_layout_app.spl}` (using `std.nogc_async_mut.io.*` default family priority)
  - `src/lib/common/ui/studio_chrome_v2.spl` (optional body-only `"liquid_light"` default fallback)
  - `test/01_unit/app/ui/pure_simple_examples_spec.spl`
- **Carbon Pack Blast Radius:**
  - **`UP_TO_DATE` across all 16 packs** when examples live under `examples/06_io/ui/pure_simple_examples/**` (or **`simple_common` `RELINK_ONLY`** if `studio_chrome_v2.spl` body fallback is updated; **`simple_nogc_async_mut` `+0.1.0`/`+1` `abi_minor`** only if new public modules are promoted into `src/lib/nogc_async_mut/ui/`).
- **Dependencies & Resource Tier:**
  - Independent of `W1-A`/`W1-B` old-disk custody; runnable immediately on macOS (`aarch64-apple-darwin`) and Linux.
  - Workload Tier: **Tier 1 / Tier 2 (`Light/Medium`)**.

### Lane `W7-2` — Unified All-Widgets Checker App (`liquid_light` Default & Zero Desktop Taskbar/Top-Menu Chrome)

- **Scope:**
  1. **Unified All-Widgets x 7-State Checker (`examples/06_io/ui/pure_simple_examples/all_widgets_check_app.spl`):** Single Pure-Simple interactive & headless checker covering all `WidgetKind` variants (42 pure app-canvas kinds across 4 switchable tabs — `Controls`, `Data & Lists`, `Navigation & Panels`, `Overlays & States` — plus in-app `Menubar` schema parity while excluding desktop `.wm-top-menu-bar`), all **4 `LayoutKind` containers** (`Vbox`, `Hbox`, `Grid`, `Fixed`), and all **7 interactive states** (`rest`, `hover`, `pressed`, `focused`, `checked`, `disabled`, `error`) across **`liquid_light` (default)**, `liquid_dark` (crisp `#FFFFFF` switch knob), `aqua_light`, and `aqua_dark`, with `has_wm_taskbar: false` and `has_wm_top_menu_bar: false`.
  2. **Legacy Metal Showcase Reconciliation:** Repair or delegate `examples/06_io/ui/widget_showcase_metal_gui.spl` (`5x7` bitmap fallback and broken `run_wm_client()` `build_frame(state)` arity mismatch) to the shared SFNT AA widget pipeline.
- **File Ownership (`W7-2`):**
  - `examples/06_io/ui/pure_simple_examples/all_widgets_check_app.spl`, `examples/06_io/ui/widget_showcase_metal_gui.spl`
  - `test/01_unit/app/ui/pure_simple_examples_spec.spl`
- **Carbon Pack Blast Radius:**
  - **`UP_TO_DATE`** across all 16 packs (when layered over `W7-1`, as `examples/**` and `test/**` sit outside `src/lib/<pack_root>/**`).
- **Dependencies & Resource Tier:**
  - Depends on `W7-1`. Workload Tier: **Tier 1 / Tier 2 (`Light/Medium`)**.

### Lane `W7-3` — Cross-Backend Pixel Parity & Carbon 30-Point Verification Across `cpu` / `cpu_simd` / `vulkan` / `metal`

- **Scope:**
  1. **Fail-Closed Multi-Backend Parity & Quarantine Audit:** Verify `all_widgets_check_app.spl --headless --strict-backend --capture-all-themes` across `cpu`/`software`, `cpu_simd` (`simd_native_row_hits > 0`), `vulkan` (`device_identity != 0`), and `metal` (`gpu_frame_complete == true`, `read_pixels_gpu_only()`), enforcing `>= 99.95%` (`cpu` vs `cpu_simd`) and `>= 99.20%` (`cpu` vs `vulkan`/`metal` within `<= 2/255`) pixel agreement and extending `engine2d_readback_pixels_are_callers` (`src/lib/gc_async_mut/gpu/engine2d/backend.spl:25`) after `SIMPLE_ARRAY_FREE_QUARANTINE=1` proof.
  2. **Carbon (`Model: "pro"`) 30/30 PNG Audit:** Direct `read_file` visual inspection of every rendered 4-theme x 4-backend contact sheet scoring `>= 9.0/10` and `>= macOS` on all 20 GUI + 10 Icon criteria (`0` P0/P1 defects, WCAG AAA `>= 7.0:1` primary / `>= 4.5:1` secondary / `>= 3.0:1` borders).
- **File Ownership (`W7-3`):**
  - `src/lib/gc_async_mut/gpu/engine2d/backend.spl` (body-only quarantine-verified caller-owned readback predicate update)
  - `test/02_integration/ui/pure_widget_backend_parity_spec.spl`, `doc/06_spec/image/03_system/app/ui/feature/pure_widget_examples/*.png`
- **Carbon Pack Blast Radius:**
  - **`simple_gc_async_mut`: `RELINK_ONLY`** (body-only predicate update in `backend.spl` preserves `iface_digest`; leaf pack with `0` `compiler_*` blast radius).
- **Verification Commands (`W7-1`..`W7-3`):**
  ```sh
  bin/simple check src/lib/common/ui src/lib/nogc_sync_mut/ui src/lib/nogc_async_mut examples/06_io/ui/pure_simple_examples
  SIMPLE_LIB=src bin/simple test test/01_unit/app/ui/pure_simple_examples_spec.spl --mode=interpreter
  SIMPLE_LIB=src bin/simple test test/02_integration/ui/pure_widget_backend_parity_spec.spl --mode=interpreter
  for backend in cpu cpu_simd vulkan metal; do
    bin/simple run examples/06_io/ui/pure_simple_examples/all_widgets_check_app.spl \
      --headless --strict-backend --backend="$backend" \
      --capture-all-themes="build/ui_audit/wave7_widgets/${backend}"
  done
  sh scripts/audit/direct-env-runtime-guard.shs --working
  sh scripts/build/build-carbon-libs.shs --check-versions --base origin/release/1.0.0
  sh scripts/check/check-push-must-pass.shs
  ```

---

## Wave 8 — Pure-Simple macOS (`aarch64-apple-darwin`) Native Host WM & Multi-Window Hosting (`W8-1`, `W8-2`, `W8-3`)

- **Design Authority:** `doc/05_design/ui/pure_simple_host_wm_macos_carbon_2026-12-27.md` (normative rubrics: `doc/07_guide/ui/gui_guide.md` §7 + `doc/07_guide/ui/icon_guide.md` §7).
- **Mandatory Upstream Dependency:** **Wave 8 explicitly depends on Wave 7 (`W7-1`, `W7-2`, `W7-3`)** — Wave 8 reuses Wave 7's chrome-free Pure-Simple widget apps (`examples/06_io/ui/pure_simple_examples/{widget_controls_app,widget_data_layout_app,all_widgets_check_app}.spl`) as managed client windows, reuses `shared_runner.spl` / `shared_data_layout.spl` primitives for Studio app controls/popovers, and builds on `W7-3`'s verified `metal` / `vulkan` / `cpu_simd` / `cpu` `Engine2D` parity and quarantine-safe readback contract.
- **Zero-Electron Host Rule:** Executes 100% natively on `aarch64-apple-darwin` via `GuiRenderer` (`build/sffi/libspl_winit.dylib`, AppKit CSD) + `Engine2D` (`build/sffi/libspl_metal.dylib` default, plus `vulkan`, `cpu_simd` ARM64 NEON, and `cpu`/`software`) — **zero Electron, zero Tauri, zero Chromium**.

### Lane `W8-1` — Pure-Simple macOS Host WM Core Shell & Metal/Winit Chrome

- **Scope:**
  1. **Native Metal/Winit Session & `liquid_light` Default (`nogc_async_mut`):** Create `MacosHostWmSession` (`src/lib/nogc_async_mut/wm/macos_host_wm_session.spl`) and upgrade `src/app/liquid_showcase/wm_desktop_live.spl` from hardcoded `"software"` / `"liquid_dark"` to persistent `Engine2D` (`--backend=auto|metal|vulkan|cpu_simd|cpu`, defaulting to `metal` on `aarch64-apple-darwin` with `gpu_frame_complete == true` + SDN provenance receipts) and **`liquid_light`** default theme.
  2. **Executive Top Menu Bar, Configurable Floating Dock & Desktop Running Widgets:**
     - Top `32` pt menu bar with top-left **Simple Prism** vector brand icon (`draw_studio_brand_prism`, replacing `"iceman"`), active app menu items, and top-right **6-item `16x16` monochrome integer-snapped vector status tray** (`status_activity` live dot + `tnum` count, `status_wifi`, `status_battery`, `status_control_center` popover, `status_notifications`, concise `tnum` clock `09:41`).
     - Bigger Mac-like runtime-configurable Floating Studio Dock (`dock` default `56/44/26` pt \| `icon-text` `44/28/18` pt \| `compact` `42/32/20` pt, `1 x 32` pt pinned/running hairline divider, independent closed-form DHO `spring.spl` vertical lift `-4` pt / `-3` pt, frosted glass tooltip, centered active/minimized dots, **zero** parabolic fish-eye wave).
     - Live desktop background running widgets (`Background Tasks` & `System Telemetry` single-pass `LiquidBlurCache` glass cards at `top = 60` pt `liquid_*` / `56` pt `aqua_*`, `right = 18` pt, `z = 12` below windows).
- **File Ownership (`W8-1`):**
  - `src/lib/nogc_async_mut/wm/{macos_host_wm_session.spl,host_wm_chrome.spl,host_wm_provenance.spl}`
  - `src/lib/nogc_sync_mut/ui/studio_icon_renderer.spl` (Simple Prism brand icon + `16x16` integer-snapped `status_*` vector recipes)
  - `src/app/liquid_showcase/wm_desktop_live.spl`
- **Carbon Pack Blast Radius:**
  - **`simple_nogc_async_mut` & `simple_nogc_sync_mut`: `VERSION_BUMP_REQUIRED` (`+0.1.0` semver / `+1` `abi_minor`)** if new `pub fn` symbols (`draw_studio_brand_prism`, `draw_studio_status_icon`, `MacosHostWmSession`) are exported; reseal `config/build/carbon_lib_packs.sdn` via `reseal-sdn-crc32.shs` (`simple_common` remains untouched `UP_TO_DATE`).
- **Dependencies & Resource Tier:**
  - **Gated on Wave 7 (`W7-1`..`W7-3`)** (and aligned with `W6-1` metrics). Workload Tier: **Tier 2 (`Medium`)** on `aarch64-apple-darwin`.

### Lane `W8-2` — Managed Multi-Window Hosting of Wave 7 Example Apps & Studio Apps with Dock / Status-Icons / Desktop-Widgets

- **Scope:**
  1. **Unified `HostCompositor` Client Surface Hosting:** Connect `HostCompositor.taskbar_model()` z-order, focus, minimize/maximize/restore, 8-edge resize, and keyboard/UTF-8 text routing to live `HostWmClientSurface` windows with `100%` opaque `0px`-blur `--app-content-well` interiors and focused vs. unfocused monochrome-capsule hierarchy (`─ □ ×`, `8px` gap).
  2. **Wave 7 Widget Apps + Core Studio Suite (`11` Launchable Apps):** Host all 3 chrome-free Wave 7 widget apps (`widget_controls_app`, `widget_data_layout_app`, `all_widgets_check_app`) alongside interactive Pure-Simple Studio surfaces for **`simple_browser`** (`src/app/browser`), **`cs`** (Caret Studio, `src/app/llm_caret`), **`ide`** (`src/app/ide`), and **`office`** (`src/app/office` Word/Sheets/Slides), plus `terminal`, `files` (Studio File Vault), `system_monitor`, and `settings`.
- **File Ownership (`W8-2`):**
  - `src/lib/nogc_async_mut/wm/host_wm_client_adapters.spl`, `src/app/liquid_showcase/wm_desktop_live.spl`, `src/app/wm_showcase/session.spl`
  - `test/02_integration/ui/macos_host_wm_multiwindow_hosting_spec.spl`
- **Carbon Pack Blast Radius:**
  - Co-bumped with `W8-1` (`simple_nogc_async_mut`) or `RELINK_ONLY` when keeping public signatures frozen; `src/app/**` changes have `0` pack impact.
- **Dependencies & Resource Tier:**
  - **Gated on `W8-1` and Wave 7 (`W7-1`..`W7-3`)**. Workload Tier: **Tier 2 (`Medium`)**.

### Lane `W8-3` — Host WM Performance, Retina HiDPI Scaling & Carbon 30-Point Verification on `aarch64-apple-darwin`

- **Scope:**
  1. **Native Retina (`@2x`) Physical Backing & Synchronized Pointer Scaling:** Allocate `Engine2D` (`metal` / `vulkan` / `cpu_simd` / `cpu`) surfaces at physical Retina dimensions (`phys_w = round(logical_w * scale_factor)`) for razor-sharp 1:1 `present_staged` SFNT typography and `1` pt (`2` px `@2x`) keylines, handling live `GUI_EVT_SCALE_CHANGED` and windowed <-> fullscreen transitions while routing pointer hit-testing in logical points (`<= 0.5` pt error).
  2. **Latency, Residency & Carbon 30/30 Qualification (Zero Electron):** Verify `< 16.0 ms` full desktop composite (`>= 60 FPS`), `< 4.0 ms` `stage_blit_rect` dirty-rect window drag (`0 ms` lag), `< 0.5 ms` `LiquidBlurCache` hit (`>= 95%`), `< 450 ms` hydrated startup, steady-state RSS over `>= 600` frames (`SIMPLE_ARRAY_FREE_QUARANTINE=1`), and direct `read_file` Carbon (`Model: "pro"`) `30 / 30` `>= 9.0/10` (`>= macOS`) sign-off across all 4 themes and 3 dock modes.
- **File Ownership (`W8-3`):**
  - `src/lib/nogc_async_mut/wm/macos_host_wm_session.spl`, `src/app/liquid_showcase/wm_desktop_live.spl`
  - `test/03_system/gui/macos_host_wm_pure_simple_spec.spl`, `doc/06_spec/image/03_system/app/ui/feature/macos_host_wm/*.png`
- **Verification Commands (`W8-1`..`W8-3` on `aarch64-apple-darwin`):**
  ```sh
  sh scripts/build/build_spl_winit.shs
  sh scripts/build/build_spl_metal.shs
  sh scripts/gui/macos-gui-run.shs --self-test
  bin/simple check src/lib/common/ui src/lib/nogc_sync_mut/ui src/lib/nogc_async_mut/wm src/app/liquid_showcase
  for backend in metal vulkan cpu_simd cpu; do
    for theme in liquid_light liquid_dark aqua_light aqua_dark; do
      bin/simple run src/app/liquid_showcase/wm_desktop_live.spl \
        --headless --strict-backend --backend="$backend" --theme="$theme" \
        --scale=2.0 --open-apps=ide,simple_browser,cs,office,w7_all_checker \
        --capture="build/ui_audit/wave8_host_wm/wm_${backend}_${theme}.png"
    done
  done
  SIMPLE_GUI_RUN_SKIP_NUDGE=1 sh scripts/gui/macos-gui-run.shs \
    src/app/liquid_showcase/wm_desktop_live.spl \
    --self-test-events --backend=metal --theme=liquid_light \
    --capture="build/ui_audit/wave8_host_wm/wm_live_macos_metal_liquid_light.png"
  SIMPLE_LIB=src bin/simple test test/02_integration/ui/macos_host_wm_multiwindow_hosting_spec.spl --mode=interpreter
  SIMPLE_LIB=src bin/simple test test/03_system/gui/macos_host_wm_pure_simple_spec.spl --mode=interpreter
  sh scripts/audit/direct-env-runtime-guard.shs --working
  sh scripts/build/build-carbon-libs.shs --check-versions --base origin/release/1.0.0
  sh scripts/check/check-push-must-pass.shs
  ```

---

## Wave 9 (Waves A–D) — Zero-Diff Host & SimpleOS WM Unification via Performance-Oriented SOSIX (`W9-SOSIX`)

- **Canonical Plan Authority:** `doc/03_plan/ui/host_and_simpleos_wm_sosix_zero_diff_unification_plan_2026-12-27.md` (strictly aligned with PR `#21539` `doc/04_architecture/ui/simple_web_to_simple_2d_layering_2026-12-27.md`).
- **Architectural Supersession & Convergence:** Converges Host WM (macOS/Linux/Windows) and SimpleOS WM (`x86_64`/`arm64`/`riscv64`) onto **one single zero-diff WM codebase** (`src/os/compositor/compositor.spl` + `src/os/desktop/shell.spl`, at most 2–4 optional `WmPlatformVariation` policy fields hydrated from `SosixHostConfigurationSnapshot`). Retires `host_compositor_core.spl` (`4,479` LOC), `hosted_entry.spl` (`2,494` LOC), `wm_desktop_live.spl` mock core (`2,774` LOC), and `simple_gui_hosted_wm.spl` (`405` LOC) behind zero-copy `os.sosix.*` (`SosixBufferRef`, `SosixDisplaySurfaceState`, `SosixDisplayPresentFence`, `SosixInputStreamState`, `SosixProcessLaunchPlanV1`), enforced fail-closed by `scripts/audit/wm-single-codebase-guard.shs`.
