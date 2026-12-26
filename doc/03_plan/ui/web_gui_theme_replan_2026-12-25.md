# Replan of the web/GUI and four-theme handovers, 2026-12-25 (updated 2026-12-26)

Covers `doc/03_plan/ui/web_gui_handover_2026-12-25.md` and `doc/08_tracking/handover/theme_four_config_handover_2026-12-25.md` on the
Linux `x86_64` host (Ubuntu 26.04.1 LTS GNOME Shell Wayland/XWayland, AMD Ryzen AI MAX+ 395, 61 GiB usable RAM, RADV Vulkan 1.4.354
on AMD Radeon 8060S + `llvmpipe`), checked against `origin/release/1.0.0` through `2026-12-26`.
The handovers stay the reference for each lane's commit details; `doc/03_plan/ui/web_gui_theme_carbon_plan_2026-12-26.md` is the
companion Carbon wave/lane execution plan.

## Do items 1 (`todo:1604`) and 2 (`todo:1605`) need Windows? No — only file custody is on the old disk

Items 1 and 2 **do not require Windows to build, run, or GUI/Vulkan-verify**. 100% of Waves 2–4 compilation, browser checks, GNOME
Wayland/XWayland desktop WM checks, software `llvmpipe`, and hardware RADV Vulkan (`AMD Radeon 8060S`) verification runs on this Linux
host. Windows appeared in items 1 and 2 solely because the 26 valid `work/*` branches (`C:/dev/wt-*`) and the 71-commit
`handover-20261225` bundle were never pushed before switching hosts. Only `todo:1607` (user visual sign-off on a physical Windows
monitor) actually requires Windows:

- **Path A (Recommended if the old disk/PC is reachable, even read-only):** Copy/push once via `git push`, `git bundle`, USB, SCP/SMB,
  or a read-only Linux NTFS mount (keeping `handover-20261225/private` and corpus archives out of git), then run 100% of Waves 2–4 on
  Linux (`todo:1604`, `todo:1605`).
- **Path B0 (Runnable on Linux TODAY, zero Windows disk needed):** Execute `W5-2a` (Fable re-audit of the remaining 27/30 Opus web/GUI
  PRs on GitHub), `W1-L` (unrun PR `#20577` Step-1 theme/parity/ancestry/Electron specs, live RADV Vulkan + GNOME Wayland/XWayland window
  checks, live Firefox 4-theme `#21137` WM verification, and in-tree `todo:1600` / `todo:1594`), and `W5-2b` (post-P4 Linux native build
  closure of `web_wm_entry_native_build_fails_2026-12-25`).
- **Path B1 (Clean-room Linux re-implementation — ONLY if the old disk is permanently unavailable and the owner explicitly approves):**
  Re-implement on Linux in three prioritized tiers (`Tier B1-1` localized `session.spl`/painter/`draw_ir_adv.spl` fixes -> `Tier B1-2`
  JS session isolation, DOM observers, single-owner UI session, WM restore/arrange -> `Tier B1-3` unified WAAPI+CSS animation, Caret,
  CPU+RADV Vulkan renderer, Glass, Linux/SimpleOS WM). Do not rewrite blindly from prose without owner Path B1 approval.
- **Only genuinely Windows-only check (`todo:1607`, non-blocking to Linux Waves 2–5):** User on-screen Windows visual sign-off of the 4
  themes (`liquid_light`, `liquid_dark` white switch knob `7b104ec79f8ce`, `glass_light`, `glass_dark`) and fullscreen (`f11`/`page`)
  Windows desktop host WM.

## Done on `release/1.0.0` (2026-12-25 to 2026-12-26)

| Point | Merged PR / SHA & Result |
|---|---|
| `/ui/*` JSON `Content-Length` counts characters | Merged in **#20664** (`b047448b57`). Follow-up `/ui/resume` non-ASCII UTF-8 corruption (`ui_web_auth_json_field_breaks_non_ascii_text_2026-12-25`, filed in #20670) fixed and closed at `a6b2a1e156`. |
| `css_liquid_theme_e2e_spec` red (4 issues in `aqua/shape.css`) | Merged in **#20670** (`1c5ca7d4dc`); `theme_aqua_family_shape_css_validation_issues_2026_12_22` closed. |
| Web WM page connection, guide links, clipboard status | Merged in **#20672** (`dadd523a1f`: public `run_web_with_access_store`, single-WS connect proof); 7 dead links in `simpleos_web_wm.md` fixed in **#20959** (`0ee06f3a6a`); `wm.js` `Copied` notice gated on `writeText` success in **#21074** (`1e36575320`). |
| `check-text-len-unit-mix.shs` empty-segment and CRLF imports | Merged in **#20675** (`064c5ff23a`). Empty cache file after failed `git show` kept intentionally. |
| Replan & shared-server / native-build fault records | Merged in **#20680** (`a497dee5e3`). |
| Shared WM server single-connection bottleneck & FD leak (`shared_wm_server_answers_one_connection_at_a_time_2026-12-25`) | Merged and closed in **#20987** (`540982c89d`). `_wm_serve_loop` multiplexes `accept_timeout` with active `UiWsConnection` sockets (`io_tcp_probe_peer`) and closes finished HTTP/WS descriptors (`ui_web_shared_wm_multiconn_spec` 5/5). |
| Native build of `backend_entry_web.spl` (`web_wm_entry_native_build_fails_2026-12-25`) | Merged in **#21009** (`39dbacb779`). Fixed `E-OPTION-ARG` in `patch_wire.spl` and `snapshot_wire.spl`, decoupled `server.spl` from `os.compositor.*` (`779 -> 321` modules, removing ~245 GPU/CUDA/kernel externs), and replaced `rt_ws_mask_bytes` with pure-Simple XOR masking in `async_ws.spl`. Builds a 3.9 MB native binary in 6.4 s (live E2E PASS); status is `verification` pending a published Phase-4 self-hosted Linux compiler RC. |
| Owned-process child inherits `_SIMPLE_STACK_SET` (`windows_owned_process_child_inherits_stack_marker_2026-12-25`) | Fixed and closed on Windows in **#20995** (`168adea8d7` / `8078b27dc7`), plus POSIX/Linux/Darwin parity merged in **#21094** (`605735b659`: strips `_SIMPLE_STACK_SET` across sync bounded, async V2/V3, pinned `fexecve`, Darwin `posix_spawn`, and Linux group broker; 4/4 + 17/17 C selfchecks PASS). |
| Four-theme WM shell surfaces unstyled (`wm_page_shell_unstyled_under_package_sheet_2026-12-25`) | Merged and closed in **#21137** (`15a896dbfb`): structural adapter layout/token CSS (`src/app/ui.web/html_css_wm_adapter.spl`) covering all 615 legacy-only WM classes with theme package variables only (0 hardcoded paint literals), hardened `wm_theme_quality_report` package-sheet parser, and `web_wm_modern_shell_spec.spl` + `web_theme_css_authority_spec.spl` reconciliation (8/8 specs, 45/45 PASS). |
| Hosted WM timing & SimpleOS theme-switch heap prerequisites | Merged in **#21004** (`01ec75f881`, retained WM frame-timing extraction) and **#21076** (`484d656262`, drop kept style sheets on theme change, port of `simple-os#337`). |
| `simple-browser` `subresource-pump-end` | Green on `simple-browser` `main` `00b7629` (`browser_shell_page_interaction` 4/4, `browser_navigation_bookmark` 11/11, `browser_subresource_pump` 8/8). Diff `76617a4537d` against `main` once pushed before landing or retiring it. |

## Ready on Linux right now (Path B0 — no Windows disk required)

1. **Fable re-audit (`W5-2a`):** Audit the remaining 27/30 older Opus-reviewed web/GUI PRs already merged on GitHub (`#18658`, `#18470`,
   `#18629` cleared).
2. **Step-1 & live Linux GUI/Vulkan verification (`W1-L`):** Run the four unrun PR `#20577` final-head suites
   (`simple_gui_liquid_theme_rendering_spec.spl`, `draw_ir_v2_v3_pixel_parity_spec.spl`,
   `draw_ir_web_renderer_event_ancestry_spec.spl`, `electron_app_run_test.js`), RADV Vulkan + GNOME Wayland/XWayland window checks
   (`backend_vulkan_device_glass_blur_spec.spl`, `check-gui-vulkan-window.shs`, `linux_hosted_wm_live_window_spec.spl`), live Firefox +
   native `backend_entry_web` (`#21009`) 4-theme `#21137` WM verification, and in-tree items `todo:1600` / `todo:1594`.
3. **Post-Phase-4 Linux closure (`W5-2b` / `todo:1606`):** Compile `src/app/ui/backend_entry_web.spl` with the admitted Linux Phase-4
   self-hosted compiler (`wt-rel100-bootstrap` or published Phase-4 GH RC) to close `web_wm_entry_native_build_fails_2026-12-25`.
4. **Waves 2–4 unlock:** Choose **Path A** (one-time branch/bundle transfer from old disk -> 100% Linux execution) or owner-approved
   **Path B1** (clean-room Linux re-implementation) per `doc/03_plan/ui/web_gui_theme_carbon_plan_2026-12-26.md`.

## Order once Waves 2–4 start on Linux (Path A or Path B1)

1. **Web (Waves 2–3):** session isolation (`b90283caa0c`), window restore (`822124d909c`), single web painter (`5c1042c0fac` /
   `45c352508ff`), UI single owner (`e321d344f8e`), UI keyed changelog (`dbe6e514b5c`), JS object/array methods (`a682bb91721`), DOM
   observers (`8a9da1a7fd9`), CPU 2D text (`d381b771c19`), SimpleOS release functions, then the post-fixes queue.
2. **Theme (Wave 4):** resolve the two-animation-engines conflict (release WAAPI script animations vs CSS transitions and multi-animation
   lists), land Caret (`8e02bbcfa5a6a`) **before** the renderer, then renderer (`dc62f4e756155` + 5 fixes as clean commits on release
   tip), glass + clip atomic pair (`e3dbcb64c577f` + `e29187dcdb895`), layout (`bfd6d9b02ab0e`..`63d25cf76d61f`), and desktop/SimpleOS WM.
3. **Cross-lane file serialization:**
   - `work/ui-session-single-owner-20261223` (`e321d344f8e`) touches `src/app/ui.web/server.spl`; rebase onto `#20672` (`@allow` on
     `run_web_with_access_store`), `#20987` (`_wm_serve_loop` multiplexing), and `#21009` (`shared_wm_route.spl` /
     `web_content_render.spl` decoupling).
   - Theme renderer and Web single painter meet in `src/lib/gc_async_mut/gpu/browser_engine/`; Theme renderer and CPU 2D text meet in
     `src/lib/gc_async_mut/gpu/engine2d/draw_ir_adv.spl`. Land one lane first, then rebase the other and re-check the knockout and clip
     traps.

## Target branches

- `ormastes/simple`: `release/1.0.0` (`src/lib/**`, `src/app/ui.web/**`, `src/app/ui/**`, `src/runtime/**`).
- `ormastes/simple-browser`: `main` (`src/app/browser/**`).
- `ormastes/simple-os`: `main` (`src/os/**`, `examples/09_embedded/simple_os/**`).
- Theme exception: `src/os`, `examples/09_embedded/simple_os` and `src/app/browser` in `simple` may be updated with
  `Allow-Frozen-Legacy-Update: <repo>` and a matching forward port (25/93 changes ported before handover, plus `simple-os#337` in #21076).

## Test binary and Linux host caps

Build a single tip seed from `release/1.0.0` in a clean worktree and compare base and head with that same seed:

    cd src/compiler_rust && cargo build --profile bootstrap -p simple-driver
    SIMPLE_LIB=src SIMPLE_TIMEOUT_SECONDS=1200 <seed> test <spec>

This host has `61 GiB` usable Linux RAM (`8 GiB` swap) and hardware RADV Vulkan (Radeon 8060S). Cap parallel work at `4–6` light/medium
worktrees, at most `1–2` heavy native builds (`20–25 GB`, e.g. Caret/Renderer/Glass), and run the full desktop host WM build (`~48 GB`)
strictly solo per `doc/03_plan/ui/web_gui_theme_carbon_plan_2026-12-26.md`.
