# Host WM Real App Launch & SimpleOS Launcher Migration (Simple Browser Primary Focus)

**Date:** 2026-12-27  
**Branch:** `work/rel100-host-wm-real-app-launch`  
**Default Theme:** `liquid_light` (*Crystal Daylight*)  
**Layering Invariant:** `Simple Web -> Simple 2D ONLY -> {vulkan, metal, cpu, simd}`

---

## 1. Executive Summary

Previously, Host WM (`src/app/liquid_showcase/wm_desktop_live.spl`) painted hardcoded showcase cards inside the **Simple Browser** window (`wid == 1`), used static string arrays for **File Vault**, **Simple IDE**, and **Terminal**, and toggled `win_open[di] = true` locally without running SimpleOS's application launcher service or process lifecycle.

This change **migrates and reuses SimpleOS WM's canonical launcher pipeline** (`src/os/services/launcher/*` + `DesktopShell` window lifecycle semantics) and **SimpleOS's hosted adapters** (`src/os/hosted/*` + `src/app/hosted_apps/*`) directly into Host WM via a modular bridge (`src/app/liquid_showcase/wm_real_app_launcher.spl`), keeping hooks in `wm_desktop_live.spl` minimal and rebase-clean alongside `work/rel100-host-wm-perf-fixes`.

Clicking **Simple Browser** (or launching it at startup) now registers and launches `/sys/apps/simple_browser` through SimpleOS's launcher registry, renders real HTML/CSS documents into an opaque (`0px` blur, `#FFFFFF`) content well through the pure-Simple `Simple Web -> Simple 2D` stack (`BrowserRenderer` + `simple_browser_page.spl` + `page_loader.spl`), supports live URL navigation (`https://`, `http://`, `file://`, `about:home`, `about:blank`, `about:network`), real box-layout anchor/form hit-testing and clicking, mouse-wheel scrolling, `SimpleBrowserHistory` back/forward/reload, editable `StudioTextFieldState` address input, and standalone `simple_browser` / `simple_browser_client.spl` child-process execution via `HostedRemoteAppPump` and `SIMPLE_WM_APP_MODE=client`.

---

## 2. SimpleOS-to-Host Launcher Migration & Host Decoupling Fixes

### 2.1 Shared SimpleOS Modules Reused Directly

| SimpleOS Module | Role in Host WM |
|-----------------|-----------------|
| `src/os/services/launcher/program_provider.spl` | Pluggable spawn / spawn-with-args / signal-kill / process-poll seam decoupling Host OS process management from baremetal x86/ARM kernel syscalls |
| `src/os/services/launcher/launcher_identity.spl` | Pure canonical `/sys/apps/*` identity resolution (`text_has_prefix`, `canonical_sys_app_name`, `canonical_sys_app_identity`) shared by `launcher_path_helpers.spl` and `host_launcher_service.spl` with zero VFS imports |
| `src/os/services/launcher/launcher_association_registry.spl` | Shared SCI file-extension association registry (`launcher_validate_association_projection_v1`, `launcher_commit_association_projection_v1`) |
| `src/os/services/launcher/primary_tool_artifact_gate.spl` | Shared primary-tool loader authority gate (`primary_tool_path_requires_loader_authority_v1`) |
| `src/os/services/launcher/launcher_app_launch_wire.spl` | Fixed-width `SimpleAppLaunchV1` byte-arena encoding & decoding (`encode_launcher_app_launch_v1`, `decode_launcher_app_launch_v1`) |
| `src/os/services/launcher/host_launcher_service.spl` | Kernel-free / VFS-free Host OS projection of `launcher.spl` + `launcher_registry.spl` + `launcher_catalog_projection.spl` + `launcher_app_launch_consumer.spl` implementing the identical 15-app seeded registry, SCI projection, `SimpleAppLaunchV1` consumer, and `DesktopShell` window lifecycle |
| `src/os/services/launcher/{launcher,launcher_registry}.spl` | Baremetal SimpleOS launcher owner upgraded to use `program_provider_launch_with_args`, `program_provider_kill`, and `program_provider_turn` before kernel syscalls |
| `src/os/hosted/hosted_remote_app_pump.spl` & `src/os/hosted/hosted_light_remote_pump.spl` | Non-blocking ~60 Hz daemon surface request pump (`wm_daemon_config()`, `WMD_SURFACE_*`, `.argb32` `wm_remote_surface` slots); `hosted_light_remote_pump.spl` speaks the identical wire protocol for `wm_desktop_live.spl` without pulling the 4,479-line `HostCompositor` (~800 extra modules) into `wm_desktop_live`'s compile closure |
| `src/os/hosted/host_wm_install_root.spl` | Workspace / install-root resolver (`host_wm_install_root_for`) |
| `src/os/hosted/{hosted_web_content_session,hosted_browser_render_session}.spl` | Shared `HostCompositor` (`hosted_entry.spl`) & standalone sandboxed renderer adapters |

### 2.2 Exact Host-Compatibility Fixes Made in `src/os/services/launcher/`

Inspecting `src/os/services/launcher/` revealed **four baremetal couplings** that would fail or misfire on Host OS (macOS/Linux/Windows) without clean provider shims. All four were resolved with zero impact on SimpleOS baremetal callers or existing unit specs:

1. **Arguments & Signal Hooks in `program_provider.spl`:**
   - Previously `program_provider_install(launch, turn)` only accepted a 1-arg `fn(text) -> i64` spawn hook (`args.len() == 0` only) and had no kill hook.
   - Added `program_provider_install_host(launch, launch_with_args, kill_fn, turn)`, `program_provider_reset()`, `program_provider_launch_with_args(path, args)`, and `program_provider_kill(pid, signum)` while keeping `program_provider_install(launch, turn)` 100% backward-compatible.
2. **Non-Empty `args` & `.smf` Slot Resolution in `launcher_registry.spl`:**
   - Updated `_launcher_spawn_under_recipe(path, args)` to invoke `program_provider_launch_with_args(path, args)` first (returning immediately whenever `!= -38`), falling back to `kernel_start_program(...)` only when no provider is installed.
   - Fixed `launcher_launch_path_with_args(path, args)` where `_canonical_app_identity(path)` stripped `.smf` before `_app_index_by_path(tracked_path)`, causing non-seeded `.smf` registrations (`system_monitor.smf`, `settings.smf`, `calendar.smf`, `liquid_showcase.smf`, `memo.smf`) to miss their registry slot and record as detached processes instead of updating `app_pid[slot]` and `launcher_get_running_app_count()`. Added `if app_index < 0: app_index = _app_index_by_path(path)`.
3. **Kernel Syscall Guards in `launcher.spl`:**
   - Updated `launcher_terminate(pid)` to check `program_provider_kill(pid, SIGTERM)` (`!= -38`) before invoking baremetal `posix_kill(pid, SIGTERM)` (syscall 7).
   - Updated `launcher_poll_processes()` to step `program_provider_turn()` and reap exited host PIDs via `launcher_note_task_probe(ended_pid, false, exit_st)`, while guarding baremetal `get_task_info(pid)` (syscall 6) behind `if not program_provider_runs(pid):`.
4. **Two-Sided Static Kernel/VFS Closure Decoupling Flagged & Resolved (`launcher_identity.spl` + `host_launcher_service.spl`):**
   - **Flagged Deep Static Coupling:** `launcher_registry.spl` and `launcher.spl` statically `use os.kernel.loader.kernel_start.{kernel_start_program}` (transitively pulling `os.kernel.arch.x86_64.paging`, `runtime_hal`, and `port_io_owner`), `os.kernel.log.klog_api` (`extern fn serial_println`), `os.services.vfs.vfs_boot_state` (transitively pulling `nvfs` `spl_mutex_create` + 330+ kernel/storage modules), and `os.userlib.syscall_raw` (x86_64 inline syscall asm). Static `--entry-closure` compilation of Host WM on ARM64 macOS / Windows or host interpreter execution cannot include baremetal x86_64 CR3/port-I/O modules or unbound `spl_mutex_create` / `serial_println` externs.
   - **Baremetal Sized-Array Constraint:** Conversely, moving `launcher_registry.spl`'s `[T; 32]` / `[T; 64]` flat arrays into a new lower module would introduce a cross-module sized-array boundary on the x86_64 baremetal Cranelift lane (explicitly warned against in `launcher_registry.spl:589` and `launcher.spl:291`).
   - **Clean Resolution:** Extracted pure `/sys/apps/*` canonicalization into `launcher_identity.spl` (re-exported by `launcher_path_helpers.spl`) and added `host_launcher_service.spl` inside `src/os/services/launcher/`. `host_launcher_service.spl` shares `program_provider.spl`, `launcher_identity.spl`, `launcher_association_registry.spl`, `primary_tool_artifact_gate.spl`, and `launcher_app_launch_wire.spl` while providing the exact SimpleOS launcher state machine and `DesktopShell` lifecycle with **zero** `os.kernel.*`, `os.services.vfs.*`, or `os.userlib.*` imports, leaving baremetal `launcher_registry.spl` 100% untouched in module-global layout.
5. **Process/Env Facade Discipline:**
   - Host process spawning, liveness polling, exit-code reaping, and signal termination in `wm_real_app_launcher.spl` use `app.io.process_env_ops.{process_spawn_async_env, process_is_alive}`, `app.io.process_ops.{process_kill, process_poll_exit_v1}`, and `std.io_runtime.{env_get, file_exists, file_read, file_write}` — **zero** raw `rt_env_get` or `rt_process_*` calls (`direct-env-runtime-guard.shs` passes cleanly).

---

## 3. Architectural Choice Across the 3 Browser Trees (Conflict Flagged)

We audited all three browser-related trees in the repository to choose the right architecture and flag conflicts:

| Directory | Actual Role | Suitability for Host WM "Simple Browser" |
|-----------|-------------|------------------------------------------|
| `src/os/apps/simple_browser/` | SimpleOS canonical identity (`SIMPLE_BROWSER_APP_ID = "/sys/apps/simple_browser"`), baremetal freestanding kernel entry (`main.spl`: `fn spl_start()`, `extern fn vfs_open/serial_println`), and guest search controller (`HttpsGuestClient`). `simple_browser_remote_main()` calls baremetal `os.userlib.process.yield_()`. | **Use canonical app identity (`/sys/apps/simple_browser`, `/sys/apps/simple_browser.smf`)**, but do **not** call `src/os/apps/simple_browser/main.spl` (`spl_start`) on Host OS because it targets `x86_64-unknown-none` freestanding VFS externs. |
| `src/app/browser/` + `src/lib/gc_async_mut/web/simple_browser_page.spl` + `src/lib/gc_async_mut/gpu/browser_engine/` | Production hosted Simple Web browser: `page_loader.spl` (`FetchEngine` HTTP/HTTPS/TLS), `navigation_controller.spl` (`BROWSER_HOME_SHOWCASE_CSS` / `BROWSER_HOME_BODY_HTML`), `simple_browser_page.spl` (`SimpleBrowserHistory`, `simple_browser_render_remote_page`, `simple_browser_hit_target`, `simple_browser_anchor_href_at`), and `browser_renderer.spl` (`render_html_to_pixel_array_at_scroll` -> `Engine2D`). | **SELECTED.** 100% Pure Simple, obeys `Simple Web -> Simple 2D ONLY -> {vulkan, metal, cpu, simd}`, renders real HTML/CSS + box layout + link/form hit-testing into `[u32]` pixels blitted into the opaque browser content well. (Note: `page_loader.spl` denies `file://` per `REQ-WEB-BROWSER-015`, so `HostSimpleBrowserSession` resolves `file://` and `about:*` locally via `std.io_runtime` / `dir_ops` and delegates `http://` & `https://` to `browser_load_page_with_headers`.) |
| `src/app/ui.browser/` | **CONFLICT FLAGGED — NOT A WEB BROWSER.** CLI `.ui.sdn` widget-tree viewer (`Usage: simple ui.browser <file.ui.sdn> [--open] [--shared-wm]`) that also exposes `--web-engine chromium`. | **REJECTED for Dock Simple Browser.** Using `ui.browser` would violate the pure-Simple web browser requirement and confuse `.ui.sdn` inspection with HTML/CSS web browsing. |

---

## 4. Canonical 10-Dock `WmAppLaunchSpec` Registry & Hosted Clients

All 10 Dock entries in `wm_default_dock_launch_specs()` (`src/app/liquid_showcase/wm_real_app_launcher.spl`) map simultaneously to SimpleOS `/sys/apps/*.smf` launcher paths and real host `.spl` entrypoints / prebuilt binaries:

| Slot | `app_id` | SimpleOS Launcher Name & Artifact | Canonical SCI ID | Real Host Source Entrypoint | Prebuilt Binary |
|------|----------|-----------------------------------|------------------|-----------------------------|-----------------|
| `0` | `ide` | `"Editor"` -> `/sys/apps/editor.smf` | `/sys/apps/editor` | `src/app/llm_caret/cs_main.spl` (+ live workspace reader) | `cs` |
| `1` | `browser` | `"Simple Browser"` -> `/sys/apps/simple_browser.smf` | `/sys/apps/simple_browser` | `src/app/hosted_apps/simple_browser_client.spl` (+ `HostSimpleBrowserSession`) | `simple_browser` |
| `2` | `terminal` | `"Terminal"` -> `/sys/apps/shell.smf` | `/sys/apps/shell` | `src/app/hosted_apps/shell_client.spl` (+ live host command runner) | `smux` |
| `3` | `files` | `"Finder"` -> `/sys/apps/file_explorer.smf` | `/sys/apps/file_explorer` | `src/app/hosted_apps/file_manager_client.spl` (+ live `dir_list` File Vault) | `file_explorer` |
| `4` | `system_monitor` | `"System Monitor"` -> `/sys/apps/system_monitor.smf` | `/sys/apps/system_monitor` | `src/os/apps/system_monitor/system_monitor.spl` (+ live launcher telemetry) | `system_monitor` |
| `5` | `settings` | `"Settings"` -> `/sys/apps/settings.smf` | `/sys/apps/settings` | `src/os/apps/settings/settings_app.spl` | `settings` |
| `6` | `calculator` | `"Calculator"` -> `/sys/apps/calculator.smf` | `/sys/apps/calculator` | `src/os/apps/calculator/calculator.spl` | `calculator` |
| `7` | `calendar` | `"Calendar"` -> `/sys/apps/calendar.smf` | `/sys/apps/calendar` | `src/os/apps/calendar/calendar.spl` | `calendar` |
| `8` | `liquid_showcase` | `"Theme Showcase"` -> `/sys/apps/liquid_showcase.smf` | `/sys/apps/liquid_showcase` | `src/app/liquid_showcase/main.spl` (`--wm-client`) | `liquid_showcase` |
| `9` | `notes` | `"Quick Notes"` -> `/sys/apps/memo.smf` | `/sys/apps/memo` | `src/os/apps/memo/memo.spl` | `memo` |

### Hosted Client Upgrades (`src/app/hosted_apps/`)
- `src/app/hosted_apps/simple_browser_client.spl`: Replaced 5-line `yield_()` stub with a full `wm_remote_app_open` / `wm_remote_app_present` / `wm_remote_app_poll_events` / `wm_remote_app_resize` client driving `BrowserRenderer` (`Simple Web -> Simple 2D`), `SimpleBrowserHistory` back/forward, and `simple_browser_anchor_href_at` link clicking when `SIMPLE_HOSTED_WM_REMOTE_APPS=1` or `SIMPLE_WM_DAEMON_DIR` is active.
- `src/app/hosted_apps/file_manager_client.spl`: Replaced `exit(1)` stub with `file_manager_remote_main()` running `FinderApp` + real `dir_list`/`is_dir` over `WindowClient`.
- `src/app/hosted_apps/hello_world_client.spl`: Replaced `exit(1)` stub with `hello_world_remote_main()` running `HelloWorldApp` over `WindowClient`.

### Dual Execution Modes Supported
1. **Default Low-RSS In-Process Real Sessions (Default):** All 10 Dock apps launch through SimpleOS's launcher registry (`launcher_launch` / `launcher_dispatch_composition_app_v1` + `launcher_note_window_opened`), track real launcher PIDs and `/sys/apps/*` identities, and run real in-process Simple engines (`HostSimpleBrowserSession` HTML/CSS/layout engine, live filesystem `File Vault`, live workspace `Simple IDE`, live `simple-sh` `Terminal` with `ls`/`pwd`/`ps`/`open <url>`/`launch <app>`).
2. **External Child Process / Remote Surface Mode (`SIMPLE_WM_SPAWN_PROCESS_APPS=1` & `SIMPLE_HOSTED_WM_REMOTE_APPS=1`):** `_host_provider_spawn_with_args` spawns real child OS processes via `process_spawn_async_env` with `SIMPLE_WM_APP_MODE=client` (`wm_app_process_contract.spl` `.ppm`/`.seq`/`.event` bridge) and pumps `HostedRemoteAppPump` (`wm_daemon_config()`) every frame, compositing child client pixels directly into the corresponding Host WM window frame.

---

## 5. GUI & Studio Icon Guide Compliance (`gui_guide.md` + `icon_guide.md`)

- **Default Theme:** `liquid_light` (*Crystal Daylight*, `theme_idx = 1`), with live theme pills and CLI flags (`--theme=liquid_dark`, `--theme=liquid_light`, `--theme=aqua_light`, `--theme=aqua_dark`) for all 4 executive themes.
- **Golden Material Layering Law:** Browser viewport (`vx = 2, vy = 82, vw = ww - 4, vh = wh - 106`) renders inside a 100% opaque `#FFFFFF` content well (`0px` blur), keeping translucent glass strictly on peripheral chrome (top menubar, window titlebar, navigation toolbar, status strip, floating Dock, and Dock hover tooltip).
- **Patent-Clean Chrome & Studio Vector Icons:** Preserves geometric `─` `□` `×` window capsules (`8px` gap) and canonical 46-app / 17-action Studio icons (`browser` Orbital Meridian Globe + Prism Cursor, `files` Layered Studio File Vault Tab — zero Finder face, zero Safari compass, zero traffic lights).

---

## 6. Verification & Guard Results

All lightweight verification checks and mandatory repository guards pass with zero `native-build` execution:

- `find doc/06_spec -name '*_spec.spl' | wc -l` -> `0`
- `sh scripts/audit/phased-build-guard.shs --working` -> `PASS`
- `sh scripts/audit/direct-env-runtime-guard.shs --working` -> `PASS`
- `sh scripts/audit/simple-web-2d-layer-guard.shs --repo` & `--working` -> `PASS`
- `sh scripts/build/build-carbon-libs.shs --plan` -> `0` `src/lib/**` packs dirtied (no `.csm` reseal required)
- SimpleOS launcher unit specs (`program_provider_spec.spl`, `launcher_app_launch_consumer_spec.spl`, `launcher_spec.spl` in `--mode=interpreter`) -> `PASS`
- Host WM end-to-end event self-test (`wm_desktop_live.spl --headless --self-test-events` in interpreter mode) -> `PASS` (verifying all 10 Dock apps launched via SimpleOS launcher, `/sys/apps/simple_browser` process identity, `StudioTextFieldState` URL editing -> `file://README.md` real HTML/CSS layout render -> real layout `<a>` anchor hit-test click -> `Back` history -> `Home`, `File Vault` real directory rows, `Terminal` `uname`, `Calculator` `7*6=42`, `Quick Notes` UTF-8 + clipboard, CSD capsules, and window close `launcher_note_window_closed`).
