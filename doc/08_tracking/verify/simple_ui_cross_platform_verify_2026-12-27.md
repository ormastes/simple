# Simple UI Cross-Platform Plan — Section 12 Verification Evidence (2026-12-27)

- **Canonical SDN Record:** `doc/08_tracking/verify/simple_ui_cross_platform_verify_2026-12-27.sdn`
- **Plan Under Verification:** `doc/03_plan/ui/simple_ui_across_terminals_desktop_mobile_simpleos_2026-12-27.md` (Section 12)
- **Pinned Commit Pair:**
  - `ormastes/simple`: `786c7b2f2b` (`786c7b2f2b51cc95a20f9246a9377334eb83309f`, Wave 2 merge on `release/1.0.0`; verified on branch tip `f6ed6be52b` containing `901c282590` + `786c7b2f2b`)
  - `ormastes/simple-os`: `f8d65eafca` (`f8d65eafca332340c679acee8f20bf83b7f57eca`, PR #389 compositor/theme integration)

---

## 1. Host Environment Probe (`amd-amd-128gb`)

| Capability / Probe | Observed Value | Impact on Section 12 Matrix |
|---|---|---|
| Kernel & Architecture | `Linux 7.0.0-56-generic x86_64` | Native Linux `x86_64` CPU, Rust `spl_winit`, and Simple unit/system lanes executable |
| Display Session | `DISPLAY=<unset>`, `WAYLAND_DISPLAY=<unset>`, `XDG_SESSION_TYPE=tty` | Live X11/Wayland window creation, outer OS frame capture, and GPU swapchain presentation are `blocked` |
| QEMU / UEFI / KVM | `/dev/kvm` present; `qemu-system-x86_64` **missing**; `OVMF` **missing** | Booted SimpleOS guest WM & QMP input/capture replay (`W03`) is `blocked` |
| Android Toolchain & Device | `ANDROID_HOME=<unset>`, `ANDROID_SDK_ROOT=<unset>`, `adb` **missing** | Signed Android Vulkan / Android Tauri APK device install & lifecycle (`M01`) is `blocked` |
| Apple / iOS Toolchain | Linux host; `xcrun` / `simctl` **missing** | Signed iOS Metal / iOS Tauri IPA device & simulator launch (`M01`) and macOS `NSToolbar` (`H01`) are `blocked` |

---

## 2. Executed Verification Suites & Timings

1. **`test/01_unit/lib/common/ui/ui_plan_section12_acceptance_spec.spl`**
   - Command: `SIMPLE_LIB=src bin/simple test test/01_unit/lib/common/ui/ui_plan_section12_acceptance_spec.spl`
   - Result: **PASS** — `14/14` examples passed, `0` failed (`user 5.55s`, `sys 0.17s`, `177.39s` daemon wall-clock under parallel host load).
2. **`src/runtime/spl_winit` (`R01` buffer-age & SFFI contracts)**
   - Command: `cargo test --lib --manifest-path src/runtime/spl_winit/Cargo.toml`
   - Result: **PASS** — `30 passed; 0 failed; 2 ignored` in `0.24s` (the 2 ignored tests require a private X11 display for clipboard selection ownership).
3. **`test/03_system/app/mobile_gui/feature/android_ios_4lane_parity_spec.spl` (`M01` simulation & CLI dry-run parity)**
   - Command: `SIMPLE_LIB=src bin/simple test test/03_system/app/mobile_gui/feature/android_ios_4lane_parity_spec.spl`
   - Result: **PASS** — `3/3` examples passed, `0` failed (shared breakpoints, shared A2UI + `EmbeddedApplication` across Android/iOS Tauri, Vulkan, Metal, and WASM, honest non-device provenance, and 4-lane `simple package` dry-run planning).
4. **Headless CPU Showcase & Hosted Clients**
   - `examples/06_io/ui/responsive_showcase_gui.spl`: **PASS** (`exit 0`; rendered `phone` `390x844` `bottom` `329,160` px, `tablet` `700x1000` `rail` `700,000` px, `desktop` `1440x900` `sidebar` `1,296,000` px).
   - `src/app/hosted_apps/hello_world_client.spl`: **PASS** (`exit 0`; `hello_world_client: ok rev=2 clicks=1`).
   - `src/app/hosted_apps/file_manager_client.spl`: **PASS** (`exit 0`; `file_manager_client: ok cwd=/workspace selected=notes.txt rev=2`).

---

## 3. Section 12 Honest Host / Renderer Matrix

Per Section 12 rules, deterministic replay / software CPU passes are recorded separately from live display, booted QEMU guest, and signed physical device gates. A simulation or headless fallback pass never satisfies a hardware or native compositor row.

| ID | Host | Renderer / Lane | Status | Measured Counts & Evidence | Exact Blocking / Unrun Reason |
|---|---|---|---|---|---|
| **L01** | `linux_x86_64` | Pure Simple layout + Engine2D CPU | `pass` | `3/3` L01 spec examples + `3` rendered CPU viewports (`329,160` / `700,000` / `1,296,000` px). Verified widths `599/600`, `839/840`, `959/960`; heights `479/480`, `899/900`; non-rotational Landscape resize (`700x600 -> 960x600 -> 960x479 -> 599x500 -> 1200x900`); scales `100%`, `125%`, `150%`, `200%`, `262.5%` (`420 dpi -> 457x914 dp` across profile, `AndroidVulkanGuiHost`, and A2UI); half-open inside/outside hit boundaries. | — |
| **L01** | `linux_x86_64` | Live `spl_winit` X11 / Wayland window | `blocked` | `0` live OS windows opened | `DISPLAY` and `WAYLAND_DISPLAY` unset (`XDG_SESSION_TYPE=tty`) |
| **L02** | `linux_x86_64` | TUI `Screen` buffer (`Mono` & `Ansi16`) | `pass` | `2/2` L02 spec examples. Independent classification of `40x12`, cols `79/80/159/160`, rows `23/24/39/40`, plus asymmetric `79x40` and `160x23`. Rendered Hangul (`서울`), wide emoji (`📝`), and RTL (`مرحبا`) with tight boundary clipping, `0` U+FFFD broken clusters, reachable commands, and `Mono` / `Ansi16` SGR without `38;2;` leakage. | — |
| **S01** | `linux_x86_64` | `UISession` TUI ↔ GUI handoff & scoped store | `pass` | `2/2` S01 spec examples. Isolated two concurrent sessions sharing local IDs (`root`, `save`) and verified `count_scoped_widgets == 0` on `close_surface`. Executed `100` full `TUI -> GUI -> TUI` round-trips (`200` switches, generation `1 -> 201`), `NoDisplay` preflight rejection, Hangul IME preedit cancellation, first-present failure rollback, stale generation callback rejection, and terminal mode cleanup. | — |
| **H01** | `linux_x86_64` | Pure Simple `ChromeLayout` engine | `pass` | `2/2` H01 spec examples. Verified all `12` widths across `-1/exact/+1` thresholds (`737/738/739`, `545/546/547`, `337/338/339`, `257/258/259`), left `(80,0)` / right `(0,138)` / dual `(80,138)` reservations, RTL logical mirroring after physical exclusions, `50` keyed tabs reorder/close + picker collapse at `1280x720`, `>= 64u` drag strip, and `0` `verify_chrome_layout_invariants` errors. | — |
| **H01** | `macos` / `windows` / `linux_gui` | Native AppKit `NSToolbar`, Win32/DWM, live Wayland/X11 | `blocked` | `0` native outer OS frames captured | No macOS/Windows hosts and no live X11/Wayland server (`DISPLAY`/`WAYLAND_DISPLAY` unset) |
| **H02** | `linux_x86_64` | Single `chrome_hit_test` + WM pointer capture | `pass` | `1/1` H02 multi-interaction spec example. Verified focused `Find` Hangul IME preedit (`한`) → single commit (`한글`) & text-selection drag (`select_text`), tab drag (`reorder_tab` → `commit_tab_reorder`), disabled button (`widget_disabled` → `none`), `Close` press + drag-away outside release (`cancel`), and active capture cancellation. | — |
| **W01** | `linux_x86_64` | In-process hosted app sessions + nested hit math | `pass` | `hello_world_client` (`rev=2, clicks=1`), `file_manager_client` (`rev=2, selected=notes.txt`), and Section 9 `1.25x` / `2.0x` nested physical-to-child-local hit transform checks passed. | — |
| **W01** | `linux_x86_64` | Live multi-window hosted desktop compositor | `blocked` | `0` live overlapping hosted windows presented | Requires active X11/Wayland display (`DISPLAY`/`WAYLAND_DISPLAY` unset) and external window capture |
| **W02** | `linux_x86_64` | Hosted compositor translucent drag & crash recovery | `blocked` | `0` live compositor damage readbacks | Compositor runtime lives in `ormastes/simple-os@f8d65eafca` and requires live display presenter (`DISPLAY`/`WAYLAND_DISPLAY` unset) |
| **W03** | `qemu_x86_64` | Booted SimpleOS guest WM + QMP drag/key replay | `blocked` | `0` QEMU guest boots | `qemu-system-x86_64` and `OVMF` UEFI firmware are missing on host `amd-amd-128gb` |
| **R01** | `linux_x86_64` | `spl_winit` CPU softbuffer damage & buffer-age unit | `pass` | `30/30` Rust unit tests passed in `0.24s`, including `buffer_age_repair_handles_ages_0_1_2_3_and_expired_history` (ages `0`, `1`, `2`, `3`, expired `4`), committed-frame isolation from uncommitted staging writes, `1x`/`2x` redraw blit, and pre-present `dirty_rect` preservation on acquire/present failure. | — |
| **R01** | `linux_x86_64` | Live GPU swapchain & lost-surface presentation | `blocked` | `0` live GPU/display swapchains tested (`2` X11 clipboard tests ignored) | Headless `tty` host (`DISPLAY`/`WAYLAND_DISPLAY` unset) |
| **T01** | `linux_x86_64` | `ThemeManager` + `theme_package` catalog | `pass` | `2/2` T01 spec examples. Cycled all `9` built-in themes + `harbor_dark` (`10` total) with valid render snapshots; `validate_theme_package_id("harbor_dark")` returned `0` issues; preview + cancel left committed `aqua_dark` and `persist_count` untouched; rejected 2/3-node alias cycles, protected ID overwrite, `../` and `/etc/passwd` traversal, `4 MiB` oversized payload, `<script>` / remote URLs, and equal/stale revisions. | — |
| **M01** | `linux_x86_64` | 4-lane + WASM simulation, CLI dry-run & DrawIR v3 | `pass` | `3/3` `android_ios_4lane_parity_spec` examples passed (Android/iOS Tauri, Vulkan, Metal, WASM + `simple package` 4-lane dry-run with honest host provenance); lossless `draw_ir_v3_scene_to_composition` glyph run, image, and clip conversion verified. | — |
| **M01** | `android_arm64` | Signed Android Vulkan & Android Tauri APK on device | `blocked` | `0` signed APK device installs | `ANDROID_HOME`/`ANDROID_SDK_ROOT` unset, `adb` missing, no Android device or emulator attached |
| **M01** | `ios_arm64` | Signed iOS Metal & iOS Tauri IPA on device/simulator | `blocked` | `0` signed IPA installs | Linux `x86_64` host lacks macOS, Xcode, `xcrun`/`simctl`, signing identity, and iOS device |
| **P01** | `linux_x86_64` | Deterministic resource, theme & 1,000 Hz burst soak | `pass` | `2/2` P01 soak examples. `1,000` surface + scoped-widget (`root`, `save`) create/close cycles across `8` slots settled to `surface_count == 1` and `count_scoped_widgets == 0`; `100` theme switches advanced revision by `+100` with `0` leaked overrides; `1,000`-event motion burst + `20` discrete actions delivered `20/20` discrete actions (`> 900` motions coalesced) and coalesced `1,000` session persistence updates with `0` idle writes after quiescence flush. | — |
| **P01** | `multi_host` | Release benchmark (`20` cold, `5x60s` warm, `1h`/`24h` soak) | `unrun` | `0/20` cold starts, `0/5` `60s` warm runs, `0h/24h` soak | Hardware latency percentiles and `1h`/`24h` endurance soak were not run in this headless verification lane |
