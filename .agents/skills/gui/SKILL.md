---
name: gui
description: Design, implement, launch, and Carbon-verify Pure-Simple GUI apps, themes (liquid/aqua), app icons/glyphs, Simple WM (SimpleOS QEMU + host), and 24-bit TrueColor TUI against doc/07_guide/ui/gui_guide.md and doc/07_guide/ui/icon_guide.md.
---

# Simple GUI, Theme, Icon & Carbon Mac-Comparison Skill

## Mandatory Step 0 — Read the GUI & Icon Guides First

**EVERY GUI, icon, theme, WM, or TUI design, implementation, or Carbon visual/animation review MUST begin by reading BOTH guides in full:**

- `doc/07_guide/ui/gui_guide.md`
- `doc/07_guide/ui/icon_guide.md`

Do NOT evaluate screenshots, author app/toolbar icons, edit theme CSS, or sign off on a GUI/WM/icon change before reading both `doc/07_guide/ui/gui_guide.md` and `doc/07_guide/ui/icon_guide.md` and loading their combined 20-Point GUI + 10-Point App Icon Audit Rubrics.

## Core Rules

1. **Pure-Simple Primary Verification**: Launch and capture all GUI tools, WM sessions, and SimpleOS QEMU framebuffers using Pure Simple (`Engine2D`, `GuiRenderer` / `libspl_winit`, `Engine2dWmFrameExecutor`, QEMU QMP `screendump`). Never rely on Electron or Tauri as the primary verification backend (only verify Electron/Tauri/Web CSS compatibility at the very end).
2. **Two Orthogonal Executive Families**:
   - `liquid` (`liquid_light` Crystal Daylight, `liquid_dark` Abyssal Prism): `22/14/10px` G2 squircles, `28px` 3-pass Gaussian blur, `185–190%` saturation, confined `6–7px` Snell meniscus + subtle R/B dispersion (`0px` interior distortion), Schlick Fresnel specular rim.
   - `aqua` (`aqua_light` Clearwater Studio Daylight, `aqua_dark` Clearwater Pro Graphite): `12/10/6px` G2 squircles, `20–22px` micro-satin blur, `140–145%` saturation, `0px` refraction/dispersion, dual hairline keyline + `1px` top catchlight.
3. **Golden Layering Law**: Vibrant translucent glass ONLY on floating chrome (menubar, titlebar, sidebar, toolbar, dock, pills, modals, toasts). Primary content wells (`--app-content-well`) MUST be `>= 97–100%` opaque with `0px` blur.
4. **Patent-Clean, Studio Icons & Low-Delay**:
   - Use Simple Geometric Capsule Window Controls (`─`, `□`, `×`, `8px` gap, semantic hover, unfocused monochrome mute). NEVER use red/yellow/green left-aligned traffic lights, Genie mesh warp, parabolic Dock fish-eye waves, or third-party OS/font trademarks.
   - Follow `doc/07_guide/ui/icon_guide.md` for all 46 app icons, 17 action glyphs, and 2-char 24-bit TUI badges (`82%` keyline, `liquid` `n=4.2`/`r=22.5%` squircle, `aqua` `r=18.5%` satin, integer stroke snapping at `16/20/24 px`, `110°` top-lit `<= 14%` gradient delta, `>= 7.0:1` focal / `>= 4.5:1` accent contrast, 5 Studio color families). NEVER use Apple Finder smiling faces (replace `desktop_chrome.spl:505` `_draw_icon_finder`), Safari tick-ring compasses, App Store A-triangles, Siri orbs, or SF Symbols proprietary symbol names.
   - Analytical closed-form DHO springs (`85–185ms`, `<= 60ms` reduced motion, `0ms` drag lag) + interior fast-path + dirty-rect blur cache (`< 16ms` composite).
5. **Carbon (`Model: "pro"`) Checker Loop (`<= 6` Iterations)**:
   - Open every rendered `.png` directly via `read_file` (never trust text logs alone), including window/WM screenshots, multi-frame strips, and `app_icons_catalog_{liquid_dark,liquid_light,aqua_light,aqua_dark}.png`.
   - Score all 20 items in `doc/07_guide/ui/gui_guide.md` Section 7 (`0.0–10.0`) AND all 10 items in `doc/07_guide/ui/icon_guide.md` Section 7 (`gui_guide.md` Section 8, `0.0–10.0`).
   - Output `VERDICT: PASS` ONLY when every single criterion (all `20 + 10 = 30` items) is `>= 9.0/10` and `>= macOS` across `liquid_dark`, `liquid_light`, `aqua_dark`, `aqua_light`, SimpleOS QEMU WM, Host WM, GUI apps, icons, and animations. Otherwise output `VERDICT: REVISE` with exact pixel/file defect coordinates and fix before re-capturing.
   - Copy approved captures into `doc/06_spec/image/...` and update `.md` screenshot tables.
6. **Mobile GUI Dev & Verification Default Tools (Phone & Tablet)**:
   - **Android Phone / Emulator — Google ARTEMIS (`google/artemis`, default mobile agent & MCP tool)**:
     - Installed locally at `~/.local/share/artemis` (CLI wrapper `~/.local/bin/artemis`, prerequisites `uv`, `adb`, `scrcpy`, `ffmpeg`) with MCP registered for Antigravity, Claude Code, and Codex (`uv run artemis mcp --install antigravity|claude|codex`).
     - Run `artemis doctor` to check ADB, device/emulator connectivity, FFmpeg/scrcpy, and LLM API key; use `artemis run "<prompt>" --profile flash|pro`, `artemis ui`, or ARTEMIS MCP tools (`mobile_diagnose`, tap/swipe/screenshot/logcat) to test Android phone & tablet apps interactively.
     - Note: ARTEMIS currently targets **Android** only (not iOS).
   - **iOS iPhone & iPad — Apple Xcode 27+ Simulator (`xcrun simctl` + `xcodegen` + `xcodebuild`) & Pure-Simple `simple ui ios`**:
     - Use `simple ui ios --file <app.ui.sdn> --device iphone|ipad|ipad_split_half --orientation portrait|landscape --export-ppm <out.ppm>` for Engine2D iOS Metal/CPU visual checks, and build/launch `Simple UI.app` (Universal `TARGETED_DEVICE_FAMILY: "1,2"`, `iOS >= 15.0`, `UIApplicationSceneManifest` + `SimpleSceneDelegate`) on iPhone & iPad Simulators via `xcrun simctl install|launch|io screenshot`, then inspect PNGs directly via `read_file`.
