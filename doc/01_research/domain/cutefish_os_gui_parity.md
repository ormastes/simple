# CutefishOS vs SimpleOS Pure-Simple GUI Parity Audit

**Date:** 2026-12-02
**Scope:** CutefishOS default desktop GUI suite compared against SimpleOS pure-Simple GUI applications and `src/os/desktop/app_manifest.spl` launcher inventory.
**Architecture Constraint:** 100% pure Simple (`.spl`) over `common.ui.builder` / `nogc_sync_mut.ui.session` (`UISession`); zero Electron/Chromium dependencies; `app_manifest.spl` remains free of bare-metal VFS/kernel/driver imports so hosted UI backends stay lightweight.

---

## 1. Desktop Shell & Session Surfaces

| CutefishOS Component | Role | SimpleOS Pure-Simple Counterpart | Manifest Binary | Status |
|---|---|---|---|---|
| `cutefish-core` / `kwin` | Compositor & window manager | `src/os/compositor/**`, `src/os/desktop/shell*.spl` | `/usr/bin/desktop` | Implemented |
| `cutefish-dock` | Bottom application dock & pinned apps | `src/os/desktop/dock.spl`, taskbar runtime | (desktop shell) | Implemented |
| `cutefish-statusbar` | Global top menu bar, clock, tray, quick controls | `src/os/desktop/shell_ui_builders.spl` | (desktop shell) | Implemented |
| `cutefish-launcher` | Full-screen categorized app drawer & search | Drawer / App Launcher (`app_manifest.spl`) | `/sys/apps/drawer` | Implemented |
| `cutefish-notificationd` | Notification center & banners | `src/os/desktop/notification_center.spl` | (desktop shell) | Implemented |
| `cutefish-screenlocker` | Lock screen & session authentication | Screen Locker (Cutefish parity lane) | `/sys/apps/screen_locker` | Manifest Registered |
| `cutefish-shutdown` | Power & session action overlay (Sleep/Restart/Shutdown/Logout) | Power Menu (Cutefish parity lane) | `/sys/apps/power_menu` | Manifest Registered |

---

## 2. Default GUI Application Parity Matrix

| CutefishOS App | SimpleOS App | Source Directory | Manifest Binary | Category | Parity Status |
|---|---|---|---|---|---|
| `cutefish-filemanager` | File Explorer | `src/os/apps/file_explorer/` | `/sys/apps/file_explorer` | Utilities | Implemented (column/list view, sidebar, preview) |
| `cutefish-terminal` | Terminal | `src/os/apps/terminal/` | `/sys/apps/terminal` | System | Implemented (VT100/ANSI) |
| `cutefish-settings` | Settings | `src/os/apps/settings/` | `/sys/apps/settings` | Settings | Implemented (system, display, memory, network) |
| `cutefish-calculator` | Calculator | `src/os/apps/calculator/` | `/sys/apps/calculator` | Utilities | Implemented (ECS-backed interactive keypad) |
| `cutefish-screenshot` | Screenshot | `src/os/apps/screenshot/` | `/sys/apps/screenshot` | Utilities | Implemented |
| `cutefish-texteditor` | Markdown Editor / Memo | `src/os/apps/editor/`, `src/os/apps/memo/` | `/sys/apps/editor`, `/sys/apps/memo` | Utilities | Implemented |
| `cutefish-videoplayer` | Video Player | `src/os/apps/video_player/` (parallel lane) | `/sys/apps/video_player` | Media | Manifest Registered |
| `cutefish-musicplayer` | Music Player | `src/os/apps/music_player/` (parallel lane) | `/sys/apps/music_player` | Media | Manifest Registered |
| `cutefish-imageviewer` / Preview | Image Viewer & Preview | `src/os/apps/image_viewer/`, `src/os/apps/preview/` (parallel lane) | `/sys/apps/image_viewer`, `/sys/apps/preview` | Utilities | Image Viewer Implemented; Preview Manifest Registered |
| `cutefish-updator` / Software Store | Package Manager (Software Store & Updater) | `src/os/apps/package_manager/` | `/sys/apps/pkg` | System | Upgraded (All/Installed/Available/Updates tabs, category filter, live search, install/remove/upgrade/update-all, progress & feedback) |
| Archive Utility (Cutefish / File Roller parity) | Archive Manager | `src/os/apps/archive_manager/` | `/sys/apps/archive_manager` | Utilities | Implemented (`.spk`/`.tar`/`.tar.gz`/`.zip`, entry tree & ratio, directory nav, add/remove, extract-all/selected) |
| System Monitor | System Monitor | `src/os/apps/system_monitor/` | `/sys/apps/sysmon` | System | Implemented |
| Disk Utility | Disk Manager | `src/os/apps/disk_manager/` | `/sys/apps/disk_manager` | System | Implemented |
| Clock & Calendar | Clock, Calendar | `src/os/apps/clock/`, `src/os/apps/calendar/` | `/sys/apps/clock`, `/sys/apps/calendar` | Utilities | Implemented |
| Web Browser | Browser | `src/os/apps/simple_browser/`, `src/os/apps/browser_demo/` | `/sys/apps/browser` | Utilities | Implemented |
| Document Viewer | PDF Viewer | `src/os/apps/pdf_viewer/` (parallel lane) | `/sys/apps/pdf_viewer` | Utilities | Manifest Registered |
| Additional Built-ins | Paint, Log Viewer, Network Monitor, Contacts, Color Picker, Font Viewer, Todo, Hex Editor, Games | `src/os/apps/*` | `/sys/apps/*` | Utilities / System / Development / Games | Implemented |

---

## 3. Newly Registered Cutefish Parity Manifests (`src/os/desktop/app_manifest.spl`)

| Name | Binary | Category | Capabilities | Icon |
|---|---|---|---|---|
| `Video Player` | `/sys/apps/video_player` | `Media` | `["FileRead(/)"]` | `video` |
| `Music Player` | `/sys/apps/music_player` | `Media` | `["FileRead(/)"]` | `music` |
| `Preview` | `/sys/apps/preview` | `Utilities` | `["FileRead(/)"]` | `preview` |
| `Screen Locker` | `/sys/apps/screen_locker` | `System` | `["DisplayControl"]` | `lock` |
| `Power Menu` | `/sys/apps/power_menu` | `System` | `["DisplayControl", "PowerControl"]` | `power` |
| `Archive Manager` | `/sys/apps/archive_manager` | `Utilities` | `["FileRead(/)", "FileWrite(/home)"]` | `archive` |

---

## 4. Verification & Architectural Invariants

1. **Interactive Pure-Simple UI Contract:** Both `ArchiveManagerApp` and `PackageManagerApp` expose `build_ui() -> UISession`, `handle_action(action: text)`, and `handle_key(key: text)` with deterministic state transitions and zero raw C/baremetal extern calls on the UI path.
2. **Memory & Path Safety:** `ArchiveManagerApp` normalizes archive paths, rejects `..` traversal segments on both entry paths and extraction targets, and cleans up descendant entries when removing a folder.
3. **Manifest Closure Isolation:** `src/os/desktop/app_manifest.spl` imports only `os.crash_policy` (no `os.services.vfs`, `os.kernel`, or `os.drivers`), keeping the hosted UI backend closure compact.
4. **Backend Policy:** `resolve_backend()` enforces `SimpleWeb` on SimpleOS and rejects `Electron` (`AppManifestError.ElectronNotAvailable`).
