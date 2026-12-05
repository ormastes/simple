<!-- codex-design -->
# Agent Tasks: SimpleOS Window Manager Completion (Parallel Carbon Lanes)

**Status:** Wave 0 (`WM-W0`) active / 2026-11-29  
**Base Branch:** `release/1.0.0`  
**Owner Scope:** SimpleOS WM protocol opcodes, core resize/snap/cursor geometry, IPC/client resize & theme propagation, compositor integration, and desktop shell end-to-end completion.

## 1. Coordination Rules

- **Isolated worktrees:** Every lane works in an isolated `/tmp/<lane>` worktree branched from fresh `origin/release/1.0.0` (or after prior wave merge into `release/1.0.0`) and lands via `work/<topic>` PRs targeting `--base release/1.0.0`. Never commit directly to `main` or `release/*`.
- **Merge owner:** Root coordinator owns merge ordering (`WM-W0` -> parallel `WM-L1` / `WM-L2` / `WM-L3` -> `WM-L4`), conflict resolution, and post-merge branch cleanup.
- **Final independent reviewer:** Best available normal/highest-capability reviewer (distinct from lane implementer) verifies all diffs, `sh scripts/audit/direct-env-runtime-guard.shs --working` & `--staged`, `find doc/06_spec -name '*_spec.spl' | wc -l == 0`, and lane acceptance tests.
- **Ownership tags:** `wm-carbon:<lane>:<step>`. One lane claims a tag before editing; zero overlapping file writes across parallel lanes.
- **Lower-model sidecar policy:** `N/A` for `WM-W0` / `WM-L1` / `WM-L2` / `WM-L3` (protocol wire, resize/clamp invariants, and compositor state ownership require direct normal/high-capability verification). `WM-L4` may delegate independent SSpec manual formatting only after shared helpers are frozen.
- **Stop guard:** Verify each acceptance criterion at most once per session (max 6 verify/fix cycles total, max 3 per lane).

## 2. Frozen Wave 0 Shared Interfaces & Contracts (`WM-W0` Freeze)

Wave 0 freezes these exact symbols, signatures, and invariants before Wave 1 (`WM-L1`, `WM-L2`, `WM-L3`) starts:

1. **Shared Compositor Protocol (`src/lib/common/window_protocol/compositor_methods.spl`):**
   - Preserved legacy opcodes (`u32`):
     - `COMP_CREATE_WINDOW = 1`, `COMP_DESTROY_WINDOW = 2`, `COMP_UPDATE_TREE = 3`, `COMP_FOCUS = 4`, `COMP_RESIZE = 5`, `COMP_MOVE = 6`, `COMP_SET_TITLE = 7`, `COMP_MINIMIZE = 8`, `COMP_MAXIMIZE = 9`, `COMP_RESTORE = 10`, `COMP_CREATE_WEB_WINDOW = 14`.
   - Frozen Wave 0 addition (non-colliding with `src/os/userlib/ipc_protocol.spl` opcodes `1..15`):
     - `COMP_RESIZE_EVENT: u32 = 16` (exported by `common.window_protocol.compositor_methods`).
2. **Core Resize & Edge Hit-Testing (`src/os/compositor/wm_core.spl`):**
   - `apply_resize(bounds: Rect, edge: i32, delta: Point, min_size: Size) -> Rect`
   - Fixed `EDGE_TOP` invariant: `h = _max_i32(min_h, h - dy)` and `y = old_bottom - h`, keeping `old_bottom = bounds.origin.y + bounds.size.height` anchored on drag-down (`dy > 0` shrinks height, increases `y`), drag-up (`dy < 0` grows height, decreases `y`), and clamp (`h == min_h`).
   - Symmetric `EDGE_LEFT` invariant: `x = x + dx`, `w = old_right - x`, clamping `w = min_w` and `x = old_right - min_w`, keeping `old_right = bounds.origin.x + bounds.size.width` anchored.
3. **Snap Zone Detection & Work-Area Layout (`src/os/compositor/snap.spl`):**
   - `enum SnapZone`: `None_`, `LeftHalf`, `RightHalf`, `TopHalf`, `BottomHalf`, `FullScreen`, `TopLeftQuarter`, `TopRightQuarter`, `BottomLeftQuarter`, `BottomRightQuarter`.
   - `detect_snap_zone(x: i64, y: i64, screen_width: i64, screen_height: i64, threshold: i64) -> SnapZone`:
     - Top corners (`near_left and near_top` / `near_right and near_top`) -> `TopLeftQuarter` / `TopRightQuarter`.
     - Top edge center third (`screen_width / 3 <= x <= (screen_width * 2) / 3`) -> `FullScreen`.
     - Top edge outer bands (`threshold < x < screen_width / 3` or `(screen_width * 2) / 3 < x < screen_width - threshold`) -> `TopHalf`.
   - `compute_snap_layout_in_work_area(zone: SnapZone, work_x: i64, work_y: i64, work_w: i64, work_h: i64) -> WindowLayout`:
     - Computes `TopHalf` (`y: work_y`, `height: usable_h / 2`), `BottomHalf`, `LeftHalf`, `RightHalf`, all four quarters, and `FullScreen` strictly inside `(work_x, work_y, work_w, work_h)` (respecting e.g. a 44px top system bar lane and bottom dock reserve).
   - Backward-compatible `compute_snap_layout(zone: SnapZone, screen_width: i64, screen_height: i64, taskbar_height: i64) -> WindowLayout` delegates to `compute_snap_layout_in_work_area(zone, 0, 0, screen_width, screen_height - taskbar_height)`.
4. **Cursor Shape & Bitmap Pipeline (`src/os/compositor/cursor.spl`):**
   - `enum CursorShape`: `Arrow` (`0`), `IBeam` (`1`), `Hand` (`2`), `ResizeEW` (`3`), `ResizeNS` (`4`), `ResizeNWSE` (`5`), `ResizeNESW` (`6`), `Wait` (`7`).
   - Compatibility constants: `SHAPE_RESIZE_EW = 3`, `SHAPE_RESIZE_NS = 4`, `SHAPE_RESIZE_H = 3`, `SHAPE_RESIZE_V = 4`.
   - `cursor_hotspot(shape: CursorShape) -> CursorHotspot`: valid in-bounds hotspot (`0 <= x < 12`, `0 <= y < 19`) sitting on a filled pixel (`Arrow: (0, 0)`, `Hand: (5, 0)`, `IBeam/Resize*/Wait: (5, 9)`).
   - `cursor_bitmap(shape: CursorShape) -> [u32]`: returns distinct 12x19 (`228`-entry) non-empty `0xFFFFFFFF`/`0` bitmaps for every single `CursorShape` variant.

## 3. Parallel Carbon Lanes & Strict Exclusive File Ownership

### Wave 0 — Protocol + Core/Snap/Cursor Fixes & Plan (`WM-W0`)

| Lane ID | Role | Exact Owned Files (Exclusive) | Deliverables & Gate |
|---|---|---|---|
| `WM-W0` | Protocol + Core/Snap/Cursor Owner | `doc/03_plan/agent_tasks/simpleos_wm_completion_carbon.md`, `src/lib/common/window_protocol/compositor_methods.spl`, `src/os/compositor/wm_core.spl`, `src/os/compositor/snap.spl`, `src/os/compositor/cursor.spl`, `test/01_unit/os/compositor/wm_core_spec.spl`, `test/01_unit/os/compositor/snap_and_tiling_spec.spl`, `test/01_unit/os/compositor/cursor_shape_pipeline_spec.spl`, `test/01_unit/lib/common/window_protocol/compositor_methods_spec.spl` | Frozen `COMP_RESIZE_EVENT = 16`, `EDGE_TOP` sign fix, `SnapZone.TopHalf` + `compute_snap_layout_in_work_area`, 8 distinct `CursorShape` bitmaps/hotspots, all Wave 0 unit specs passing |

### Wave 1 — Parallel Wire, Theme & Compositor Lanes (After `WM-W0` Merges)

| Lane ID | Scope | Exact Owned Files (Exclusive) | Consumed Wave 0 Frozen Contracts | Deliverables & Gate |
|---|---|---|---|---|
| `WM-L1` | IPC Protocol & Client Window Resize/Event Wire | `src/os/userlib/ipc_protocol.spl`, `src/os/userlib/_Window/client_methods.spl`, `src/os/userlib/_Window/client.spl`, `src/os/userlib/_Window/ipc_helpers.spl`, `src/os/services/wm/wm_service_protocol.spl`, `src/os/services/wm/wm_service_core.spl`, `test/01_unit/os/services/wm/` | `COMP_RESIZE_EVENT` | Wire `COMP_RESIZE_EVENT` outbound compositor->client delivery and `WindowClient` resize event dispatch; backward-compatible IPC decode |
| `WM-L2` | Theme Service & Compositor Theme Integration | `src/os/services/theme/theme_service.spl`, `src/os/compositor/simpleos_wm_theme_bootstrap.spl`, `src/os/compositor/host_wm_theme_bootstrap.spl`, `test/01_unit/os/services/theme/` | N/A (theme tokens & subscriber broadcast) | Theme subscriber notifications, live theme switching, and WM chrome token refresh without touching `compositor.spl` |
| `WM-L3` | Compositor Resize, Snap & Cursor Integration | `src/os/compositor/compositor.spl`, `src/os/compositor/wm_action_applier.spl`, `src/os/compositor/wm_action_lifecycle.spl`, `test/01_unit/os/compositor/compositor_*_spec.spl` | `wm_core.apply_resize`, `snap.compute_snap_layout_in_work_area`, `CursorShape` bitmaps/hotspots | Route pointer edge resize through `apply_resize`, snap preview/commit through `compute_snap_layout_in_work_area`, and hover cursor shape updates through `CursorShape` |

### Wave 2 — Desktop Shell & System Acceptance (`WM-L4`, After Wave 1 Merges)

| Lane ID | Scope | Exact Owned Files (Exclusive) | Consumed Wave 0 + Wave 1 Contracts | Deliverables & Gate |
|---|---|---|---|---|
| `WM-L4` | Desktop Shell Integration & End-to-End WM Acceptance | `src/os/desktop/shell.spl`, `src/os/desktop/_DesktopShell/*.spl`, `src/os/desktop/dock.spl`, `src/os/desktop/taskbar_shell.spl`, `src/os/desktop/modern_wm_readiness.spl`, `test/03_system/wm/wm_full_stack_demo_spec.spl`, `test/03_system/wm/wm_window_lifecycle_system_spec.spl`, `test/03_system/wm/wm_input_routing_system_spec.spl` | `WM-W0` + `WM-L1` + `WM-L2` + `WM-L3` | Work-area-aware desktop shell tiling/snapping (44px top bar + dock), live resize events to apps, theme sync, cursor transitions, and passing system specs |

## 4. Acceptance Tests & Verification Policy

1. **Wave 0 (`WM-W0`) Gate (Required Before Wave 1 Fan-Out):**
   - `test/01_unit/os/compositor/wm_core_spec.spl` — `EDGE_TOP` drag-down/drag-up/clamp + `EDGE_LEFT` symmetric anchor/clamp.
   - `test/01_unit/os/compositor/snap_and_tiling_spec.spl` — `SnapZone.TopHalf`, `LeftHalf`, `RightHalf`, `FullScreen`, and `compute_snap_layout_in_work_area` respecting a 44px top lane.
   - `test/01_unit/os/compositor/cursor_shape_pipeline_spec.spl` — all 8 `CursorShape` variants (`Arrow`, `IBeam`, `Hand`, `ResizeNS`, `ResizeEW`, `ResizeNWSE`, `ResizeNESW`, `Wait`) have distinct 12x19 bitmaps and valid in-bounds hotspots.
   - `test/01_unit/os/compositor/layout_manager_spec.spl` — backward compatibility of `LayoutManager` and `compute_snap_layout`.
   - `test/01_unit/lib/common/window_protocol/compositor_methods_spec.spl`, `window_protocol_wire_spec.spl`, `input_translator_spec.spl` — `COMP_RESIZE_EVENT = 16` and existing wire compatibility.
2. **Wave 1 (`WM-L1`, `WM-L2`, `WM-L3`) Gate (Parallel Merge Into `release/1.0.0`):**
   - Zero overlapping file modifications across `WM-L1`, `WM-L2`, `WM-L3`.
   - Unit + integration specs for `wm_service_protocol`, `WindowClient`, `theme_service`, and `compositor` pass independently before merge.
3. **Wave 2 (`WM-L4`) Gate:**
   - Full `test/03_system/wm/` acceptance suite passes against merged `WM-W0` + `WM-L1..L3` contracts.
4. **Repository Hygiene Guards (Every Lane):**
   - `sh scripts/audit/direct-env-runtime-guard.shs --working` and `--staged` pass.
   - `find doc/06_spec -name '*_spec.spl' | wc -l` == `0`.
   - Any new `pub fn` taking primitive arguments carries `#![allow(primitive_api)] # <reason>`.
