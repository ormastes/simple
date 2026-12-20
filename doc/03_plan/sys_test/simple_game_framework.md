# System Test Plan — Simple Game Framework (`std.game`, `std.game2d`, `std.game3d`)

**Date:** 2026-12-06  
**Status:** Active  
**Requirements:** [simple_game_framework.md](../../02_requirements/feature/simple_game_framework.md) · [NFRs](../../02_requirements/nfr/simple_game_framework.md)

| System Spec (`test/03_system/app/game/feature/`) | Generated Manual (`doc/06_spec/03_system/app/game/feature/`) | Requirements Covered | Key Oracles |
|---|---|---|---|
| `installed_cli_spec.spl` | `installed_cli_spec.md` | `REQ-GAME-001` | Empty dir + space path `new`/`test`/`inspect`/`export`, exit 2 on nonempty dir, failing project test propagation |
| `asset_canvas_spec.spl` | `asset_canvas_spec.md` | `REQ-GAME-004` | 2x3 PNG decode + 90° rotated corner pixels, corrupt file error with path, 48 kHz WAV/cue PCM capture |
| `input_devices_spec.spl` | `input_devices_spec.md` | `REQ-GAME-002`, `REQ-GAME-003`, `NFR-GAME-001` | Keyboard/Controller/Touch parity (apex height, landing tick, score), single press edge per tick, Menu context capture |
| `prefab_lifetime_spec.spl` | `prefab_lifetime_spec.md` | `REQ-GAME-005`, `REQ-GAME-006`, `NFR-GAME-002` | Missing dependency/cycle rejection, stale `Handle<T>` on recycled slot, duplicate callback setup error, reopen cleanup |
| `coin_garden_spec.spl` | `coin_garden_spec.md` | `REQ-GAME-007`, `NFR-GAME-001` | Double-collider single claim, checkpoint respawn keeps score, 2-coin early goal locked, 3-coin finish once, multi-rate replay parity |
| `sky_steps_spec.spl` | `sky_steps_spec.md` | `REQ-GAME-008`, `REQ-GAME-009` | Locked finish before `midway`, checkpoint respawn, `rest_deck` resize (5 m → 7 m) raycast & visual edge parity, ceiling/moving platform/camera occlusion, `add_rest_deck` |
| `save_migration_spec.spl` | `save_migration_spec.md` | `REQ-GAME-010`, `NFR-GAME-005` | Interrupted write fallback, monotonic `Revision` rejection, label-rename invariance, `ObjectId` migration |
| `sim_editor_parity_spec.spl` | `sim_editor_parity_spec.md` | `REQ-GAME-011`, `NFR-GAME-001` | CLI vs Play-Here hash/tick/pixel parity, gizmo multi-drag = 1 undo, GLB static+rigged import, reimport override preservation, pre-spawn capability failure |
| `network_session_spec.spl` | `network_session_spec.md` | `REQ-GAME-012` | Loopback two-client concurrent coin claim (1 winner), disconnect/rejoin durable state |
| `profile_closure_spec.spl` | `profile_closure_spec.md` | `REQ-GAME-012`, `NFR-GAME-003`, `NFR-GAME-004` | Minimal starter import closure excludes `editor`/`game_net`, `main.spl` closure zero growth, mixed-dimension rejection |
| `performance_baseline_spec.spl` | `performance_baseline_spec.md` | `REQ-GAME-012`, `NFR-GAME-006` | Warmup + p50/p95/p99 sim/render timings, load time, memory/alloc metrics |
