# Simple Game Framework — Author Getting Started Guide

**SDK Packages:** `std.game`, `std.game2d`, `std.game3d`, `std.game_net`  
**First-Party Examples:** [Coin Garden (2D)](../../../../examples/11_advanced/game2d/coin_garden/src/main.spl) · [Sky Steps (3D)](../../../../examples/11_advanced/game3d/sky_steps/src/main.spl)

---

## 1. Create and Run a Project Outside the Compiler Checkout

```bash
# Scaffold a 2D platformer or 3D obstacle course anywhere on disk
simple game new my-coin-garden --template platformer-2d
cd my-coin-garden

# Validate game.sdn + course.sdn before launch
simple game inspect scene

# Run headless automated tests and standalone desktop export
simple game test --headless
simple game export --target desktop --out dist/desktop
```

For headless automated smoke runs of a starter `src/main.spl`, set:
```bash
SIMPLE_GAME_HEADLESS=1 SIMPLE_GAME_MAX_FRAMES=5 simple run src/main.spl
```

How a run of `Game2D` or `Game3D` ends:

| Start | Window | Ends |
|---|---|---|
| `run()` with no limit, or `run_with_mode(profile, GameRunMode.Interactive)` | required; error `GAME-WINDOW-001` if it cannot open | window close, `request_quit()`, or the shell `Quit` command |
| `run_with_mode(profile, GameRunMode.Headless(frames, watchdog_ms))` | never opened | after `frames`, or error `GAME-RUN-002` when the watchdog time has passed |
| `SIMPLE_GAME_HEADLESS=1` | never opened | after `SIMPLE_GAME_MAX_FRAMES` frames, or one frame if unset; watchdog of 10 minutes |
| `SIMPLE_GAME_MAX_FRAMES=n` alone, or `run_with_profile(profile, n)` | opened if `DISPLAY` or `WAYLAND_DISPLAY` is set, else offscreen | after `n` frames or window close |

The watchdog is checked between frames. It cannot stop a callback that never returns.

In a windowed run, game callbacks can read `game.input` (`TickInput`): the keys and mouse buttons
held, pressed and released in the current tick, and the pointer position in viewport pixels.
A press or release appears in one tick only. Losing window focus releases everything held.
The mouse wheel is not reported, and the window provider sends no key code for Shift.

---

## 2. Shared Author Contracts (`std.game`)

All gameplay rules use pure-Simple typed wrappers in `std.game`:
- **Identity & Handles:** `WorldId`, `SceneAssetId`, `ObjectId`, `GameHandle<T>` (generational + world-checked).
- **Units & Validation:** `Size2.metres(w, h)`, `Size3.metres(w, h, d)`, `Placement2.at_metres(x, y)`, `Placement3.at_metres(x, y, z)`, `Points`, `Revision`.
- **Input Actions:** `ActionFrame` (`action_frame_from_keyboard`, `action_frame_from_controller`, `action_frame_from_touch`) and `InputContext.{Gameplay, Menu}`.
- **Transactional Callbacks:** `Player`, `Pickup`, `Checkpoint`, `Goal` backed by `CallbackTxBox` (single-frame expiry + atomic claims).

---

## 3. Writing a 2D Course (`std.game2d`)

`simple game new --template platformer-2d` writes this starter code to `src/main.spl`. The part that
opens and runs the game is left out here:

```simple
use std.game.{GameError, Player, Pickup, Checkpoint, Goal}
use std.game2d.{Game2D}

fn collect_coin(player: Player, coin: Pickup):
    if coin.claim(player):
        player.score.add(1)

fn record_checkpoint(player: Player, mark: Checkpoint):
    val _ = player.checkpoints.activate(mark)

fn finish_course(player: Player, goal: Goal):
    if player.score.value() >= 3:
        player.finish(goal)
```

The `src/main.spl` of the Coin Garden and Sky Steps examples is not this starter code. It starts the title
games Terrace Sluice and Gale Gantry (`src/app/game_suite/`), which add menus, restart and quit. Known limits:
- The menus are not drawn. The focused button is named in the window header.
- In a window the menus take keyboard input only.
- The lift and the cargo do not move the platforms the player stands on, and the valve is not needed to finish.

For custom canvas rendering:
- Load real decoded PNG/JPEG/WebP/PPM images with `Image.load(path)` and draw rotated sprites with `canvas.draw_transformed(img, Transform2D(...))`.
- Load validated WAV audio with `Sound.new(path)` or procedural `"cue:*"` cues and call `play(sound)`.
- Save progress crash-safely via `SaveSlot.open(path)` + `SaveSlot.commit(state)`.

---

## 4. Writing a 3D Obstacle Course (`std.game3d`)

`Game3D` couples one authoritative `PhysicsWorld3D` (including `collide_capsule_obb_3d`, `raycast_world3d`, and `sweep_capsule_world3d`) with `Scene3D`, `CharacterMotor3D`, and `CameraRig3D`:
- Resizing or spawning a `Platform3D` updates both collision geometry and visual bounds from the same `Size3`.
- `Goal3D` supports `requires_checkpoint` (e.g. `midway` in Sky Steps).
- Falling below `manifest.fall_below` invalidates the previous character `GameHandle` and respawns cleanly at the active checkpoint.

---

## 5. Editor Preview, GLB v2 & Loopback Multiplayer

- **Editor Play-Here:** `EditorSceneDocument.open(path)` + `play_here_start()` guarantees hash and tick parity with `GameTest` without dirtying the authored document on stop; `begin_gizmo_drag` / `update_gizmo_drag` / `end_gizmo_drag` coalesces multi-frame drags into one undo entry.
- **GLB v2 Subset:** `parse_glb_minimal` imports static meshes and up to 1 rigged skin/clip, rejecting unsupported extensions before spawn with file and node paths, while `reimport_glb_preserving_overrides` keeps `ObjectId` placement and material overrides.
- **Loopback Netcode:** `AuthoritativeSession.host(manifest_path, seed, latency_ms, jitter_ms)` arbiters concurrent coin claims to a single winner and preserves state across `disconnect` / `rejoin`.
