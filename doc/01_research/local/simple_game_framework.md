# Local Research — Simple Game Framework (`std.game`, `std.game2d`, `std.game3d`)

**Date:** 2026-12-06  
**Branch / Commit:** `release/1.0.0` at `441ed5615e7`  
**Related Plan:** [simple_game_framework_carbon_review_replan_2026-12-06.md](../../03_plan/app/game_platform/simple_game_framework_carbon_review_replan_2026-12-06.md)

## 1. Audited Live Modules & Gaps

1. **CLI (`src/app/game/{main,new,run,test,inspect}.spl`):**
   - `new.spl` copies repository-relative `examples/11_advanced/game2d/hello/main.spl` or emits a stub; uses local `extern fn rt_dir_create` / `rt_file_read_text`.
   - `run.spl` runs relative `bin/simple` and ignores `simple.toml` `[entry] main`.
   - `test.spl` hardcodes `test/03_system/game2d_*_spec.spl` (missing `engine/` subdirectory and user project `test/` discovery).
   - `inspect.spl` only reads `data/assets.sdn` and declares `extern fn rt_file_read_text` + `rt_dir_list`.
   - No `export` subcommand exists.

2. **`std.game2d` (`src/lib/nogc_sync_mut/game2d/` + `nogc_async_mut/game2d/`):**
   - `app/run.spl` calls `driver.step(app, backend, snapshot, 16_666_667)` once and exits in both windowed and headless paths.
   - `input/api.spl` stores a single module-level `_current: InputSnapshot`.
   - `render/image.spl` builds zero-size `Image` stubs with `TextureId.invalid()`; `render/canvas.spl` ignores `Transform2D.rotation` and aborts via `1 / 0` on null images.
   - `audio/__init__.spl` `play()` returns `Err(AudioError.backend_missing())`; `game2d/__init__.spl` `sound()` calls nonexistent `Sound.new` / `Sound.null`.
   - Meanwhile `src/lib/common/image/{image_decode,png_decode,png_encode,jpeg_decode,ppm_decode,webp_decode}.spl`, `src/lib/common/audio/{wav_decode,wav_encode}.spl`, and `src/lib/nogc_sync_mut/engine/audio/sound_engine.spl` already exist and provide real pure-Simple decoding and deterministic 48 kHz stereo PCM mixing.

3. **`std.game3d` & 3D Engine (`src/lib/nogc_sync_mut/engine/`, `nogc_async_mut/game3d/`):**
   - `Engine3D`, `NodeStore3D`, `ComponentRegistry3D`, `GameLoop3D`, `ForwardRenderer3D`, and `PhysicsWorld3D` exist (`world3d.spl` uses `SolverBodyStore3D`, `ContactConstraint3DSoA`, `ContactPairTracker3D`, `ConstraintBatch` AoSoA).
   - `NodeStore3D.destroy_node` reparents children instead of tearing down an owned prefab subtree.
   - `world3d.spl` only dispatches sphere–sphere, AABB–AABB, and sphere–AABB; capsule–box (including rotated ramps), capsule–plane, depenetration, kinematic carry, filtered `raycast`/`sweep_capsule`, and sensor flags are missing.
   - `engine/physics/simple/world3d.spl` is a duplicate alternate world where capsule–box falls through.

4. **Profile Ownership & Carbon Packs (`config/build/carbon_lib_packs.sdn`):**
   - `simple_nogc_sync_mut` and `simple_nogc_async_mut` are sibling packs with zero dependency edge between them, yet `nogc_async_mut/game2d` (30/33 files) and `nogc_async_mut/engine` (81/191 files) forward back to `nogc_sync_mut.*`.
   - New shared pure contracts belong in `src/lib/common/game/` (`simple_common`), reusing `std.common.engine.{ids,units,math2d,math3d,rect,color}` and `std.common.sdn`.
