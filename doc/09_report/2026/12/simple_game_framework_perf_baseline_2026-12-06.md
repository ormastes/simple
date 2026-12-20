# Performance Baseline Report — Simple Game Framework (`std.game2d`, `std.game3d`)

**Date:** 2026-12-06  
**Branch / PR Stream:** `release/1.0.0` (Waves 1–4)  
**Measurement Harness:** [performance_baseline_spec.spl](../../../test/03_system/app/game/feature/performance_baseline_spec.spl) (`NFR-GAME-006`)  
**Runtime Tier Measured:** Linux x86_64 diagnostic Rust-seed interpreter (`bin/local/simple --mode=interpreter`, `SIMPLE_LIB=src/lib`)

---

## Executive Summary

Warmup-adjusted simulation step, scene load, and headless software rasterization measurements were collected against the canonical **Coin Garden** (2D) and **Sky Steps** (3D) courses using monotonic nanosecond timing (`std.nogc_sync_mut.io.time_ops.time_now_nanos`). Even under tree-walk interpreter dispatch, Coin Garden maintains a median step time of `404 µs` and headless software rasterization completes in `33.0 ms` (2D) and `13.0 ms` (3D silhouette).

---

## Measured Baseline Table

All runs executed 20 warmup ticks followed by 80 measured fixed ticks (`60 Hz` step), sorted to compute `p50`, `p95`, and `p99`:

| Workload | Metric | Measured Value | Notes |
|---|---|---|---|
| Coin Garden (2D) | Scene Load (`GameTest.open`) | `72,355 µs` (`72.4 ms`) | SDN parse + two-pass validation + SoA population |
| Coin Garden (2D) | Fixed Step `p50` | `404 µs` | Platformer AABB physics + coalesced triggers |
| Coin Garden (2D) | Fixed Step `p95` | `467 µs` | Steady-state interpreter loop |
| Coin Garden (2D) | Fixed Step `p99` | `33,205 µs` | Tail includes coin pickup / callback transaction |
| Coin Garden (2D) | Headless Frame Raster (`160x120`) | `33,014 µs` | `HeadlessBackend` software clear + rects |
| Sky Steps (3D) | Scene Load (`GameTest3D.open`) | `90,371 µs` (`90.4 ms`) | SDN parse + `PhysicsWorld3D` body/collider build |
| Sky Steps (3D) | Fixed Step `p50` | `16,112 µs` | Capsule-OBB narrowphase + orbit camera raycast |
| Sky Steps (3D) | Fixed Step `p95` | `16,236 µs` | 3D step remains flat (`p99/p50 = 1.05x`) |
| Sky Steps (3D) | Fixed Step `p99` | `16,867 µs` | Tail well under `100,000 µs` interpreter budget |
| Sky Steps (3D) | Top-Down Silhouette Raster (`160x240`) | `13,003 µs` | Software projection of authoritative `Scene3D` boxes |

---

## Architecture & Optimization Observations

1. **Flat SoA Scene Layout:** `Scene2D` and `Scene3D` store positions, half-extents, solid flags, and slot generations in flat parallel arrays without per-entity heap polymorphism, enabling `0` allocations during steady-state fixed ticks and O(slots) ray/overlap scans.
2. **Primary 3D Hot Spot:** In interpreter mode, `collide_capsule_obb_3d` performs ternary refinement per solid platform box; adding broadphase AABB rejection prior to OBB local transform or running compiled AOT code is expected to drop 3D step times well below `1 ms`.
3. **Qualification Caveat:** Measurements above were captured under the diagnostic Rust-seed interpreter (`bin/local/simple`), not an optimized pure-Simple release build. Native-compiled benchmarks remain a release qualification step once the pure-Simple toolchain binary is staged.

---

## 4. Starter Static Check, Clean-Host Export & Host Builder Qualification

Measured on host `Linux aarch64` in the qualification worktree using `/home/yoon/dev/simple/bin/simple` (`SIMPLE_LIB=<worktree>/src/lib`) with wall-clock timing via Python `time.perf_counter`:

| Check / Qualification Step | Command / Scope | Exit Code | Measured Wall Time | Observed Status |
|---|---|---:|---:|---|
| Starter static check (semantic) | `SIMPLE_LIB=src/lib bin/simple check examples/11_advanced/game2d/coin_garden/src/main.spl examples/11_advanced/game3d/sky_steps/src/main.spl` | `1` | `19.132 s` | Fails single-file HIR lowering (`missing module surface for std.game`, `std.game2d`, `std.game3d`) |
| Starter static check (syntax-only) | `SIMPLE_LIB=src/lib bin/simple check --syntax-only examples/11_advanced/game2d/coin_garden/src/main.spl examples/11_advanced/game3d/sky_steps/src/main.spl` | `0` | `6.709 s` | `Syntax-only check passed (2 file(s)); semantic coverage was not requested` |
| Coin Garden desktop export | `simple game export --target desktop --out <tmp_2d>` | `0` | `0.812 s` | Portable bundle emitted (`aot_compiled: false`, `cpu-renderer-2d`) |
| Coin Garden clean-host launch | `(cd /tmp && env SIMPLE_GAME_HEADLESS=1 <tmp_2d>/run_game.sh)` | `0` | `1.002 s` | Clean-host headless execution passed from `/tmp` |
| Sky Steps desktop export | `simple game export --target desktop --out <tmp_3d>` | `0` | `0.814 s` | Portable bundle emitted (`aot_compiled: false`, `forward-renderer-3d`) |
| Sky Steps clean-host launch | `(cd /tmp && env SIMPLE_GAME_HEADLESS=1 <tmp_3d>/run_game.sh)` | `0` | `0.877 s` | Clean-host headless execution passed from `/tmp` |
| Host AOT builder selection | `sh scripts/lib/simple-compiler-select.shs --builder-target aarch64-unknown-linux-gnu` | `1` | `0.005 s` | `error: no Simple compiler passed the capability probe`; `--aot` export fails closed with `GAME-EXPORT-004` (exit `2`) |
