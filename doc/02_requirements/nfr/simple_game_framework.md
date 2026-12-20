# Non-Functional Requirements — Simple Game Framework

**Date:** 2026-12-06  
**Status:** Active  
**Related Feature Requirements:** [simple_game_framework.md](../feature/simple_game_framework.md)

| ID | Target | Verification Mechanism |
|---|---|---|
| `NFR-GAME-001` | **Determinism:** Identical tick-indexed `ActionFrame` inputs and initial RNG seed produce identical semantic snapshots, claim sequences, and CPU framebuffer hashes across presentation rates and between CLI headless and editor Play-Here hosts. | `input_devices_spec.spl`, `coin_garden_spec.spl`, `sim_editor_parity_spec.spl` |
| `NFR-GAME-002` | **Memory & Lifetime Safety:** Stale `Handle<T>`, cross-world handles, recycled node slots, and expired post-await callback tokens fail closed; prefab teardown restores baseline subscription and entity counts. | `prefab_lifetime_spec.spl` |
| `NFR-GAME-003` | **Profile & Link Isolation:** Minimal 2D/3D starter binaries exclude `editor`, `game_net`, and unused GPU providers; compiler `main.spl` / `bootstrap_main.spl` gain zero dependencies from `common/game`, `game2d`, `game3d`, `editor`, or `game_net`. | `profile_closure_spec.spl` |
| `NFR-GAME-004` | **Carbon Pack DAG & Env Facade Compliance:** `scripts/build/build-carbon-libs.shs --check-versions` passes with 0 cycles; `scripts/audit/direct-env-runtime-guard.shs` passes; `scripts/check/check-primitive-api-added.shs` adds zero bare primitive public APIs. | Pre-push gates + `profile_closure_spec.spl` |
| `NFR-GAME-005` | **Atomic Crash-Safe Persistence:** Interrupted `SaveSlot` writes leave prior committed state readable; monotonic `Revision` guards reject stale completions. | `save_migration_spec.spl` |
| `NFR-GAME-006` | **Performance Baseline:** Repeated-platform 2D/3D benchmark with animated character records warm-up p50/p95/p99 simulation and render timings, load time, and peak allocation/RSS counters in SDN + report form. | `performance_baseline_spec.spl` + `doc/09_report/2026/12/simple_game_framework_perf_baseline_2026-12-06.md` |
