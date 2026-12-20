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
| `NFR-GAME-007` | **Viewport & Zero-Readback Composition:** Simple Web shell binds owned viewport slot(s) with explicit surface generations and completion tokens; stale generations and unready GPU leases are rejected; same-device Vulkan presentation avoids full-frame GPU readback. | `viewport_slot_spec.spl`, `web_window_shell_spec.spl` |
| `NFR-GAME-008` | **Accessibility & Studio Chrome (`gui_guide.md`):** WCAG 2.2 AA contrast floor (`>= 4.5:1` regular text, `>= 7.0:1` primary chrome, `>= 3.0:1` controls), `>= 44×44` CSS px primary touch targets, 200% text scaling, geometric capsule window controls (`─`, `□`, `×`), zero third-party trademarks or traffic lights, and `<= 60ms` reduced motion. | `web_window_shell_spec.spl` |
| `NFR-GAME-009` | **Event Admission & Parity:** OS input is admitted once with monotonic sequence and generation; non-coalescible edges live in a reserved lane with explicit overflow cancel/resync; CPU, SIMD, and qualified GPU pickers match target ID, handler ID, order, and commit outcome. | `event_routing_picking_spec.spl`, `swarm_garden_spec.spl` |
| `NFR-GAME-010` | **Frame Pacing & Recovery Targets:** 60 Hz desktop simulation target; Software Desktop 1280×720 2D 60 fps / 3D 30 fps; Vulkan Standard 1080p 60 fps; native fixed-tick goals p95 `<= 4ms`, p99 `<= 8ms`; recoverable GPU device loss falls back to a usable software frame within `<= 2s`. | `web_window_shell_spec.spl`, `performance_baseline_spec.spl`, `swarm_garden_spec.spl` |
