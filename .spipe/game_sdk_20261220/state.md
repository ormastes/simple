# SPipe State — Simple Game SDK, Web Windows & 8-Game Suite (2026-12-20)

- **Branch line:** `release/1.0.0`
- **Source baseline:** `e57e3babfb2` (plan authored against `375607789974`)
- **Plan:** `doc/03_plan/app/game_platform/simple_game_sdk_web_windows_implementation_plan_2026-12-20.md`
- **Benchmark audit:** `doc/09_report/2026/12/simple_game_sdk_benchmark_and_coverage_audit_2026-12-20.md`
- **Design:** `doc/05_design/app/game_platform/simple_game_sdk_web_windows_design_2026-12-20.md`
- **Requirements:** `REQ-GAME-013`..`REQ-GAME-024`, `NFR-GAME-007`..`NFR-GAME-010`

## Milestones

| Milestone | Status | Notes |
|---|---|---|
| M1 (Wave 0) — Docs, SPipe reqs/arch/design, Viewport Slot, Render Provider, Simple Web Shell | `done` | Merged PR #18698 (`c6112be2394`) |
| M2 (Wave 1–2) — Event routing, picking, audio bus, replay/diag, A19–A24 mechanics, host & Studio Play-Here hardening | `done` | Merged PR #18704 (`0a6dc034ed3`) |
| M3 (Wave 3–4) — Games G1–G4 + category benchmark exercises & standalone examples | `done` | Merged PR #18709 (`d51bbbb7611`) |
| M4 (Wave 5) — G5–G8, release matrix spec, qualification report & SDN receipt | `done` | Merged PR #18712 (`62e327df90a` / `ae2620049ea`) |
| Tracking DB sync — Bug shard, 5 v2 TODOs, Studio gaps closure | `done` | Merged PR #18729 (`4ef0a210a38`); Bug `game_sdk_live_web_window_and_vulkan_present_2026-12-20`; TODOs `1571`–`1575` |
| Parallel Lanes 1–4 — Live Vulkan host, Studio Play-Here, Public Catalog/Export, Perf/Soak/RC.74 | `done` | PR #18741 (`b4ca015cda2`), #18742 (`d1f5b4c6e59`), #18743 (`5330534d1b5`), #18746 (`1cd078e9a27`); Studio gaps 2/3/4/6 all fixed |

## Host Environment Notes
- Linux `aarch64` (`spark-f0ce`), Vulkan 1.4.312 (`NVIDIA GB10`) + `llvmpipe` (1.4.318).
- Local `bin/simple` is the Rust bootstrap seed (`v1.0.0-rc.1`). Pure-Simple `bin/release/` compiler is not deployed in this checkout; native AOT / physical desktop window / Unreal 5.9 parity claims remain labelled `Proposed target` / `Blocked` until measured on admitted builds.
