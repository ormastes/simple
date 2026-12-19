# System Test Plan & Agent Task Breakdown: DirectX Full Stack

**Feature ID:** `directx_full_stack`
**Target Release:** `release/1.0.0`

## System Tests (`test/03_system/`)
1. `test/03_system/app/simple_web/feature/gpu_offload_web_directx_first_frame_spec.spl` (REQ-007)
2. `test/03_system/app/ui/feature/directx_2d_web_gui_gpu_offload_spec.spl` (REQ-005, REQ-006, REQ-007)
3. `test/03_system/app/model3d/feature/directx_3d_rendering_spec.spl` (REQ-008, REQ-009)
4. `test/03_system/app/ui/feature/directx_win32_event_handling_spec.spl` (REQ-010, REQ-011, REQ-012)

## Acceptance Verification Gates
- `spl_directx_selftest.exe`, `directx_core_replay_selfcheck.exe`, `directx_core_fence_timestamp_selfcheck.exe`
- `scripts/check/check-directx-submission-abi-windows.cmd`
- Unit + integration + system SSpec specs executed against real AMD Radeon 8065S hardware
- Repo audits (`direct-env-runtime-guard.shs`, `numbered-artifact-guard.shs`, `check-rt-dual-implementation-ratchet.shs`, `check-runtime-link-completeness.shs`, `check-gpu-runnable.shs`, `check-sdn-crc32-sealed.shs`)
- Generated `.md` manuals under `doc/06_spec/03_system/**` with zero `*_spec.spl` under `doc/06_spec/`.
