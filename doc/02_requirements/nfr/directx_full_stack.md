# Non-Functional Requirements: DirectX Full Stack

**Feature ID:** `directx_full_stack`
**Target Release:** `release/1.0.0`

- **NFR-001 (Real GPU Hardware Evidence):** All DirectX compute, 2D, 3D, Web, and swapchain verification specs must execute against real `spl_directx.dll` + AMD Radeon 8065S hardware and validate pixel/buffer outputs via genuine GPU readback or DXGI swapchain presentation (zero synthetic handles, zero CPU mirror spoofing).
- **NFR-002 (Host Memory Overhead):** Lazy `SoftwareBackend` initialization eliminates the eager 33.2 MB host allocation per 4K `DirectXBackend` surface when no CPU fallback occurs.
- **NFR-003 (Zero-Copy / Low-Latency Presentation & Readback):** Steady-state windowed frames submit via `dx_sffi_run_packed_frame` / `spl_dx3d_execute_command_stream` + DXGI `Present1` without per-frame full-surface CPU readback (`readback_count == 0` in direct-present mode).
- **NFR-004 (Event Pump Latency):** Non-blocking event draining (`pump_once(0)`) eliminates the 1 ms/event polling penalty in `spl_winit` burst input processing, and UTF-8 / CJK IME preedit+commit strings pass end-to-end without byte truncation or ASCII stripping.
- **NFR-005 (Dual-Implementation & Security/Audit Compliance):** Every runtime change passes `check-rt-dual-implementation-ratchet.shs`, `direct-env-runtime-guard.shs`, `numbered-artifact-guard.shs`, `check-runtime-link-completeness.shs`, `check-gpu-runnable.shs`, `check-sdn-crc32-sealed.shs`, and `check-directx-submission-abi-windows.cmd`.
- **NFR-006 (SPipe Manual & Spec Hygiene):** Zero `*_spec.spl` files under `doc/06_spec/`; all new SPipe system tests have generated `.md` manuals and zero placeholder assertions (`pass_todo`, `expect(true).to_equal(true)`).
