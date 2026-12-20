# SPipe Feature State: directx_full_stack

- **Status:** IN_PROGRESS
- **Target Branch:** `release/1.0.0`
- **Owner:** DirectX Full-Stack Architecture, Runtime, 2D/3D/Web, Compute Offload & Events Lane
- **Hardware Under Test:** AMD Radeon(TM) 8065S Graphics (Driver 32.0.31041.1004, D3D11/D3D12/DXGI/`d3dcompiler_47.dll`)
- **Stages (PR Sequence targeting `release/1.0.0`):**
  1. PR 1 (`#18660`, MERGED `ced93aa3c9f9`): SPipe Docs + Unified 2D/3D/GPU Offload Interfaces + DirectX Runtime Fixes + GPU Compute Offload Parity (`spl_directx`, `SimpleGpuProviderAbiV1`, `gpu_lane`, portable/lexical compute, `spl_dx3d_*` C ABI)
  2. PR 2 (`#18754`, MERGED `d402638a2662`): DirectX Simple 2D + Simple Web Full Implementation & Optimizations
  3. PR 3 (`#18711`, MERGED `c10ac2d89f58`): DirectX Simple 3D (HLSL emitter, PBR/Shadow/Skybox/PostProcess, Stack A `RhiBackend3D`, Stack B `Engine3D`, `model3d --backend directx`)
  4. PR 4 (`work/dx-stage4-events-win32-spipe-close`, current PR): Event Handling & Win32/DirectX Windowing (`spl_winit` HWND/AppKit, lazy `softbuffer`, `GuiRenderer` DirectX, `InputManager` blur/modifiers, `host_gui`, SPipe manuals)

## SPipe Phase Checklist
- [x] Research (`doc/01_research/local/directx_full_stack.md`)
- [x] Requirements (`doc/02_requirements/feature/directx_full_stack.md`, `doc/02_requirements/nfr/directx_full_stack.md`)
- [x] Architecture (`doc/04_architecture/directx_full_stack.md`)
- [x] Detail Design & Plans (`doc/05_design/directx_full_stack.md`, `doc/03_plan/sys_test/directx_full_stack.md`, `doc/03_plan/agent_tasks/directx_full_stack.md`)
- [x] Implementation Stage 1 (Interfaces + Runtime + Compute Offload — PR #18660 MERGED)
- [x] Implementation Stage 2 (Simple 2D + Simple Web Optimizations — PR #18754 MERGED)
- [x] Implementation Stage 3 (Simple 3D Backend — PR #18711 MERGED)
- [~] Implementation Stage 4 (Events + Win32 Windowing — implemented: `spl_winit` Win32/AppKit handles, lazy `softbuffer`, per-window mods + blur clear, `EVENT_IME_PREEDIT=12`, raw `+up` wheel parity; `GuiRenderer` pinned DXGI HWND/dirty-present/UTF-8+C0 filter+boundary truncation; `window_winit` zero unbacked externs; `window_sffi` SDL2 window/text; `InputManager` blur/modifiers; `host_gui` single `+down` flip. Remaining unimplemented REQ-011/REQ-012 items: Windows WSAPoll/IOCP `rt_event_loop_poll`, `winit_sffi_thread.rs` `with_any_thread(true)`, `hosted_win32` event ring, frozen `src/app/browser` & `src/os` bridges)
- [x] System Specs + `doc/06_spec/**/*.md` Manuals (`test/03_system/lib/gpu/directx_full_stack_spec.spl` behavioral + static ABI contracts, `doc/06_spec/03_system/lib/gpu/directx_full_stack_spec.md`, zero `*_spec.spl` in `doc/06_spec`)
- [ ] Knowledge Update AC (`doc/07_guide/`, `doc/00_llm_process/feature_expert/` — deferred follow-up)
- [x] Hardware Verify (AMD Radeon(TM) 8065S Graphics verified across all 4 stages: Stage 1 compute, Stage 2 36/36 HLSL CS 5.0 shaders, Stage 3 10/10 VS/PS + 1/1 CS 5.0 + BGRA red + instanced translation, Stage 4 Win32 HWND + DXGI dirty swapchain + events)
