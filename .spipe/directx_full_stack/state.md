# SPipe Feature State: directx_full_stack

- **Status:** IN_PROGRESS
- **Target Branch:** `release/1.0.0`
- **Owner:** DirectX Full-Stack Architecture, Runtime, 2D/3D/Web, Compute Offload & Events Lane
- **Hardware Under Test:** AMD Radeon(TM) 8065S Graphics (Driver 32.0.31041.1004, D3D11/D3D12/DXGI/`d3dcompiler_47.dll`)
- **Stages (PR Sequence targeting `release/1.0.0`):**
  1. PR 1 (`work/dx-stage1-interfaces-runtime-compute`): SPipe Docs + Unified 2D/3D/GPU Offload Interfaces + DirectX Runtime Fixes + GPU Compute Offload Parity (`spl_directx`, `SimpleGpuProviderAbiV1`, `gpu_lane`, portable/lexical compute, `spl_dx3d_*` C ABI)
  2. PR 2 (`work/dx-stage2-2d-web-opt`): DirectX Simple 2D + Simple Web Full Implementation & Optimizations
  3. PR 3 (`work/dx-stage3-3d-engine`): DirectX Simple 3D (HLSL emitter, PBR/Shadow/Skybox/PostProcess, Stack A `RhiBackend3D`, Stack B `Engine3D`, `model3d --backend directx`)
  4. PR 4 (`work/dx-stage4-events-win32-spipe-close`): Event Handling & Win32/DirectX Windowing (`spl_winit` HWND, `GuiRenderer` DirectX, `winit_sffi`, Windows WSAPoll/IOCP `rt_event_loop_poll`, `hosted_win32`, `InputManager`/App bridges, SPipe manuals, knowledge update)

## SPipe Phase Checklist
- [x] Research (`doc/01_research/local/directx_full_stack.md`)
- [x] Requirements (`doc/02_requirements/feature/directx_full_stack.md`, `doc/02_requirements/nfr/directx_full_stack.md`)
- [x] Architecture (`doc/04_architecture/directx_full_stack.md`)
- [x] Detail Design & Plans (`doc/05_design/directx_full_stack.md`, `doc/03_plan/sys_test/directx_full_stack.md`, `doc/03_plan/agent_tasks/directx_full_stack.md`)
- [ ] Implementation Stage 1 (Interfaces + Runtime + Compute Offload)
- [ ] Implementation Stage 2 (Simple 2D + Simple Web Optimizations)
- [ ] Implementation Stage 3 (Simple 3D Backend)
- [ ] Implementation Stage 4 (Events + Win32 Windowing)
- [ ] System Specs + `doc/06_spec/**/*.md` Manuals (zero `*_spec.spl` in `doc/06_spec`)
- [ ] Knowledge Update AC (`doc/07_guide/`, `doc/00_llm_process/feature_expert/`)
- [ ] Hardware Verify (`PASS` on AMD Radeon 8065S) & All Repo Audits (`PASS`)
