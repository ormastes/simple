# SPipe Feature State: directx_full_stack

- **Status:** DONE
- **Target Branch:** `release/1.0.0` (plus `ormastes/simple-browser@main` and `ormastes/simple-os@main`)
- **Owner:** DirectX Full-Stack Architecture, Runtime, 2D/3D/Web, Compute Offload & Events Lane
- **Hardware Under Test:** AMD Radeon(TM) 8065S Graphics (Driver 32.0.31041.1004, D3D11/D3D12/DXGI/`d3dcompiler_47.dll`)
- **Stages (PR Sequence):**
  1. PR 1 (`#18660`, MERGED `ced93aa3c9f9`): SPipe Docs + Unified 2D/3D/GPU Offload Interfaces + DirectX Runtime Fixes + GPU Compute Offload Parity (`spl_directx`, `SimpleGpuProviderAbiV1`, `gpu_lane`, portable/lexical compute, `spl_dx3d_*` C ABI)
  2. PR 2 (`#18754`, MERGED `d402638a2662`): DirectX Simple 2D + Simple Web Full Implementation & Optimizations
  3. PR 3 (`#18711`, MERGED `c10ac2d89f58`): DirectX Simple 3D (HLSL emitter, PBR/Shadow/Skybox/PostProcess, Stack A `RhiBackend3D`, Stack B `Engine3D`, `model3d --backend directx`)
  4. PR 4 (`#18799`, MERGED `9c099796d682`): Event Handling & Win32/DirectX Windowing (`spl_winit` HWND/AppKit, lazy `softbuffer`, `GuiRenderer` DirectX, `InputManager` blur/modifiers, `host_gui`, SPipe manuals)
  5. Browser Repo (`ormastes/simple-browser#16`, MERGED `add5753939f3`): DirectX render lane, WARP/software adapter rejection, `cached_strip_backend` provenance, `admit_damage_and_frame_for_backend`, `browser_directx_lane_spec.spl`
  6. Deferred Closure PR A (`work/dx-deferred-win32-evpoll-guides` targeting `release/1.0.0`): Windows `WSAPoll` `rt_event_loop_*` (C runtime + Rust interpreter + `platform_event.spl` + C selfcheck), `winit_sffi` Windows `with_any_thread(true)` + per-window modifiers + IME/text events, `hosted_win32` bounded 256-entry event ring + raw `HWND` getter (C + Rust + interpreter externs + live Win32 selfcheck), `doc/07_guide/ui/directx_full_stack_guide.md`, and `doc/00_llm_process/feature_expert/directx_full_stack/skill.md`
  7. Deferred Closure PR B (`ormastes/simple-os` `work/directx-hosted-win32-20261220` targeting `main`): `HostedWin32Backend` raw `HWND` + bounded event ring accessors and DirectX backend selection in `hosted/hosted_entry.spl`

## SPipe Phase Checklist
- [x] Research (`doc/01_research/local/directx_full_stack.md`)
- [x] Requirements (`doc/02_requirements/feature/directx_full_stack.md`, `doc/02_requirements/nfr/directx_full_stack.md`)
- [x] Architecture (`doc/04_architecture/directx_full_stack.md`)
- [x] Detail Design & Plans (`doc/05_design/directx_full_stack.md`, `doc/03_plan/sys_test/directx_full_stack.md`, `doc/03_plan/agent_tasks/directx_full_stack.md`)
- [x] Implementation Stage 1 (Interfaces + Runtime + Compute Offload — PR #18660 MERGED)
- [x] Implementation Stage 2 (Simple 2D + Simple Web Optimizations — PR #18754 MERGED)
- [x] Implementation Stage 3 (Simple 3D Backend — PR #18711 MERGED)
- [x] Implementation Stage 4 (Events + Win32 Windowing — PR #18799 MERGED)
- [x] Browser Repo Follow-Up (`ormastes/simple-browser#16` MERGED)
- [x] Deferred Item 1 (Windows `WSAPoll` `rt_event_loop_*`, `winit_sffi` `with_any_thread(true)` + modifiers + IME, `hosted_win32` 256-entry ring + raw `HWND`, `ormastes/simple-os` follow-up)
- [x] Deferred Item 2 (`state.md` -> `DONE`, `doc/07_guide/ui/directx_full_stack_guide.md`, `doc/00_llm_process/feature_expert/directx_full_stack/skill.md`)
- [x] System Specs + `doc/06_spec/**/*.md` Manuals (`test/03_system/lib/gpu/directx_full_stack_spec.spl`, `doc/06_spec/03_system/lib/gpu/directx_full_stack_spec.md`, zero `*_spec.spl` in `doc/06_spec`)
- [x] Hardware Verify (AMD Radeon(TM) 8065S Graphics verified across all stages + live Win32 `WSAPoll` & `hosted_win32` ring selfchecks)
