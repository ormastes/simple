# Carbon Zero-Diff Host & SimpleOS Window Manager Unification Plan via Performance-Oriented SOSIX (2026-12-27)

- **Date:** 2026-12-27
- **Target Branch:** `ormastes/simple` `release/1.0.0` (with lockstep forward-port to `ormastes/simple-os` `main` under `Allow-Frozen-Legacy-Update: simple-os`)
- **Planning Worktree / Branch:** `work/rel100-carbon-wm-sosix-unify-plan` (base `9850e582355` on `release/1.0.0`)
- **Status:** Canonical Execution Plan (Waves A–D)
- **Upstream Architecture & Plan Authorities:**
  - `doc/04_architecture/ui/simple_web_to_simple_2d_layering_2026-12-27.md` (PR `#21539` — Enforced 2-Layer `Simple Web -> Simple 2D -> {vulkan, metal, cpu, simd}` Contract)
  - `doc/03_plan/ui/web_gui_theme_carbon_plan_2026-12-26.md` (Master Carbon Web/GUI & Four-Theme Wave Matrix)
  - `doc/07_guide/ui/gui_guide.md` & `doc/07_guide/ui/icon_guide.md` (Carbon 20+10 Aesthetic & Ergonomic Rubric)

> [!IMPORTANT]
> **Zero-Diff Single-WM Mandate:** Host WM (macOS, Linux, Windows, \*BSD) and SimpleOS WM (`x86_64`, `arm64`, `riscv64`) MUST execute **the exact same Window Manager source files (`0` separate host WM `.spl` files)**. All operating-system, windowing, kernel, DMA/shared-memory, process-launch, and hardware I/O differences live **100% behind the performance-oriented SOSIX boundary (`os.sosix.*`)**. Inside WM code, host vs. SimpleOS divergence is restricted to **at most 2–4 optional runtime policy lines** hydrated from `SosixHostConfigurationSnapshot`.

---

## 1. Pillar 1 — Zero Separate WM Files Invariant

### 1.1 Architectural Invariant

1. **One Shared WM Codebase Across Every Target:**
   - A single unified WM implementation (`src/os/compositor/compositor.spl` + `src/os/desktop/shell.spl` + pure scene/layout/theme owners in `src/lib/common/ui/**` and `src/lib/nogc_async_mut/wm/**`) runs identically on:
     - **Host Desktops:** macOS (`aarch64` / `x86_64` Cocoa + Metal), Linux (`x86_64` / `aarch64` Wayland/X11 + RADV/Mesa Vulkan), Windows (`x86_64` / `aarch64` Win32 + Vulkan), and FreeBSD.
     - **SimpleOS Baremetal & QEMU:** `x86_64` (BGA / GOP / VirtIO-GPU), `arm64` (VirtIO-GPU / ramfb), and `riscv64` (ramfb / VirtIO-GPU).
2. **Zero Separate Host WM Source Files:**
   - All four parallel host WM forks (`host_compositor_core.spl`, `hosted_entry.spl`, `wm_desktop_live.spl` mock WM core, and `simple_gui_hosted_wm.spl`) plus the split theme bootstrap pair (`host_wm_theme_bootstrap.spl` vs. `simpleos_wm_theme_bootstrap.spl`) are retired and deleted once their unique capabilities (async present fencing, external child content slots, Retina `@2x` scaling, and outer CSD window framing) are folded behind SOSIX and the single shared WM.
3. **At Most 2–4 Optional Policy Lines Inside WM:**
   - The unified WM contains **zero `@when(os=...)` blocks**, **zero `detect_os()` branches**, **zero `os.kernel.*` imports**, and **zero host toolkit (`GuiRenderer` / `rt_winit_*`) calls**.
   - Target-specific UX policy reduces to a 4-field scalar `WmPlatformVariation` record hydrated once at boot from `SosixHostConfigurationSnapshot`:

```spl
pub struct WmPlatformVariation:
    # Optional outer CSD frame controls when running inside a windowed host OS
    # desktop; false on baremetal SimpleOS scanout and fullscreen host mode.
    host_outer_csd: bool
    # Initial GPU/2D backend hint from SosixHostConfigurationSnapshot.gpu_backend
    # ("auto" -> Simple 2D core probe across vulkan, metal, simd, cpu).
    initial_2d_backend_hint: text
    # Canonical initial theme ("liquid_light" system-wide default unless overridden).
    initial_theme_id: text
    # Initial physical-to-logical scale in milli-units (1000 = 1x, 2000 = @2x Retina).
    initial_scale_milli: u32

pub fn wm_platform_variation_from_sosix(
    cfg: SosixHostConfigurationSnapshot,
    display: SosixHostDisplaySnapshot
) -> WmPlatformVariation:
    WmPlatformVariation(
        host_outer_csd: cfg.display_backend == "cocoa-windowed" or cfg.display_backend == "win32-windowed" or cfg.display_backend == "wayland-windowed",
        initial_2d_backend_hint: if cfg.gpu_backend != "": cfg.gpu_backend else: "auto",
        initial_theme_id: "liquid_light",
        initial_scale_milli: if display.scale_milli > 0u32: display.scale_milli else: 1000u32
    )
```

### 1.2 Baseline LOC Audit (`9850e582355`) & Collapse to `0` Diff WM Files

Inspection of `/Users/ormastes/work/rel100-pure-simple-examples` at `9850e582355` shows why ~`9,800` LOC of duplicated WM logic accumulated across four separate host WM implementations — each fork re-implemented window lists, z-order, hit-testing, titlebar buttons, dock/taskbar layout, theme switching, and frame pacing around a different I/O seam instead of routing through SOSIX:

| File Path | Exact LOC (`9850e582355`) | Current Role & Primary Symbols | Root Cause of Duplication | Target Unified Disposition (Wave C) |
|---|---:|---|---|---|
| `src/os/compositor/compositor.spl` | `2,964` | SimpleOS runtime compositor (`Compositor`, `WindowSurface`, `WM_COMPOSITOR_MAX_WINDOWS = 256`) | Hardcoded `port_inb`/`port_outb`, `ps2_byte_queue`, `FbColor`, and `extern fn serial_println`, blocking direct host execution | **KEEP as Single Canonical WM Compositor** (`0` kernel/driver/PS2 imports; 100% SOSIX-fed) |
| `src/os/desktop/shell.spl` (+ `_DesktopShell/*.spl`) | `497` (`3,254` w/ methods) | SimpleOS desktop shell (`DesktopShell`, taskbar, launcher, shortcuts, `KeptContentFrames`) | Direct `os.kernel.log.klog_api`, `os.userlib.syscall_raw`, `os.services.launcher`, and `g_vfs_*` calls | **KEEP as Single Canonical Desktop Shell** (all process/VFS/log/timer calls routed via `os.sosix.*`) |
| `src/os/compositor/host_compositor_core.spl` | `4,479` | Parallel host compositor (`HostCompositor`, `HostedWindow`, `HostWmConfig`, `HostDisplayTransition`, `SimpleOsGuiAdapter`) | Built to avoid `compositor.spl`'s PS/2 & `os.kernel` imports while adding `Engine2dCompositorBackend` + `HostFrameAckState` | **DELETE (`-4,479` LOC)** — fold external content-frame slots & `SosixDisplayPresentFence` lifecycle into single `Compositor` |
| `src/os/hosted/hosted_entry.spl` | `2,494` | Hosted Winit WM event loop (`HostedWinitBufferBackend`, `rt_winit_*`, `HostedRemoteAppPump`, `rt_env_get`) | Bypasses `os.sosix.host.*` to poll raw `rt_winit_event_loop_poll_events` and pump file-based remote app requests | **DELETE (`-2,494` LOC)** — move Winit/AppKit event & buffer pumping into behind-SOSIX host producer; replace entry with thin `<= 60` LOC SOSIX boot main |
| `src/app/liquid_showcase/wm_desktop_live.spl` | `2,774` | Standalone live showcase host WM (`WmState`, `GuiRenderer` CSD, 10 mock inner apps, custom dock/menubar painter) | Re-implemented an entire mock WM (`WmState`) directly on `GuiRenderer` + `Engine2D` (`"software"` / `"liquid_dark"`) | **RETIRE Mock WM Core (`-2,774` LOC)** — replace with thin showcase launcher booting the real unified WM with showcase client apps |
| `src/os/compositor/simple_gui_hosted_wm.spl` | `405` | Smoke-only hosted GUI WM (`SimpleGuiHostedWm`, `SimpleGuiHostedWindow`, `TabGroup`) | Fourth independent window list, drag loop, and hardcoded hex rect painter (`0xFF0F172A`) | **DELETE (`-405` LOC)** — migrate tab-group smoke specs onto the single unified `Compositor` + `SosixHeadlessPresentReceipt` |
| `src/os/compositor/host_wm_theme_bootstrap.spl` | `66` | Hosted theme bootstrap (`install_host_wm_theme`, `host_wm_next_theme_id` cycling `glass_light`/`glass_dark`) | Diverged from SimpleOS theme bootstrap (`fluid_light` default vs. `default_theme_id()`) | **MERGE & DELETE (`-66` LOC)** — unify into single `wm_theme_bootstrap.spl` (`liquid_light -> liquid_dark -> aqua_light -> aqua_dark`) |
| `src/os/compositor/simpleos_wm_theme_bootstrap.spl` | `69` | Freestanding SimpleOS theme bootstrap (`install_generated_simpleos_wm_theme`, `apply_simpleos_css_theme_override`) | Hardcoded `fluid_light_theme_render_snapshot()` default instead of `liquid_light` | **MERGE into `wm_theme_bootstrap.spl`** (`liquid_light` canonical default + SOSIX VFS `/THEME.CSS` optional override) |
| **Forked Host WM Total** | **`10,218`** *(4 host WMs = `10,152` + `66` bootstrap)* | **4 separate host WM stacks (~`9,800` duplicated WM core/chrome/loop LOC)** | **Fragmented OS/toolkit seams outside SOSIX** | **`0` separate host WM files (`~9,800` duplicated LOC eliminated)** |

---

## 2. Pillar 2 — All OS Differences Live Strictly Behind SOSIX (NOT a WM Diff)

### 2.1 End-to-End SOSIX Unification Topology

Every platform-specific window system, GPU presentation surface, input driver, process spawner, shared-memory transport, filesystem mount, and hardware timer resides **strictly below the SOSIX capability boundary**:

```mermaid
flowchart TD
    subgraph APP["Client & Studio Applications (Chrome-Free Pure-Simple Surfaces)"]
        W7["Wave 7 Pure-Simple Widget Apps (controls, data_layout, all_widgets_check)"]
        ST["Studio Apps (simple_browser, Caret Studio, IDE, Office, Terminal, Files)"]
        WT["Draggable WM Tools (Theme Chooser, System Monitor, Settings)"]
    end

    subgraph WM["Single Zero-Diff WM Core (0 OS Branches, nogc_async_mut + common.ui)"]
        SH["DesktopShell & App Registry (shell.spl, wm_app_registry.spl)"]
        CP["Unified Compositor & DirtyRegion Planner (compositor.spl, dirty_rect.spl)"]
        TH["Unified 4-Theme Bootstrap & Ice Man / Studio v2 Chrome (liquid_light default)"]
        PV["WmPlatformVariation (2-4 optional policy fields from SosixHostConfigurationSnapshot)"]
    end

    subgraph L2["Simple 2D Rendering Layer (PR #21539 Enforced Boundary)"]
        WF["Simple 2D Facade & Engine2D (web_facade.spl, engine.spl, compositor_engine2d.spl)"]
        BK["Core 4 Backends Only (vulkan, metal, cpu, simd)"]
    end

    subgraph SX["SOSIX Performance Boundary (Pure Typed Capability Contracts - os.sosix.*)"]
        SD["Display & Fence State (service_contract.spl, display_surface_state.spl, SosixBufferRef)"]
        SI["Bounded Input Stream & Coalescer (input_stream_state.spl, host_input_producer_adapter.spl)"]
        SP["Process Launch & Zero-Copy Share (process_launch_provider_v1.spl, share.spl, queue_notify.spl)"]
        SS["Timer, VFS, System & Config (SOSIX_HOST_TIMER_DEADLINE, os.sosix.fs.*, configuration_adapter.spl)"]
    end

    subgraph OS["OS-Specific SOSIX Providers (NOT WM Code - Zero Leaks Above SOSIX)"]
        MAC["macOS Host Provider (cocoa_display_adapter, Metal IOSurface, AppKit/Winit input, darwin_sandbox_v1)"]
        LNX["Linux Host Provider (Wayland/X11 Vulkan WSI + DMA-BUF, host_display_producer_adapter, containment_v1)"]
        WIN["Windows Host Provider (win32_display_adapter, Vulkan External Memory / DXGI, Win32 input, AppContainer)"]
        SOS["SimpleOS Baremetal Provider (BGA / GOP / VirtIO-GPU scanout, PS/2 & VirtIO-input, kernel shared pages)"]
    end

    W7 --> SH
    ST --> SH
    WT --> SH
    SH --> CP
    TH --> CP
    PV --> CP
    CP --> WF
    WF --> BK
    CP --> SD
    CP --> SI
    SH --> SP
    SH --> SS
    BK --> SD

    SD --> MAC
    SD --> LNX
    SD --> WIN
    SD --> SOS

    SI --> MAC
    SI --> LNX
    SI --> WIN
    SI --> SOS

    SP --> MAC
    SP --> LNX
    SP --> WIN
    SP --> SOS

    SS --> MAC
    SS --> LNX
    SS --> WIN
    SS --> SOS
```

### 2.2 Complete Capability Mapping Onto Existing `os.sosix.*` Contracts

Every capability required by `Compositor` and `DesktopShell` maps 1-to-1 onto existing `os.sosix.*` modules verified in `/Users/ormastes/work/rel100-pure-simple-examples`:

| WM Capability | Canonical SOSIX Contract & Exact Symbols (`src/os/sosix/**`) | Hosted OS Provider Behind SOSIX (macOS / Linux / Windows) | SimpleOS Baremetal Provider Behind SOSIX (`x86_64` / `arm64` / `riscv64`) | Forbidden Inside WM Code (`0` Occurrences) |
|---|---|---|---|---|
| **Display Present, Damage & Readback** | `os.sosix.host.service_contract` (`SOSIX_HOST_DISPLAY_PRESENT`, `SOSIX_HOST_DISPLAY_READBACK`, `SosixDisplayRequest`, `SosixDisplayRequestResult`, `SosixDisplayCompletionKey`, `SosixBufferRef`, `sosix_display_request_create`, `sosix_display_completion_matches`) + `os.sosix.host.display_surface_state` (`SosixDisplaySurfaceState`, `SosixDisplayPresentFence`, `sosix_display_surface_state_create`, `sosix_display_surface_submit`, `sosix_display_surface_complete`, `sosix_display_surface_resize`, `sosix_display_present_fence_pending`, `sosix_display_present_fence_observe`) + `os.sosix.host.host_display_producer_adapter` (`SosixHostDisplaySnapshot`, `scale_milli`) | `os.compositor.host_services.cocoa_display_adapter` (`sosix_cocoa_submit_composition`), `win32_display_adapter` (`sosix_win32_submit_composition`), `sdl2_display_adapter` (`sosix_sdl2_submit_composition`), Wayland/X11 Vulkan WSI presenter (`SOSIX_HOST_DISPLAY_X11`, `SOSIX_HOST_DISPLAY_WAYLAND`), and `headless_display_adapter` (`sosix_headless_present_completed`) | SimpleOS SOSIX display provider wrapping `baremetal_wm_present_owner.spl`, `engine2d_wm_frame_executor.spl` (`present_argb32_from_mmio`), BGA/GOP linear framebuffer, and VirtIO-GPU scanout/resource-flush | Direct `GuiRenderer`, `HostedWinitBufferBackend`, `rt_winit_window_*`, `FbColor`, AppKit, Win32, or Vulkan/Metal SFFI |
| **Normalized Input Stream & Coalescing** | `os.sosix.host.input_stream_state` (`SosixInputStreamState`, `SosixHostInputEvent`, `SOSIX_INPUT_POINTER_MOVE`..`SOSIX_INPUT_RESIZE`, `sosix_input_stream_state_create`, `sosix_input_stream_publish`, `sosix_input_stream_try_take`) + `os.sosix.host.host_input_producer_adapter` (`sosix_host_input_publish` preserving typed `common.ui.host_input_event.HostInputEvent`) | Host event-loop callback producer translating Cocoa/AppKit, Wayland/X11, Win32, or `libspl_winit` events + HiDPI `scale_milli` into `sosix_host_input_publish(stream, event, timestamp_ns)` | SimpleOS IRQ/poller producer wrapping `baremetal_input_ingress.spl`, x86 `ps2_byte_queue.spl` (`i8042`), `arm64_virtio_input_backend.spl`, RV64 VirtIO-input, and `uart_input_backend.spl` into `sosix_host_input_publish` | `port_inb`, `port_outb`, `ps2_byte_queue_*`, inline `ps2_mouse_*` packet state, `rt_winit_event_*`, `GuiWindowEvent` |
| **Process Launch & Containment** | `os.sosix.process_launch_provider_v1` (`SosixProcessLaunchPlanV1`, `sosix_process_launch_plan_v1`, `sosix_process_launch_dispatch_v1` over `std.common.contracts.execution.process_launch_spec_v1.ProcessLaunchSpecV1`) | Host process service backed by `std.nogc_sync_mut.io.process_ops` (with `_SIMPLE_STACK_SET` stripped per `W0-F`), `std.nogc_async_mut.sosix.darwin_sandbox_v1` (`sosix_darwin_sandbox_apply_v1`), and `std.nogc_sync_mut.sosix.{linux,macos,windows}.containment_v1` | SimpleOS `os.services.launcher.launcher` + `os.sosix.containment_v1` (`SimpleOsContainerProviderV1`, `ResourceDomain`, `ContainerNamespaceView`) | Direct `launcher_launch`, `os.userlib.syscall_raw.syscall`, `rt_process_run`, or raw `fork`/`exec` |
| **Child Surface Sharing & Wakeup Queues** | Pure SOSIX share & queue facade over `os.sosix.share` (`sosix_dataset_*`, `sosix_queue_create`, `sosix_queue_send`, `sosix_queue_recv`, `sosix_queue_poll`, `SosixQueueRecv`) + `os.sosix.queue_notify` (`sosix_queue_notify_recv`, `sosix_queue_wait_recv`, `sosix_queue_poll_recv_bits`) + registered `SosixBufferRef` surface arena | POSIX/Darwin `shm_open`+`mmap` / `IOSurface` Mach port (under `darwin_sandbox_v1`) / Linux `memfd_create`+`DMA-BUF` / Windows `CreateFileMappingW` + host `kqueue`/`eventfd`/IOCP queue wakeup (replacing `hosted_remote_app_pump.spl` directory polling & `wm_remote_surface.spl` `file_copy`) | SimpleOS kernel shared physical pages / ivshmem / VirtIO-GPU resource table + `os.kernel.ipc.notification` (`g_notification_table`, syscalls `120..131`) | Direct `os.kernel.ipc.*`, `daemon_sdk` request-dir polling (`HOSTED_REMOTE_APP_POLL_MICROS`), or `.ppm` / `file_copy` surface snapshots |
| **Timers & Frame Pacing Wait** | `os.sosix.host.service_contract` (`SOSIX_HOST_TIMER_DEADLINE`, `SosixTimerRequest`, `sosix_timer_request_create`) + `os.sosix.core` (`SosixWaitSet`, `SosixCompletionQueue`, `SosixSyncWaitState`) | Host monotonic `kqueue` `EVFILT_TIMER` / `timerfd_create` / Win32 waitable high-res timer + display vsync completion wakeup | SimpleOS architectural timer deadline IRQ (APIC / ARM generic timer / RISC-V `mtimecmp`) waking `SosixWaitSet` | Busy spin loops, raw `thread_sleep(16)` frame sleeps (`HOST_WM_IDLE_SLEEP_MS`), or `rt_time_now_micros` FFI declarations in WM |
| **VFS / Storage, System Telemetry & Config** | `os.sosix.fs.*` (`vfs_contract_adapter_v1.spl`, `async_client_v1.spl`, `registered_buffer_client_v1.spl`), `os.sosix.host.host_system_adapter` (`SosixHostSystemSnapshot`, `sosix_host_system_snapshot`), `os.sosix.host.configuration_adapter` (`SosixHostConfigurationSnapshot`, `sosix_host_configuration_from_environment`) | Host filesystem capability rooted at `storage_root` (pin layout, `/THEME.CSS` override, frame evidence), `rt_cpu_count` via `host_system_adapter`, and process env via `configuration_adapter` | SimpleOS `os.sosix.fs.{fat32,nvfs,dbfs}_positioned_vfs_backend` (`/SYS/TASKBAR.PIN`, `/THEME.CSS`), SMP core count snapshot, and boot manifest `SosixHostConfigurationSnapshot` | `g_vfs_read_file_text`, `g_vfs_write_file_text`, `rt_env_get` in WM, `serial_println`, `os.kernel.log.klog_api` |

> [!NOTE]
> **Critical SOSIX Seam Decoupling (`share.spl` & `queue_notify.spl`):** In baseline `9850e582355`, `src/os/sosix/share.spl` (`lines 3–5`) and `src/os/sosix/queue_notify.spl` (`lines 16–21`) import `os.kernel.errno` and `os.kernel.ipc.notification` directly, and `SOSIX_DATASET_MAX_BYTES` is capped at `4096` bytes (`256 KiB` static array). In Wave B, the pure typed contract (`std.common.contracts.sosix.share_queue_v1` + `SosixBufferRef` registered surface descriptors) is separated from the SimpleOS kernel provider (`os.sosix.simpleos_share_provider`) and the Host shared-memory/GPU-surface provider (`std.nogc_async_mut.sosix.host_share_provider`), so the unified WM links **zero** `os.kernel.*` modules on Host while retaining zero-syscall/fast-IPC performance on SimpleOS.

---

## 3. Pillar 3 — Performance-Oriented SOSIX Fast Path (Zero Copy, Zero IPC Tax)

SOSIX is **not** a chatty serialization layer or POSIX file-emulation wrapper. Every per-frame operation crosses SOSIX as a flat scalar capability/handle transition (`SosixCapabilityRef` + `SosixBufferRef`, `8 bytes` each) with **zero pixel serialization**, **zero full-frame CPU `memcpy`**, and **zero per-frame heap/GC allocation**.

### 3.1 Zero-Copy Registered Buffer & GPU Surface Handoff

1. **Eliminating Today's Full-Frame CPU Readback + Blit Copy:**
   - In baseline `9850e582355`, `cocoa_display_adapter.spl` (`lines 82–97`), `win32_display_adapter.spl` (`lines 86–100`), and `sdl2_display_adapter.spl` (`lines 87–100`) call `raster.render_draw_ir_composition(composition, [])`, materialize a full `rendered.pixels: [u32]` CPU readback array (`14.7 MB` per frame at `1920x1080 @2x` Retina; `33.2 MB` at 4K), and copy it again through `display.blit_frame_checked(rendered.pixels)` / `display.blit_pixels(...)`.
   - Likewise, remote client windows in `wm_remote_surface.spl` (`lines 18–26`) perform an entire `file_copy` snapshot read on every present, while `hosted_remote_app_pump.spl` polls a filesystem directory every `16,000 us` and legacy capture hooks write/poll `.ppm` files.
2. **Registered `SosixBufferRef` Surface Table (Zero-Copy Fast Path):**
   - Modelling `os.sosix.fs.service_buffer_registry_v1.spl` & `registered_buffer_client_v1.spl`, display surfaces and child-process client surfaces are pre-registered once on creation/resize as generation-guarded `SosixBufferRef(slot, generation)` entries:
     - **macOS (`metal`):** `SosixBufferRef` binds an `IOSurfaceRef`-backed `MTLTexture` shared directly between `Engine2D` (`libspl_metal.dylib`) and `CAMetalLayer` / Cocoa view — `0` CPU readback, `0` `blit_frame_checked` upload on normal present (`SOSIX_HOST_DISPLAY_READBACK` is invoked *only* when headless test verification or PNG capture is explicitly requested).
     - **Linux / Windows (`vulkan`):** `SosixBufferRef` binds a `VkImage` swapchain target or external memory handle (`VK_KHR_external_memory_fd` / `DMA-BUF` on Linux Wayland/X11; `VK_KHR_external_memory_win32` on Windows) — GPU-resident composite directly into scanout/WSI image.
     - **SimpleOS (`x86_64` / `arm64` / `riscv64`):** `SosixBufferRef` binds the VirtIO-GPU resource backing pages, ivshmem BARaperture, or write-combining BGA/GOP MMIO aperture (`present_argb32_from_mmio` dirty-span transfer).
     - **CPU / SIMD Lanes (`cpu`, `simd`):** `SosixBufferRef` binds a page-aligned, pinned shared buffer (`MAP_SHARED` / DIBSection / kernel shared pages) so `Engine2D`'s NEON/AVX2 `simd_native_rows` rasterizer writes scanlines directly in-place with `0` intermediate `[u32]` allocation.
3. **Configuration-Driven `Engine2D` Transfer Knobs:**
   - The behind-SOSIX display/2D adapter honors all four transfer fields already defined on `SosixHostConfigurationSnapshot` (`src/os/sosix/host/service_contract.spl:29–39` & `configuration_adapter.spl:15–26`):
     - `engine2d_one_call_upload` (`SIMPLE_ONE_CALL_UPLOAD`)
     - `engine2d_bulk_upload` (`SIMPLE_BULK_UPLOAD`)
     - `engine2d_transfer_path` (`SIMPLE_SPL_GPU_TRANSFER_PATH`)
     - `engine2d_one_call_readback` (`SIMPLE_ONE_CALL_READBACK`)

### 3.2 Async Pipelined Presentation, Dirty-Rect Damage & `@2x` Retina Scaling

1. **Bounded Inflight Pipelining (`max_inflight = 2..3`):**
   - `SosixDisplaySurfaceState` (`src/os/sosix/host/display_surface_state.spl:7–15`) already enforces monotonic `next_frame_sequence`, `oldest_inflight_sequence`, `inflight_count < max_inflight`, and explicit `display-backpressure` refusal without blocking the WM input/animation thread.
   - Default `max_inflight = 2` (double-buffered minimum latency for 60 Hz desktop and QEMU); `max_inflight = 3` when the SOSIX display snapshot advertises `>= 120 Hz` ProMotion / VRR (`CADisplayLink`, Wayland `wp_presentation`, DXGI waitable swapchain).
   - Host/guest vsync producers complete `SosixDisplayPresentFence` via `sosix_display_present_fence_observe(fence, completion_key)`, releasing the `SosixBufferRef` slot back to the ring buffer and waking `SosixWaitSet`.
   - Resize synchronization obeys `sosix_display_surface_resize`'s strict `inflight_count == 0` invariant (`display_surface_state.spl:136–137`): on `SOSIX_INPUT_RESIZE`, the WM stops new submissions for the old `surface_generation`, drains inflight fences (bounded by `deadline_ns`), bumps `surface_generation`, re-registers `SosixBufferRef`s at the new size, and emits one crisp full-damage frame (eliminating stretched transient buffers).
2. **End-to-End Dirty-Rect Damage Submission (`DirtyRegion` -> `< 4.0 ms` Drag p99):**
   - `SosixDisplayRequest` carries (or pairs with a pre-registered scalar damage ring slot) the frame's coalesced `DirtyRegion` (`src/os/compositor/dirty_rect.spl`) / `DamagePlan` (`DAMAGE_PLAN_LOCAL`).
   - All SOSIX display adapters replace hardcoded `render_draw_ir_composition(composition, [])` with `render_draw_ir_composition(composition, damage_rects)`:
     - Window drag over retained client `SosixBufferRef` textures and `LiquidBlurCache` peripheral backdrop tiles re-composites **only** the union of old + new window bounds + shadow halo (`< 4.0 ms` p99).
     - `SosixInputStreamState` (`src/os/sosix/host/input_stream_state.spl:75–84`) automatically coalesces consecutive `SOSIX_INPUT_POINTER_MOVE` events (`reason: "motion-coalesced"`), guaranteeing `0` pointer lag even under 1,000 Hz gaming-mouse polling.
3. **Native `@2x` Physical Retina Backing (`scale_milli`):**
   - `SosixHostDisplaySnapshot.scale_milli` (`1000` = `1.0x`, `2000` = `2.0x` Retina) sizes `Engine2D` backing `SosixBufferRef` surfaces at physical pixels (`phys_w = (logical_w * scale_milli + 500) / 1000`) while keeping WM window geometry, snap zones, and `HostInputEvent.Pointer(x, y, ...)` hit-testing in logical points (`<= 0.5 pt` error), yielding razor-sharp 1:1 SFNT subpixel/AA text and `1 pt` (`2 px @2x`) specular glass hairlines.

### 3.3 Strict Layering Compliance with PR `#21539` & `nogc_async_mut` Tier

1. **Enforced 2-Layer Rendering Stack (`doc/04_architecture/ui/simple_web_to_simple_2d_layering_2026-12-27.md`):**
   - Web/HTML window content and CSS glass chrome route strictly through `Simple Web -> Simple 2D (Engine2D / web_facade.spl) ONLY -> {vulkan, metal, cpu, simd}` (`ENGINE2D_CORE_BACKENDS` / `WEB_2D_CORE_BACKENDS`).
   - Existing concrete backend leaks in compositor support modules — specifically `src/os/compositor/compositor_engine2d.spl:3` and `src/os/compositor/compositor_gpu_surface_owner.spl:11` (`use std.gc_async_mut.gpu.engine2d.backend_vulkan.{VulkanFrameReceipt}`) — are replaced with backend-agnostic `Web2DDeliveryTelemetry` / `Engine2dFrameReceipt` from `std.gc_async_mut.gpu.engine2d.web_facade`, so the unified WM has **zero** direct imports of `backend_vulkan*`, `backend_metal*`, or `sffi_*`.
2. **`nogc_async_mut` Default Library Tier (`0` Per-Frame GC Stalls):**
   - New shared WM runtime coordinators, SOSIX frame-ring schedulers, DHO spring animators, and damage accumulators live in `src/lib/nogc_async_mut/wm/**` (with pure value contracts in `src/lib/common/contracts/sosix/**`), pre-allocating bounded ring slots (`WM_COMPOSITOR_MAX_WINDOWS = 256`, `SOSIX_WAIT_SET_MAX_OPERATIONS = 256`) so steady-state frame execution triggers **`0` GC collections and `0` per-frame heap leaks**.

### 3.4 Quantitative Performance Budgets & Cross-Target Benchmark Matrix

| Metric / Budget Gate | Quantitative Target | Measurement Oracle / Receipt Field | Enforced Targets |
|---|---|---|---|
| **Stage 0 First Visible Desktop (`stage0`)** | **`<= 160 ms`** from process entry / kernel handoff | Monotonic timestamp at first `sosix_display_present_fence_observe` (`frame_sequence == 1`) | macOS Metal/SIMD, Linux Vulkan/SIMD, Windows Vulkan/SIMD, SimpleOS QEMU (`x86_64`) |
| **Stage 1 Hydrated Interactive Desktop (`stage1`)** | **`<= 500 ms`** (`<= 450 ms` goal on macOS Metal) with Dock, top bar, status SVGs, SFNT fonts & initial windows live | Monotonic timestamp at `stage1_hydrated == true` receipt | All Host & SimpleOS targets |
| **Interactive Window Drag Latency (`drag_p99`)** | **`<= 4.0 ms` p99** (`<= 2.2 ms` p50 on Metal/Vulkan; `0` dropped frames) | 600-step synthetic diagonal drag trace over 5 overlapping windows (`DirtyRegion` active) | macOS `@2x` Metal/SIMD, Linux RADV Vulkan/SIMD, Windows Vulkan, SimpleOS VirtIO-GPU |
| **Full Desktop Re-Composite (`full_frame_p95`)** | **`<= 12.0 ms` p95 / `<= 16.0 ms` p99** @ 60 Hz (`<= 8.0 ms` p95 @ 120 Hz ProMotion) | Theme-cycle (`liquid_light -> liquid_dark -> aqua_light -> aqua_dark`) full-screen redraw | All Host GPU/SIMD lanes (`<= 16.6 ms` on SimpleOS QEMU VirtIO-GPU/BGA) |
| **Peripheral Glass Blur Cache (`blur_cache_hit`)** | **`<= 0.5 ms`** per frame (`>= 95%` cache hit rate during window drag & dock hover) | `LiquidBlurCache` hit/miss counters in WM frame telemetry SDN | All 4 themes (`liquid_*`, `aqua_*`) |
| **Zero-Copy Transfer Proof** | **`0` full-frame CPU readbacks & `0` `.ppm` / `file_copy` IPC operations** during live presentation | `transfer_mode == "zero_copy_gpu"` (Metal/Vulkan/VirtIO-GPU) or `"zero_copy_shm"` (SIMD/CPU), `render_degraded == false`, `cpu_readback_bytes_per_frame == 0` | macOS Metal, Linux RADV Vulkan, Windows Vulkan, SimpleOS VirtIO-GPU/MMIO |
| **Steady-State Memory Stability** | **`0 B/frame` net heap drift** over `>= 600` frames (`SIMPLE_ARRAY_FREE_QUARANTINE=1`); **`<= 110 MB`** SimpleOS QEMU RSS over `>= 40` full repaints | Quarantine allocator high-water mark & SimpleOS `baremetal_heap_observer.spl` | Host (`macOS`, `Linux`, `Windows`) + SimpleOS QEMU (`x86_64`, `arm64`, `riscv64`) |

---

## 4. Pillar 4 — Wave-by-Wave Convergence, Deletion & Guard Ratchet Schedule

### Wave A — Baremetal Decoupling, `WmPlatformVariation` & 4-Theme Brand Convergence *(Active Phase 1 in `rel100-real-host-wm`)*

- **Objective:** Sever direct hardware/kernel couplings from `compositor.spl`, unify theme/brand/icon identity across Host and SimpleOS, and define the bounded `WmPlatformVariation` policy record.
- **Concrete Deliverables:**
  1. Remove `use os.kernel.boot.cpu.{port_inb, port_outb}`, `use os.compositor.ps2_byte_queue.{...}`, `use os.drivers.framebuffer.fb_driver.{FbColor}`, inline `ps2_*` fields (`lines 402–476`, `2640–2695`), and direct `extern fn serial_println` from `src/os/compositor/compositor.spl`, moving raw PS/2 scancode/packet assembly behind the baremetal input ingress adapter so `Compositor` consumes **only** normalized `HostInputEvent` items.
  2. Establish `WmPlatformVariation` (the sole 2–4 line optional runtime policy struct: `host_outer_csd`, `initial_2d_backend_hint`, `initial_theme_id`, `initial_scale_milli`).
  3. Unify canonical theme bootstrap & 4-theme cycle to **`liquid_light` (system-wide default) `-> liquid_dark -> aqua_light -> aqua_dark`**, reconciling `host_wm_theme_bootstrap.spl` (`glass_*`) and `simpleos_wm_theme_bootstrap.spl` (`fluid_light` default) into one deterministic snapshot authority.
  4. Standardize **Simple Ice Man** desktop brand mark, **Studio v2** integer-snapped vector icons (`16x16` monochrome status tray + `56/44/26` Floating Studio Dock), draggable **`Theme Chooser`** WM Tool window, and unified `wm_app_registry` shared across Host and SimpleOS.
- **Gate to Exit Wave A:** `bin/simple check src/os/compositor/compositor.spl` passes in a host module closure with `0` `os.kernel.*` or `port_inb`/`port_outb` references.

### Wave B — SOSIX Fast-Path Wiring & Zero-Copy `SosixBufferRef` Handoff

- **Objective:** Route 100% of WM display, input, timer, VFS, system-telemetry, process-launch, and child-surface-sharing operations through `os.sosix.*`, activating zero-copy GPU/SHM presentation behind SOSIX.
- **Concrete Deliverables:**
  1. **Display & Damage Fast Path:** Extend `SosixHostDisplaySnapshot` (`host_display_producer_adapter.spl`) to enumerate Cocoa, Wayland, X11, Win32, Headless, and SimpleOS-Scanout tokens with `scale_milli`; wire `Compositor` frame submission through `SosixDisplayRequest` + `SosixDisplaySurfaceState` (`max_inflight = 2..3`) + `SosixDisplayPresentFence` + `DirtyRegion` damage lists; upgrade `{cocoa,win32,sdl2}_display_adapter.spl`, Wayland/Vulkan WSI adapter, and SimpleOS scanout adapter to zero-copy `SosixBufferRef` (`IOSurface` / Vulkan swapchain & external memory / VirtIO-GPU & MMIO / pinned SIMD buffer) honoring `SosixHostConfigurationSnapshot.engine2d_*` transfer knobs.
  2. **Layer 2 Receipt Cleanup (PR `#21539` Alignment):** Remove `backend_vulkan.{VulkanFrameReceipt}` imports from `compositor_engine2d.spl` and `compositor_gpu_surface_owner.spl`, routing all GPU frame completion & device provenance through `std.gc_async_mut.gpu.engine2d.web_facade`.
  3. **Input, Timer, VFS & Config Wiring:** Feed `Compositor` and `DesktopShell` exclusively from `SosixInputStreamState` (`sosix_input_stream_try_take`), `SOSIX_HOST_TIMER_DEADLINE` + `SosixWaitSet`, `os.sosix.fs.*` (`/SYS/TASKBAR.PIN`, `/THEME.CSS`), `sosix_host_system_snapshot()`, and `sosix_host_configuration_from_environment()`.
  4. **Process Launch & Zero-Copy Child Surface Sharing:** Decouple `os.sosix.share` and `os.sosix.queue_notify` from direct `os.kernel.ipc.*` imports via a pure SOSIX surface-share contract; wire `DesktopShell` app launching to `sosix_process_launch_plan_v1` / `sosix_process_launch_dispatch_v1` (`darwin_sandbox_v1` + POSIX/Win32 shm/ext-mem on Host; `os.services.launcher` + kernel shared pages/notifications on SimpleOS), replacing `hosted_remote_app_pump.spl` directory polling and `wm_remote_surface.spl` `file_copy`.
- **Gate to Exit Wave B:** Unified `Compositor` + `DesktopShell` boots and passes interactive smoke + zero-copy provenance receipts on both macOS Host (`metal` + `simd`) and SimpleOS QEMU (`x86_64`) from the exact same `.spl` WM files.

### Wave C — Fork Deletion & Single-Entrypoint Consolidation (`-10,152` Forked Host WM LOC)

- **Objective:** Delete all separate host WM source files so **only one WM implementation** remains in the repository.
- **Concrete Deletions & Migrations:**
  1. **Delete** `src/os/compositor/host_compositor_core.spl` (`4,479` LOC) — external child content-frame slots and headless test receipts are served directly by unified `Compositor` + `headless_display_adapter.spl`.
  2. **Delete** `src/os/hosted/hosted_entry.spl` (`2,494` LOC) and `src/os/hosted/hosted_remote_app_pump.spl` (`170` LOC) — Winit/Cocoa/Wayland/Win32 window pumping lives inside the behind-SOSIX host runtime provider; unified WM entrypoint (`src/os/desktop/wm_main.spl`, `<= 60` LOC) constructs `SosixHostConfigurationSnapshot`, derives the 4-field `WmPlatformVariation`, and enters the single `DesktopShell` + `Compositor` loop.
  3. **Retire Mock WM Core in** `src/app/liquid_showcase/wm_desktop_live.spl` (`2,774` LOC) — delete `WmState` and its custom dock/menubar/window manager loop, replacing the file with a thin launcher (`<= 80` LOC) that boots the unified WM with `--open-apps=...` (Wave 7 pure widget apps + Studio apps + `Theme Chooser`).
  4. **Delete** `src/os/compositor/simple_gui_hosted_wm.spl` (`405` LOC) — repoint tab-group unit/integration specs to the single `Compositor`.
  5. **Delete** `src/os/compositor/host_wm_theme_bootstrap.spl` (`66` LOC) & `src/os/compositor/simpleos_wm_theme_bootstrap.spl` (`69` LOC) in favor of the single unified `src/os/compositor/wm_theme_bootstrap.spl`.
- **Gate to Exit Wave C:** `0` separate host WM files remain in `git ls-files`; all existing host WM, browser-in-WM, showcase, and SimpleOS QEMU specs compile (`file -> obj` default mode) and pass against the single WM entrypoint; `Allow-Frozen-Legacy-Update: simple-os` forward-port PR opened/merged on `ormastes/simple-os` `main`.

### Wave D — CI Guard Ratchet (`wm-single-codebase-guard.shs`) & Cross-OS Parity Verification

- **Objective:** Lock the zero-diff single-WM architecture fail-closed in CI so neither a second host WM file nor a direct OS/kernel/toolkit import can ever re-enter WM source.
- **Guard Specification (`scripts/audit/wm-single-codebase-guard.shs`):**
  - Pure POSIX `/bin/sh` + `awk` (`sh -n`, `dash -n`, `bash -n` verified, zero bashisms), supporting `--selftest`, `--working`, `--staged`, and `--repo` (exit `0` = `PASS`, `1` = `FAIL`, `2` = operational `ERROR`, matching `scripts/audit/simple-web-2d-layer-guard.shs`):
    1. **Deleted-Fork Resurrection Check:** Fails closed (`FORBIDDEN_SEPARATE_WM_FILE`) if any of `host_compositor_core.spl`, `hosted_entry.spl`, `simple_gui_hosted_wm.spl`, `host_wm_theme_bootstrap.spl`, `simpleos_wm_theme_bootstrap.spl`, or any new `host_wm_*.spl` / `*_hosted_wm.spl` file exists outside `src/os/sosix/**` and `src/os/compositor/host_services/**`.
    2. **Zero Direct OS / Kernel / Driver / Toolkit Import Check:** Scans unified WM modules (`src/os/compositor/compositor.spl`, `src/os/compositor/wm_*.spl`, `src/os/desktop/**`, `src/lib/nogc_async_mut/wm/**`) — stripping comments and `"""..."""` docstrings — and rejects any `use`, `export use`, or `extern fn` matching:
       - Baremetal/kernel/driver leaks: `os\.kernel\.`, `os\.drivers\.`, `os\.userlib\.syscall_raw`, `port_inb`, `port_outb`, `serial_println`, `ps2_byte_queue`
       - Host windowing/env leaks: `gui_renderer`, `GuiRenderer`, `window_winit`, `rt_winit_`, `hosted_backend_`, `rt_env_get`, `rt_process_run`, `detect_os`, `@when\(os=`
       - Concrete GPU backend/SFFI leaks (complementing `simple-web-2d-layer-guard.shs`): `backend_vulkan`, `backend_metal`, `backend_cuda`, `backend_directx`, `sffi_vulkan`, `sffi_metal`, `gpu_ffi`
    3. **100% SOSIX Mediation Check:** Verifies that the unified WM entrypoint and compositor import their display, input, timer, config, and process capabilities exclusively from `os.sosix.*` / `std.common.contracts.sosix.*` and `WmPlatformVariation` remains `<= 4` optional policy fields.
- **Cross-OS Pixel & Latency Parity Suite:**
  - Headless & live parity specs comparing identical 4-theme scenes across **macOS Host (`metal` & `simd`)**, **Linux Host (`vulkan` & `simd`)**, and **SimpleOS QEMU (`x86_64`, `arm64`, `riscv64`)**:
    - Pixel agreement `>= 99.95%` (`cpu` vs. `simd` / SimpleOS software FB) and `>= 99.20%` within `<= 2/255` per channel (`cpu` vs. `metal` / `vulkan`).
    - All Section 3.4 latency & zero-copy receipts (`stage0 <= 160 ms`, `stage1 <= 500 ms`, `drag_p99 <= 4.0 ms`, `render_degraded == false`).
    - Carbon (`Model: "pro"`) `30/30` visual rubric audit (`>= 9.0/10`, `0` P0/P1 findings) across all 4 themes (`liquid_light`, `liquid_dark`, `aqua_light`, `aqua_dark`).

---

## 5. Pillar 5 — Tracking v2 Alignment, Carbon Pack Discipline & Risk Mitigation

### 5.1 Tracking v2 (§9 & §10) Classification, Effort & Closure Rules

Every task, feature, and bug closed across Waves A–D MUST obey Tracking v2 (`doc/07_guide/infra/tracking/tracking_acceptance_policy.md`):

1. **Root Applicability, Component & Work Kind (§10):**
   - **Unified WM Core & Pure SOSIX Contracts (`compositor.spl`, `shell.spl`, `os.sosix.host.service_contract`, `display_surface_state`, `input_stream_state`, `wm-single-codebase-guard.shs`):** `applicability = common`, `confidence = reviewed` (with non-empty `root_owner_ref` and `review_ref` after independent exact-SHA review), `component_id = ui.wm` (or `os.sosix`), `work_kind = architecture_refactor` / `performance`. Eligible for `allowed_common_global` closure once verified with passing execution receipts, while keeping per-OS release qualification gates independent.
   - **Behind-SOSIX OS Providers (`cocoa_display_adapter`, `win32_display_adapter`, Wayland/Vulkan WSI, `darwin_sandbox_v1`, SimpleOS BGA/VirtIO-GPU/PS2 providers):** `applicability = platform_specific` or `multi_platform` (never misclassified as `common`), closed only with real execution receipts carrying matching `environment_id` (`macos-aarch64-metal`, `linux-x86_64-radv`, `windows-x86_64-vulkan`, `simpleos-qemu-x86_64`, etc.).
2. **Honest Effort Triples:**
   - Populate `*_effort` (`low_min`, `likely_min`, `high_min`) per metric (`active`, `machine`, `lead`) with `state = estimated` (or `state = unknown` with empty numeric fields where unmeasured hardware bring-up variance exists — never fabricated placeholder numbers).
3. **Closure Evidence & Single-Writer SDN Discipline (§9):**
   - Any bug closed by fork deletion or SOSIX fast-path wiring requires `>= 1` acceptance criterion, `0` fail receipts, `executed_count > 0`, `source_sha`, and `close_evidence reproducer=<p1>_spec.spl prevention=<p2>_spec.spl` naming `2` distinct existing `_spec.spl` files (`check-bug-close-evidence.shs`).
   - Parallel Wave A–D implementation worktrees emit `todo_receipts_<lane>.sdn` / `.json` artifacts and never contend on `doc/08_tracking/todo/todo_db.sdn`; a single-writer consolidation commit updates and reseals `todo_db.sdn`.

### 5.2 Concrete Exit Criteria (Waves A–D Done Definition)

1. `sh -n scripts/audit/wm-single-codebase-guard.shs` and `sh scripts/audit/wm-single-codebase-guard.shs --selftest` / `--repo` exit `0`.
2. `sh scripts/audit/simple-web-2d-layer-guard.shs --repo` and `sh scripts/audit/direct-env-runtime-guard.shs --working` / `--staged` exit `0`.
3. `0` separate host WM `.spl` files exist (`host_compositor_core.spl`, `hosted_entry.spl`, `simple_gui_hosted_wm.spl`, and `wm_desktop_live.spl`'s `WmState` mock core deleted/retired).
4. Default `file -> obj` (`simple_build_runner`, zero phased debug flags) builds and typechecks (`0` `E-OPTION-INTO-PLAIN` diagnostics) pass for both Host and SimpleOS targets.
5. `sh scripts/build/build-carbon-libs.shs --check-versions --base origin/release/1.0.0` and all 18 blocking push gates in `sh scripts/check/check-push-must-pass.shs` exit `0`.
6. `find doc/06_spec -name '*_spec.spl' | wc -l` prints `0`.
7. Benchmark & parity receipts meet all Section 3.4 quantitative budgets (`stage0 <= 160 ms`, `stage1 <= 500 ms`, `drag_p99 <= 4.0 ms`, `render_degraded == false` on primary GPU/SHM targets).

### 5.3 Honest Risk Register & Zero-Copy Fallback Honesty

| Risk | Failure Mechanism | Concrete Mitigation & Fail-Closed Guard |
|---|---|---|
| **1. Async Present Fence Deadlock / Resize Race** | `sosix_display_surface_resize` and `sosix_display_surface_close` rightly reject transitions when `inflight_count != 0` (`"resize-with-frames-inflight"` in `display_surface_state.spl:137`); a dropped OS vsync callback (`CADisplayLink` pause on occluded window or Wayland hidden surface) would stall resize or backpressure forever (`inflight_count == max_inflight`). | Enforce `SosixDisplayRequest.deadline_ns` (e.g., `2 * vsync_period_ns`, `33 ms` @ 60 Hz) via `sosix_operation_expire_deadline` (`os.sosix.core.operation`): on deadline expiry, the behind-SOSIX display adapter completes/cancels the stale fence with `SOSIX_OPERATION_TIMED_OUT`, reclaims the `SosixBufferRef` slot, records `fence_timeout_count + 1` in telemetry, and unblocks `sosix_display_surface_resize`. |
| **2. `IOSurface` / External-Memory Permissions Under Sandbox (`darwin_sandbox_v1`)** | On macOS (`sosix_darwin_sandbox_apply_v1` irreversible SBPL Seatbelt profile) and Linux (`containment_v1` user/mount namespaces), child renderer workers cannot arbitrarily open `/dev/shm` paths or global `IOSurface` lookup IDs. | The privileged parent SOSIX process broker pre-creates the anonymous `IOSurface` Mach port / `memfd` / `DMA-BUF` FD / Win32 Section handle, registers it in the parent `SosixBufferRef` table, and passes **only** the scoped capability descriptor (`SCM_RIGHTS` / Mach port right / inherited HANDLE grant in `ProcessLaunchSpecV1`) at child spawn before `sosix_darwin_sandbox_apply_v1` seals the worker. |
| **3. Carbon Library Pack Blast Radius (`simple_common` Reseal Trap)** | `src/lib/common/contracts/sosix/**` belongs to pack `simple_common` (root of all 15 downstream `nogc_*`, `gc_*`, and `compiler_*` packs in `config/build/carbon_lib_packs.sdn`). Changing public signatures in `simple_common` forces a full 16-pack `VERSION_BUMP_REQUIRED` + `REBUILD_AND_RELINK` and conflicts on `release/1.0.0` advances. | Keep `src/lib/common/contracts/sosix/{capability_ref_v1,service_ids_v1,operation_v1,completion_v1,wait_v1}.spl` frozen where possible; place new mutable/async WM & SOSIX runtime coordinators in `src/lib/nogc_async_mut/wm/**` or `src/os/sosix/**` (outside `simple_common`). Whenever any `src/lib/<pack>/**` `iface_digest` changes, always rebase onto `origin/release/1.0.0`'s `carbon_lib_packs.sdn` first, bump `+1` `abi_minor` / minor `semver`, remove stale `.xxh3_*.csm`, and run `reseal-sdn-crc32.shs` + `build-carbon-libs.shs --check-versions`. |
| **4. Frozen `src/os/**` Backport Drift (`simple` vs. `simple-os`)** | `push-frozen-migrated-sources` blocks `src/os/**` edits on `ormastes/simple` `release/1.0.0` unless explicitly authorized and forward-ported, risking drift if Wave B/C deletes `host_compositor_core.spl` in one repo only. | Every Wave A–D commit touching `src/os/**` carries `Allow-Frozen-Legacy-Update: simple-os` and is paired with a same-wave forward-port PR to `ormastes/simple-os` `main` verified against SimpleOS QEMU (`x86_64`, `arm64`, `riscv64`). |
| **5. Silent Staging-Copy Degradation Masquerading as Zero-Copy** | A host driver lacking `VK_KHR_external_memory_fd`, an unaligned software fallback window, or a remote/headless session may fall back to a CPU staging copy (`blit_pixels` / `memcpy`), hiding a throughput regression while still passing visual pixel checks. | **Zero-Copy Fallback Honesty Rule:** Every SOSIX display & child-surface receipt MUST emit `transfer_mode: text` (`"zero_copy_gpu"` \| `"zero_copy_shm"` \| `"staged_copy_fallback"`), `render_degraded: bool`, and `degraded_reason: text`. Any fallback to CPU readback or staging copy sets `render_degraded = true` with a non-empty `degraded_reason` (e.g., `"ext-memory-unavailable:staged-upload"`). CI perf/qualification gates run with `--strict-zero-copy`, failing closed (`exit 1`) if `render_degraded == true` on any primary Metal, RADV Vulkan, SIMD-SHM, or VirtIO-GPU lane. |

---

## 6. Implementation Progress Ledger (`release/1.0.0`)

| Wave / Slice | Status | Landed Artifacts |
|---|---|---|
| **Wave A** (Core Decoupling, Variation, Theme) | **Implemented** | `src/os/compositor/ps2_port_provider.spl`, `src/os/compositor/compositor.spl` (removed `extern fn serial_println`, `os.kernel.boot.cpu.{port_inb, port_outb}`, `FbColor`), `src/os/compositor/wm_platform_variation.spl` (4-field `WmPlatformVariation`), `src/os/compositor/wm_theme_bootstrap.spl` (`liquid_light` default + 4-theme cycle) |
| **Wave B** (SOSIX Display, Layer 2, Zero-Copy Session) | **Implemented** | `src/os/sosix/host/host_display_producer_adapter.spl` (6 backends + label), `src/os/compositor/host_services/{display_adapter_common,cocoa_display_adapter,win32_display_adapter,sdl2_display_adapter}.spl` (`SosixTransferHonestyReceipt` + `*_submit_composition_damaged`), `src/lib/gc_async_mut/gpu/engine2d/web_facade.spl` + `src/os/compositor/{compositor_engine2d,compositor_gpu_surface_owner}.spl` (PR `#21539` `VulkanFrameReceipt` re-export), `src/lib/nogc_async_mut/wm/sosix_wm_session.spl` (registered buffer table, pipelining + deadline expiry, motion coalescing, idle skip, occlusion culling, strict zero-copy, Host/SimpleOS parity) |
| **Wave C Slice 1** (Dead Fork Deletion & Thin Entry) | **Implemented** | Deleted `src/os/compositor/simple_gui_hosted_wm.spl` (`-405` LOC, `0` callers); added `src/os/desktop/wm_main.spl` (`<= 60` code lines) |
| **Wave C Slice 2** (Theme Bootstrap Unification & Deletion) | **Implemented** | Deleted `src/os/compositor/host_wm_theme_bootstrap.spl` and `src/os/compositor/simpleos_wm_theme_bootstrap.spl`; added `wm_theme_active_snapshot()` and aligned aliases in unified `src/os/compositor/wm_theme_bootstrap.spl`; migrated all `src/`, `examples/`, `scripts/`, and `test/` callers; pruned 2 stale rows from `scripts/check/private_import_baseline.txt`; hardened `scripts/audit/wm-single-codebase-guard.shs` (`--selftest` 11/11, permanently forbids both theme forks) |
| **Wave C Slice 3** (Retire `wm_desktop_live.spl` Mock `WmState` Core) | **Implemented** | Replaced 2,774-LOC mock `WmState` WM reimplementation in `src/app/liquid_showcase/wm_desktop_live.spl` with thin launcher (`<= 60` code lines) delegating to `os.desktop.wm_main` (`wm_unified_boot`) + `DesktopShell`; pruned stale `_blend` row from `scripts/check/render_single_owner_baseline.txt`; updated `test/03_system/ui/csd_hover_wm_browser_event_perf_spec.spl`; hardened `scripts/audit/wm-single-codebase-guard.shs` (`13/13` selftests, enforces `<= 80` lines & zero mock WM core) |
| **Wave C Slice 4A** (Unified Display Transitions, Content Slot Gate & Pixel Parity) | **Implemented** | Added pure OS-agnostic `src/os/compositor/wm_display_transition.spl` (display-mode/resize/scale transitions + nonce/busy/timeout rollback) and `src/os/compositor/wm_external_content_slot.spl` (fail-closed external child content-frame registry + theme-identity gate + monotonic revisions) with zero bare primitives in `pub` APIs; expanded `scripts/audit/wm-single-codebase-guard.shs` to 15 core files (`13/13` selftests); added `test/01_unit/os/compositor/wm_host_simpleos_parity_spec.spl` proving byte-identical Host WM vs. SimpleOS WM rendering (`0` pixel diff) |
| **Wave C Slice 4B & Wave D Closure** (Headless Backend Dedup, Unified Runner & Guard 16/14) | **Implemented** | Deduplicated `HeadlessHostCompositorBackend` out of `src/os/compositor/host_compositor_core.spl` into single owner `src/os/compositor/headless_host_backend.spl` (with transparent-bg text fix) and pruned 3 stale rows from `scripts/check/plain_param_mutation_baseline.txt` + 1 from `scripts/check/private_import_baseline.txt`; added `--unified` / `SIMPLE_WM_UNIFIED=1` routing in `scripts/gui/gui-run.shs`; expanded `scripts/audit/wm-single-codebase-guard.shs` to 16 core files + duplicate-headless check (`14/14` selftests). **Disposition:** `host_compositor_core.spl` + `hosted_entry.spl` + `hosted_remote_app_pump.spl` are intentionally retained as the single legacy Winit/daemon compatibility adapter (preserving ~100 legacy specs, 3 CI evidence scripts, `hosted-winit-sffi-owner.shs`, and the 59-site `unsafe_call_site_baseline.txt` ratchet) while unified WM boots exclusively through the 16-file OS-agnostic core; paired forward-port lands in `ormastes/simple-os` `main`. |
| **Wave C Slice 5** (Adapter Delegation & Freestanding Overlay Catalog) | **Implemented** | Delegated `src/os/compositor/host_compositor_core.spl` display-mode/resize/scale transitions to `src/os/compositor/wm_display_transition.spl` (`wm_host_transition_state_new`, `wm_host_request_display_mode`, `wm_host_ack_surface_parts`, `wm_host_fail_or_timeout_transition`) and external content theme admission to `src/os/compositor/wm_external_content_slot.spl` (`wm_external_content_theme_admitted`, `wm_external_content_theme_required_admitted`); added freestanding-safe overlay theme catalog helpers (`wm_theme_builtin_ids`, `wm_theme_register_overlay_ids`, `wm_theme_installed_ids`, `wm_theme_next_installed_id`) to `src/os/compositor/wm_theme_bootstrap.spl`; hardened `scripts/audit/wm-single-codebase-guard.shs` with check #7 requiring both delegations (`15/15` selftests); extended `test/01_unit/os/compositor/wm_host_simpleos_parity_spec.spl`. |
| **Wave A2** (`DesktopShell` Decoupling) | **Implemented** | `src/os/desktop/shell_sosix_provider.spl`, `src/os/desktop/shell.spl` + `_DesktopShell/{shell_input,shell_runtime,shell_workspace}_methods.spl` (removed direct `os.kernel.*`, `os.userlib.syscall_raw`, `g_vfs_*`, `extern fn serial_println`, and `simpleos_wm_theme_bootstrap` imports; wired `wm_theme_install`) |
| **Wave B2** (`os.sosix.{share,queue_notify}` Decoupling & Fence Deadline Expiry) | **Implemented** | `src/os/sosix/share_notify_provider.spl` (host-memory + kernel-default notification provider & POSIX errno constants), `src/os/sosix/{share,queue_notify}.spl` (zero direct `os.kernel.*` imports), `src/os/sosix/host/display_surface_state.spl` (`SosixFenceDeadlineNs`, `SosixFenceNowNs`, `sosix_display_surface_expire_oldest_inflight`, `sosix_display_present_fence_expire_deadline`), `test/01_unit/os/sosix/share_notify_and_fence_deadline_spec.spl` |
| **Wave B3 / C5** (SOSIX Shared App Launch & `host_launcher_service.spl` Deletion) | **Implemented** | `doc/03_plan/ui/host_and_simpleos_wm_shared_app_launch_plan_2026-12-27.md`, `src/os/sosix/{process_launch_runtime_v1,launch_manifest_policy_v1,simpleos_process_launch_backend}.spl`, `src/os/sosix/host/host_process_launch_adapter.spl`, `src/os/desktop/wm_app_launch_coordinator.spl`, decoupled `src/os/services/launcher/*.spl` (`0` kernel/VFS/userlib imports), deleted `src/os/services/launcher/host_launcher_service.spl` (`-583` LOC), ratcheted `scripts/audit/wm-single-codebase-guard.shs` |
| **Wave D** (Fail-Closed Guard & Unit Specs) | **Implemented** | `scripts/audit/wm-single-codebase-guard.shs` (`--selftest` 9/9, `--repo` 13 files, `--strict-wave-c`), `test/01_unit/os/compositor/wm_sosix_zero_diff_wave_ab_spec.spl`, `test/01_unit/lib/nogc_async_mut/wm/sosix_wm_session_spec.spl`, `test/01_unit/os/desktop/shell_sosix_provider_spec.spl` |
