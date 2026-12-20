# DirectX Full-Stack Feature Expert

Use `doc/04_architecture/directx_full_stack.md`, `doc/05_design/directx_full_stack.md`, and `doc/07_guide/ui/directx_full_stack_guide.md` as the canonical references. Feature state is recorded in `.spipe/directx_full_stack/state.md` (`Status: DONE`).

Key invariants to preserve:
- **Fail-closed provenance:** Never report `backend: "directx"` unless a real hardware adapter produced `source == "device_readback"` (or direct swapchain present) with matching `width * height` pixel count. Reject WARP / `Microsoft Basic Render Driver` / `Microsoft Basic Display Adapter` / `directx-software-emulation`.
- **Single wheel-sign boundary:** `spl_winit` and `winit_sffi` preserve raw winit `+up` delta at `rt_winit_event_wheel_y_milli`; `host_gui.spl` owns the flip to canonical `+down`.
- **No unbacked externs:** Route optional `spl_winit` accessors through `GuiRenderer`'s `DynLib` + `spl_wffi_call_i64` helper. Register every new `rt_win32_*` symbol across `hosted_win32.c`, `hosted/win32.rs`, `win32_hosted.rs`, `interpreter_extern/mod.rs`, `runtime_symbols.rs`, and `codegen/runtime_sffi.rs`.
- **Windows event loop:** `platform_event.spl` routes Windows `EventBackend.Iocp` through the canonical `rt_event_loop_*` `WSAPoll` implementation (`runtime_native.c` + `interpreter_event_loop.rs`). Always handle `lp->len == 0` without calling `WSAPoll` (which fails with `WSAEINVAL`).
- **Frozen repo splits:** Product changes for `src/app/browser` and `src/os` land in `ormastes/simple-browser` and `ormastes/simple-os` respectively — never modify frozen prefixes in `ormastes/simple` without split-owner authorization.
- **Rust toolchain on Windows host:** Use `cargo +stable-x86_64-pc-windows-gnu` (MSVC lacks `link.exe`).
