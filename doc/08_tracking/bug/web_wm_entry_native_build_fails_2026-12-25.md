# The web window manager entry program does not build natively

- **Status:** verification (P2)
- **Found:** 2026-12-25 at `434c1cd960` plus the change of #20672
- **Updated:** 2026-12-26

## What was run (Linux x86_64)

`src/app/ui/backend_entry_web.spl` starts from source. A native build does not get through:

1. The normal route refuses the Rust seed as its worker: `native-build worker binary is unavailable`. This host has no self-hosted
   compiler.
2. With the seed's own builder (`SIMPLE_NATIVE_BUILD_RUST=1`, cranelift) 795 files compile and 2 fail with `E-OPTION-ARG`:
   `src/lib/common/ui/patch_wire.spl` and `src/lib/common/ui/snapshot_wire.spl`.
3. With those two changed for the test only, the link stops at 272 missing runtime symbols, many of them `rt_cuda_*`.

Peak memory was about 3.3 GB.

Not known: whether a self-hosted compiler shows the same two errors, and whether they are faults of the files or of the seed's check
(`seed_option_arg_false_positive_on_optional_param_2026-12-15.md` describes a false report of this kind).

## To close

Build with a self-hosted compiler first. If the two errors remain, fix them. Then find why the program needs the CUDA symbols.

## Progress (2026-12-26)

1. Checked GitHub RCs (`rc.78`–`rc.85` via `deploy-gh-rc-local.shs`): none currently publishes a Phase-4 full-CLI `simple` binary for `linux-x86_64`.
2. Fixed both `E-OPTION-ARG` errors in `src/lib/common/ui/patch_wire.spl` and `src/lib/common/ui/snapshot_wire.spl` (real missing presence guards on `text?`/`WidgetNode?`).
3. Found and removed why 272 runtime symbols (`rt_cuda_*`, `rt_rocm_*`, `rt_vulkan_*`, `rt_intel_*`, `rt_oneapi_*`, `rt_sdl2_*`, `rt_winit_*`, `rt_metal_*`, `rt_opengl_*`, x86 kernel/virtio/mmio, `rt_ws_mask_bytes`, `rt_tls_*`) were pulled in:
   - `src/app/ui.web/server.spl` imported `os.compositor.host_compositor_entry` (only for `shared_wm_backend_kind_web`) and `os.compositor.simple_web_window_renderer` (only for `WebRenderRequest` construction), pulling 458 compositor/Engine2D/GPU/kernel modules into `backend_entry_web.spl`. Moving `shared_wm_backend_kind_web` to `src/app/ui.web/shared_wm_route.spl` and constructing the request in `src/app/ui.web/web_content_render.spl` reduced the build from 779 to 321 modules and eliminated all ~245 GPU/OS/kernel symbols.
   - `src/app/ui.web/async_ws.spl` called the Rust-only `extern fn rt_ws_mask_bytes`; replaced with pure-Simple XOR masking.
   - `rt_tls_*` comes from `runtime_https_openssl_core.c` (already included by the self-hosted compiler's `runtime_compiler.spl`, and enabled on the seed builder with `SIMPLE_CORE_C_INCLUDE_HTTPS_OPENSSL=1`).
4. Verified with `SIMPLE_LIB=src SIMPLE_NATIVE_BUILD_RUST=1 SIMPLE_CORE_C_INCLUDE_HTTPS_OPENSSL=1`: 321/321 modules compile, 0 failed, links a 3.9 MB native executable in 6.4s that passes live E2E shared-WM login, WebSocket `101`/`snapshot`/`taskbar_model`/`hello`->`capabilities`, and concurrent `GET /`.
5. Left to close: verify the native build with a Phase-4 self-hosted compiler once published.
