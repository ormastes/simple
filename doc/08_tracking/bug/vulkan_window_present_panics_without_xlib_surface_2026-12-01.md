# Vulkan window present aborts the process when the instance has no Xlib surface extension (2026-12-01)

**Status:** fixed in source 2026-12-01 (todo 519), effective after a seed redeploy; the on-device present itself stays blocked here (todo 518, no window-system surface extension). **Severity:** medium (crash instead of a refused backend).

## Symptom

`Engine2D.create_vulkan_window_present(256, 256, false)` under `DISPLAY=:99`
(Xvfb) aborts the process, rc 134, with either
`VK_ICD_FILENAMES=.../nvidia_icd.json` or `.../lvp_icd.json`:

```
=== PANIC ===
Message: Unable to load create_xlib_surface_khr
Location: .../vendor/ash/src/extensions_generated.rs:10312:29
thread caused non-unwinding panic. aborting.
```

The panic is on the runtime's winit event-loop thread
(`simple_runtime::vulkan::window::WindowManager`), so the caller never sees
the `Err(reason)` the constructor is declared to return.

## Cause

Neither ICD advertises a window-system surface extension on this host
(`vulkaninfo`, `DISPLAY=:99`): lavapipe lists `VK_KHR_surface` and
`VK_EXT_headless_surface`, NVIDIA lists `VK_KHR_surface` and
`VK_EXT_display_surface_counter`; no `VK_KHR_xlib_surface`, no
`VK_KHR_xcb_surface`. `VulkanInstance` (`runtime/src/vulkan/instance.rs`)
enables `xlib_surface` only when the loader has it, which is right, but
`Surface::new_xlib` then calls `create_xlib_surface_khr` without checking
that the extension was enabled, and ash panics on the unloaded entry point.
`Surface::new_headless` does check (`has_headless_surface()`), and fails
closed with `VK_EXT_headless_surface was not enabled by this Vulkan instance`.

## Expected

`rt_vulkan_init_window_present` and `rt_vulkan_init_external_window_present`
return 0 with an error such as `VK_KHR_xlib_surface was not enabled by this
Vulkan instance`, so `SIMPLE_GUI_BACKEND=vulkan-window` falls back to the
software raster (`hosted_entry.spl`,
`vulkan-window-adoption-failed reason=... fallback=software`) instead of
taking the hosted WM down.

## Fix

Seed-side: record `xlib_surface_enabled` on `VulkanInstance` and guard
`Surface::new_xlib` the way `new_headless` is guarded. Needs a seed redeploy.

## Consequence for GPU offload

No window swapchain can be created on the GB10 host, so the on-device
content-window path
(`doc/03_plan/ui/gpu_offload/ondevice_present_path_2026-12-01.md`) has no
end-to-end lane here. Only the external-window entry point was not run; it
goes through the same `Surface::new_xlib`.

## Fix (2026-12-01, work/gpu-small-fixes-20261201)

`VulkanInstance` keeps the list of extensions it was created with
(`has_enabled_extension` / `require_enabled_extensions`). `Surface::new_xlib`
requires `VK_KHR_surface` + `VK_KHR_xlib_surface`, and the winit path checks
`ash_window::enumerate_required_extensions(display)` before
`ash_window::create_surface`. Both return
`Feature not supported: VK_KHR_xlib_surface was not enabled by this Vulkan instance`.
Repro (`Engine2D.create_vulkan_window_present(256, 256, false)`, `DISPLAY=:99`):
deployed seed `db800f2d82523104` rc 134; staged seed `d550e0d046c6814e`
(vulkan,cuda) rc 0 with that Err, nvidia and lavapipe ICDs. The
external-window entry shares the guarded `Surface::new_xlib` and was not run.
