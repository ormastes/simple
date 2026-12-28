# Two library modules the self-hosted compiler refuses (2026-12-28)

**Status:** fixed in the change that adds this file. The Rust seed accepts both;
the self-hosted Stage 2 compiler stops the build.

- `src/lib/nogc_sync_mut/ui/gui_renderer.spl`: six `_gui_end_call(lease.?)`
  calls pass `_GuiCallLease?` where `_GuiCallLease` is declared. They now use
  `lease.unwrap()` after the existing presence check. This is the rest of
  `gui_renderer_optional_lease_refused_2026-12-23`.
- `src/lib/nogc_async_mut/ndarray/mod.spl`: four functions declared to return
  `BoolVal` returned a bare `false`. They now return `BoolVal.new(false)`.
