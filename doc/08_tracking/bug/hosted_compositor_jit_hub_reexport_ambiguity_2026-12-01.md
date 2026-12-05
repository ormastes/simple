# Hosted compositor cannot JIT: re-exported/extern names counted as ambiguous (2026-12-01)

**Status:** open. **Seed:** `bin/local/simple` sha256 db800f2d82523104 (vulkan,cuda).
**Found by:** frame-memory callers lane (`work/gpu-frame-memory-callers-20261201`).
**Lane:** separate (seed JIT module loader) — not chased here.

## Symptom

Importing `os.compositor.host_compositor_entry` drops the module to the
interpreter; with `SIMPLE_JIT_STRICT=1`:

```
error: SIMPLE_JIT_STRICT: HIR lowering error: ambiguous call to `getpid`: 3
co-compiled definitions (src/lib/nogc_sync_mut/io/sysinfo_ops.spl,
src/lib/nogc_sync_mut/io_runtime.spl, src/lib/nogc_sync_mut/sffi/system.spl)
and `src/lib/nogc_sync_mut/io/linux_machine_process_origin_v1.spl` neither
defines nor imports it, so no definition can be selected.
```

Fixing that site by hand (`use std.io_runtime.{getpid}` style imports) only
moves the error to the next name — observed in order: `getpid`, then
`is_absolute` (`use nogc_async_mut.platform.{... is_absolute ...}`, which
resolves to `platform/__init__.spl`), then `file_exists`:

```
ambiguous call to `file_exists`: 3 co-compiled definitions
(src/lib/nogc_sync_mut/io/file_ops.spl, src/lib/nogc_sync_mut/io_runtime.spl,
src/lib/nogc_sync_mut/sffi/io.spl) and `src/lib/nogc_async_mut/fs/path.spl`
neither defines nor imports it
```

although `fs/path.spl` has `use std.io.{file_exists, is_dir}`.

## Minimal repro

```simple
use os.compositor.host_compositor_entry.{HostCompositor}
fn main():
    print "ok-hosted"
```

`SIMPLE_JIT_STRICT=1 SIMPLE_JIT_SPEC_ENTRY=1 bin/local/simple run repro.spl` -> exit 1.

## Cause

`src/compiler_rust/compiler/src/pipeline/module_loader.rs` (~725-745) records
an import marker only for a name selectively imported from the module that
DEFINES it. A name imported through a hub that re-exports it (`std.io`,
`nogc_async_mut.platform` -> `platform/__init__.spl`) or declared as an
`extern fn` locally does not count, so the caller "neither defines nor imports".

## Impact

No hosted-compositor frame-memory spec can run under the JIT. Workaround used
by the lane: `test/05_perf/memory/simpleos_compositor_gui_frame_memory_spec.spl`
imports `os.compositor.headless_host_backend` directly.

## Fix direction

Follow re-exports (and local `extern fn` declarations) when recording import
markers, so a selective import through a hub selects the hub's source module.
