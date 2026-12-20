# `cuda_available` re-export ambiguity drops the whole module to the interpreter (2026-11-30)

**Status:** fixed in the Rust seed (lane `work/gpu-w4-jit-20261130`). Pre-existing on
`origin/release/1.0.0`.

## Symptom

`simple run` of any program that reaches `src/lib/gc_async_mut/gpu/engine2d/cuda_session.spl`
(e.g. `Engine2D.probe_backend_viable("cuda")`) printed:

```
[jit-fallback] HIR lowering error: ambiguous call to `cuda_available`: 2 co-compiled definitions
(src/lib/gc_async_mut/cuda/mod.spl, src/lib/nogc_sync_mut/cuda/mod.spl) and
src/lib/gc_async_mut/gpu/engine2d/cuda_session.spl neither defines nor imports it ...
```

and the whole unit ran in the interpreter.

## Root cause (corrected)

Not the multi-line braced import: a one-line `use pkg.{f}` fails the same way. The trigger
is a package whose `__init__.spl` re-exports with a **bare `export f`** while the body lives
in a sibling file (`gc_async_mut/cuda/__init__.spl` + `mod.spl`). The loader records the
import binding against the `__init__.spl` owner, splices the sibling in under the
sibling's owner (`load_matching_package_siblings`), and emits no edge between the two.
`Lowerer::flatten_reexport_definer` therefore found no definer and, with the co-compiled
`nogc_sync_mut/cuda/mod.spl` duplicate, reported the call ambiguous. An
`export use pkg.mod.{f}` facade resolved correctly. Every duplicated name of that package
(`cuda_launch_kernel`, ...) had the same defect; the first error hid the rest.

Interpreter divergence found on the way: with the same two-package repro the interpreter
printed `a=1 b=1` (the wrong body for `pb`). With the loader binding both the JIT and the interpreter print `a=1 b=2`.

## Fix

1. The module loader records, for each name a package `__init__.spl` exports with a
   bare `export f`, an import binding `__init__ -> <sibling>` when exactly one sibling
   (never `__init__`/`mod_stub`) defines `f` (`append_package_bare_export_binding_markers`).
   The existing re-export walk then reaches the sibling's body. Glob facades
   (`export use sub.*`) and names the `__init__` does not export are unchanged; two
   defining siblings record no edge (fail-closed, ambiguous). Tests:
   `hir::lower::tests::package_init_reexport_tests` (through the real module loader).
   A first attempt hopped from any `__init__` owner to its siblings inside
   `flatten_reexport_definer`; review found it broke glob facades and let `use pkg.*`
   bind non-exported sibling helpers, which two of those tests pin.
2. With the unit now JIT-compiled, `cuda_font_atlas_composite_ptx()` (body = one
   `"""..."""` literal) trapped (SIGILL, `udf #0xc11f`): HIR dropped a plain string
   statement as a docstring even when it is the implicit tail of a `-> text` function.
   It is now kept as the value tail. Test:
   `function_tests::triple_quoted_string_tail_of_text_function_is_the_return_value`.
3. The hybrid-interp-splice lane rejected three private functions imported cross-module
   that the full-interpreter fallback accepted; they are now `pub`
   (`metal_sffi_set_bytes_ptr_raw`, `metal_sffi_buffer_upload_ptr_raw`,
   `vulkan_sffi_dispatch_nobarrier`).

## Still open

- `Engine2D.probe_backend_viable("cuda_vulkan")` under the JIT: `probe_cuda_vulkan_2d()`
  now reports `Initialized`, but the 8x8 surface probe returns
  `readback_unproven handle=0 source=host_cache_after_device_copy`.
- Interpreter / `simple test` lane: `cuda_vulkan` stays "probe not initialized"
  (`Vulkan external memory/semaphore FD interop unavailable`). The interpreter's
  `rt_vulkan_init` (`interpreter_extern/gpu.rs`) builds its own `VK_STATE`, while
  `rt_vulkan_supports_external_interop` / `rt_vulkan_device_uuid_identity` /
  `rt_cuda_vulkan_interop_supported` read the compiled runtime's `STATE`
  (`selected_vulkan_device_uuid_and_interop`), which the interpreter never fills.
- `cuda_font_atlas_composite_ptx_trusted()` returns false in both lanes (provenance
  hashes), so the pinned font PTX is not installed.
