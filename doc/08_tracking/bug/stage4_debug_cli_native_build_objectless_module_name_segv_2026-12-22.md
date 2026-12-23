# Stage 4 debug CLI: native-build SIGSEGV reading `source.module_name`

Status: OPEN. Severity: P1. Date: 2026-12-22. Host: macOS arm64.

`simple-debug native-build` (Phase 4a output for `release/1.0.0`) exits 139 while
lowering `lib.common.render_scene.engine_trait` to HIR. Two runs out of two
crashed at the same module, each time with a different garbage address
(`0x4070e14748159e50`, `0x4828f8ac0d325380`).

Stack: `rt_string_len` <- `rt_text_eq_any` <-
`driver_native_parsed_objectless_proof_v1` <- `capture_native_parsed_objectless_v1`
<- `lower_retained_in_open_scope_v1`.

Entry file that reproduces it (12 modules):

```
use std.gc_async_mut.gpu.engine2d.css_opacity_group.{css_opacity_group_composite_pixel}
use std.gc_async_mut.gpu.engine2d.helpers.blur_kernel.{engine2d_blur_step_profile}
use std.common.render_scene.executor.{effect_engine_override_code}

fn main():
    print("{effect_engine_override_code()} {css_opacity_group_composite_pixel(1u32, 2u32, 3)} {engine2d_blur_step_profile(0, 1, 0, 1, 500).len()}")
```

The runs used a longer `main` with the same three imports; this shortened body was
not run separately.

A program that imports only `engine_trait` compiles, and so does one that imports
only `render_scene.scene`. The crash therefore depends on earlier modules, which
points at freed or overwritten memory. The owner of that memory is not identified.

The deployed 2026-12-17 CLI compiles the same file.
