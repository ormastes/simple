# Feature Expert — Engine3D CPU rendering and its cost

## Role

Own process knowledge for the two renderers behind `Engine3D` windows:
`ForwardRenderer3D` (Phong and unlit, 8-bit) and `ReferenceRenderer3D`
(physically based, HDR). Both run on the CPU, on one thread.

## Links

- Code: `src/lib/nogc_async_mut/engine/render/` — `renderer3d.spl`,
  `reference_renderer3d.spl`, `triangle_span3d.spl`, `unit_vector3d.spl`,
  `pbr_shading3d.spl`, `post_process.spl`. The `nogc_sync_mut` files of the same
  name only re-export them: change the async ones.
- Manual: `doc/06_spec/03_system/engine/render_3d_performance_spec.md`, generated
  from `test/03_system/engine/render_3d_performance_spec.spl`
- Benchmark: `test/05_perf/graphics_3d/bench_forward_reference_3d.spl`
- 2D counterpart: [engine2d_vulkan_parity](../engine2d_vulkan_parity/skill.md),
  manual `doc/06_spec/03_system/engine/render_2d_backend_choice_spec.md`

## Load-bearing facts

1. **`Engine3D` windows still draw on the CPU.** The GPU path is
   `GpuForwardRenderer3D` (`src/lib/gc_async_mut/engine/render/gpu_forward_renderer3d.spl`),
   which draws `ForwardRenderer3D`'s picture into an image, without a window.
   `gpu/engine3d/backend_vulkan.spl` rasterizes in software and says so in its
   header. Never report its times as GPU times.
2. **Objects cost more than arithmetic.** In a native build one class or struct
   costs about 160 to 180 ns, an array access 1 to 5 ns. A `Vec3` per pixel or
   per row is therefore the first thing to look for. A `struct` is worse than a
   `class`: native code copies it, with the structs inside it, at every call that
   takes it. That is why `LinearRgb` and `MaterialSample3D` are classes that
   nobody changes in place. The hot loops keep scalars and overwrite scratch objects (`UnitVector3D`, `LightIncidence`,
   `PhongShader3D`, `PbrLightSum3D`).
3. **Rows are spans, not box tests.** `edge_crossing` estimates by a division
   and then settles with the edge function itself, so the span is exactly the
   set a test of every pixel finds. Triangles with an area within rounding take
   the box path with both orientations.
4. **The reference renderer shades after visibility.** It keeps the index of the
   nearest triangle per pixel, then shades each pixel once. Hidden layers cost a
   depth test only. `HdrImage3D.texels` still holds one object per shaded pixel.
5. **Work counters are the regression test.** `vertices_shaded`, `pixels_tested`,
   `meshes_drawn` and `pixels_shaded` are the same on every machine. Wall-clock limits are not.

## The GPU path

- `gpu/vulkan/vk_compute.spl` calls the Vulkan loader from Simple, `vk_graphics.spl`
  adds an offscreen triangle pipeline, and `forward_shaders3d.spl` writes the shaders
  with the SPIR-V emitter. No runtime change and no shader compiler is involved.
- `forward_shaders3d.spl` repeats the lighting of `PhongShader3D`. Change both.
- Colours are interpolated linearly on the screen (`NoPerspective`), as on the CPU.
- Changes to meshes are found by reading all of them each frame. In native code
  `val a = object.array` copies the array, an argument does not: that made one frame
  of 524,288 triangles take 300 ms instead of a few.
- `GpuPainter3D` (`gc_async_mut/engine/core/gpu_painter3d.spl`) puts GPU frames into
  `engine.renderer`, so windows and PBR work unchanged. It is opt-in and lives on the
  gc side because the engine core must not import it. Repacking the picture into
  `[i64]` takes most of its time (25 ms at 1080p); showing the GPU image directly in the
  window is the way to remove that.
- `GameLoop3D` needs a native build even without a window: it polls SDL.
- Run the benchmark compiled after every change, not only the spec. The spec is
  interpreted and missed a crash: two modules had a private function of the same name,
  and compiled code called the wrong one. Hence the `_emit_` names in the shaders.
- Depth is reversed (1 near, 0 far) and world positions are relative to the camera, both
  computed in 64 bits before they are sent. Otherwise 32-bit floats lose the digits.
- `vk_close` keeps one instance alive, because NVIDIA's driver can be loaded only
  about 18 times in one process.
- Manual: `doc/06_spec/03_system/engine/render_3d_gpu_spec.md`. Benchmark:
  `test/05_perf/graphics_3d/bench_gpu_forward_3d.spl`.

## Changing the hot loops

- Keep the order of the floating-point operations: the images are pinned
  bit-exactly by `renderer3d_legacy_output_pin_spec.spl`.
- Compare arrays of pixels and depths, not hashes alone, against a copy of the
  previous renderer in the same program.
- Specs run in an interpreter, which hides native defects. Run the benchmark in
  both: the image hashes must agree. Native images were wrong until 2026-12-31,
  see `doc/08_tracking/bug/db/native_float_into_declared_integer_keeps_fraction_2026_12_31.sdn`.
  Write `.to_i64()`, never `val i: i64 = some_float`.
- `objdump -d --disassemble=<function>` and a count of `rt_alloc` calls show
  hidden allocations in a native program at once.
- An interpreter time says nothing. Compile with `--release` and record load.

## What may be skipped

Visibility belongs to the pass. `ReferenceRenderer3D` draws the shadow map from every mesh,
also from those hidden or outside the view; keep it so when adding culling.
`test/03_system/engine/rendering_3d/hidden_object_shadows_manual_spec.spl` checks it: the two
cases outside the view fail as soon as casters are culled with the camera. The GPU
forward renderer has neither shadows nor mirrors.

Whole meshes outside the view are skipped in the camera's own picture and in each mirror's
(`_may_be_seen`), never in the shadow map. The bounds come from the vertices, not from
`aabb_min` and `aabb_max`, which are out of date in meshes that deform; a box of a mesh with
a coordinate that is not finite proves nothing, so such a mesh is always drawn.
The test has a margin for rounding: without one, flat meshes exactly on the near or far plane
vanished in some views. Perspective cameras with near <= 0 or far <= near skip nothing.

Mirrors (`ReferenceRenderer3D.mirrors`, flat PBR meshes) draw the scene again from the
camera's mirror image into a second renderer whose depth is preset to "nearest" outside the
mirror. Oracle in `flat_mirrors_manual_spec.spl`: the mirror picture equals the mirror-image
room drawn directly, to rounding. Phong is one-sided, so a twin must swap plate ends.
