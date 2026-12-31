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

1. **3D has no GPU path.** `gpu/engine3d/backend_vulkan.spl` rasterizes in
   software and says so in its header. Never report a 3D time as a GPU time.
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
5. **Work counters are the regression test.** `vertices_shaded`, `pixels_tested`
   and `pixels_shaded` are the same on every machine. Wall-clock limits are not.

## Changing the hot loops

- Keep the order of the floating-point operations: the images are pinned
  bit-exactly by `renderer3d_legacy_output_pin_spec.spl`.
- Compare arrays of pixels and depths, not hashes alone, against a copy of the
  previous renderer in the same program.
- Specs run in an interpreter, which hides native defects. Run the benchmark in
  both: the image hashes must agree. Native images were wrong until 2026-12-31,
  see `doc/08_tracking/bug/native_typed_int_binding_of_float_expression_stores_heap_address_2026-12-31.md`.
  Write `.to_i64()`, never `val i: i64 = some_float`.
- `objdump -d --disassemble=<function>` and a count of `rt_alloc` calls show
  hidden allocations in a native program at once.
- An interpreter time says nothing. Compile with `--release` and record load.
