# Drawing 3D scenes on the graphics card

> Draw a 3D scene with the GPU and read the image, without a window.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 7 | 7 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Drawing 3D scenes on the graphics card

Draw a 3D scene with the GPU and read the image, without a window.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Other |
| Status | Active |
| Requirements | N/A |
| Plan | doc/03_plan/ui/graphics/engine/game_engine_2d3d_unification_plan_2026-06-12.md |
| Design | doc/05_design/simple_3d_graph_ir.md |
| Research | doc/01_research/ui/graphics/3d/game_engine_3d_integration.md |
| Source | `test/03_system/engine/render_3d_gpu_spec.spl` |
| Updated | 2026-12-31 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Draw a 3D scene with the GPU and read the image, without a window.
This manual is for people who draw 3D scenes with the engine and need more speed
than the CPU gives. It also says where the image differs from the CPU renderer's.

**Requirements:** N/A
**Plan:** doc/03_plan/ui/graphics/engine/game_engine_2d3d_unification_plan_2026-06-12.md
**Design:** doc/05_design/simple_3d_graph_ir.md
**Research:** doc/01_research/ui/graphics/3d/game_engine_3d_integration.md

## Operator workflow
1. Put a camera, lights and meshes into a node store and a component registry,
   as for ForwardRenderer3D.
2. Create a GpuForwardRenderer3D. If that fails, read the reason and draw with
   ForwardRenderer3D instead. The GPU renderer never does so by itself.
3. Call `render_scene`, then `get_pixels` or `get_rgba`.
4. Call `destroy` when you are done.
5. Time a native build with test/05_perf/graphics_3d/bench_gpu_forward_3d.spl.

## Compatibility and limitations
The renderer needs a Vulkan 1.0 driver with a graphics queue. It opens no window
and needs no display. The scenarios below draw only where such a driver exists.
Elsewhere they print `not run:` and the reason, and prove nothing.

It draws unlit and Phong materials without textures. Physically based materials
get Phong lighting, as in ForwardRenderer3D. Shadows, transparency and window
output are missing.

The image is close to the CPU's, not identical:
- colours may differ by 1 of 255,
- pixels on the edge of a triangle may go to the other side,
- triangles that reach behind the camera are cut at the near plane.

## Verification guidance and troubleshooting
| You see | Reason | What to do |
|---|---|---|
| `Vulkan: cannot load ...` | No Vulkan loader is installed | Install the driver of the graphics card |
| `... has no graphics support` | The first device can only compute | Select another device with SIMPLE_VK_DEVICE |
| `uploads` grows every frame | A mesh changes every frame, so all are sent again | Move the node instead of the vertices |
| An empty image | The scene was drawn without its camera node | Pass the node that carries the Camera component |

## Scenarios

### 3D rendering on the GPU

#### draws a lit ball or says why the GPU cannot be used

- Build a scene with a camera, a sun and a ball
- Create a renderer of 96 by 64 pixels on the GPU
- Draw the scene and read the image
- The ball is in the middle and the corner stays empty
   - Exec capture: after_step
   - Evidence: execution result verified by 2 expected checks
   - Expected: renderer.stats.draw_calls equals `ONCE`
   - Expected: pixels[0] equals `EMPTY`
- Release the GPU
- Without a GPU there is a reason, and nothing was drawn on the CPU instead
   - Expected: reason equals `reason_without_gpu()`


<details>
<summary>Executable SSpec</summary>

Runnable source: 21 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Build a scene with a camera, a sun and a ball")
val scene = sunlit_ball()
step("Create a renderer of 96 by 64 pixels on the GPU")
match GpuForwardRenderer3D.create(WIDTH, HEIGHT):
    Ok(renderer):
        step("Draw the scene and read the image")
        val pixels = image_from(renderer, scene)
        step("The ball is in the middle and the corner stays empty")
        val middle = pixels[HEIGHT / 2 * WIDTH + WIDTH / 2]
        print "device={renderer.device_name()} draw_calls={renderer.stats.draw_calls} triangles={renderer.stats.triangles} middle={middle} corner={pixels[0]}"
        expect(renderer.device_name().len()).to_be_greater_than(NONE)
        expect(renderer.stats.draw_calls).to_equal(ONCE)
        expect(channel(middle, 0)).to_be_greater_than(channel(middle, 2))
        expect(pixels[0]).to_equal(EMPTY)
        step("Release the GPU")
        renderer.destroy()
    Err(reason):
        step("Without a GPU there is a reason, and nothing was drawn on the CPU instead")
        print "not run: {reason}"
        expect(reason).to_equal(reason_without_gpu())
        expect(reason).to_contain("Vulkan")
```

</details>

#### gives the CPU renderer's picture for every kind of light and material

- Draw a ball in sunlight on the GPU and on the CPU
- Light it with a coloured lamp that fades with distance
- Light it with a spotlight, so that part of it stays dark
- Draw an unlit box, which ignores all lights


<details>
<summary>Executable SSpec</summary>

Runnable source: 21 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val missing = reason_without_gpu()
if missing != "":
    print "not run: {missing}"
else:
    step("Draw a ball in sunlight on the GPU and on the CPU")
    expect_same_picture("sun", sunlit_ball())
    step("Light it with a coloured lamp that fades with distance")
    var lamp = scene_with_camera()
    put_light(lamp, point_light(EngineColor(r: 1.0, g: 0.7, b: 0.4, a: 1.0), 2.0, 4.0), Vec3(x: 1.5, y: 2.0, z: 2.0))
    put_mesh(lamp, create_sphere(1.2, 24, 16), phong_material(EngineColor(r: 0.5, g: 0.8, b: 0.9, a: 1.0), 16.0), Vec3(x: 0.0, y: 0.0, z: 5.0))
    expect_same_picture("lamp", lamp)
    step("Light it with a spotlight, so that part of it stays dark")
    var spot = scene_with_camera()
    put_light(spot, spot_light(Vec3(x: 0.0, y: 0.0, z: 1.0), EngineColor.white(), 3.0, 10.0, 0.99, 0.95), Vec3(x: 0.3, y: 0.2, z: 0.0))
    put_mesh(spot, create_sphere(1.6, 32, 24), phong_material(EngineColor(r: 0.9, g: 0.9, b: 0.3, a: 1.0), 32.0), Vec3(x: 0.0, y: 0.0, z: 5.0))
    expect_same_picture("spot", spot)
    step("Draw an unlit box, which ignores all lights")
    var box = scene_with_camera()
    put_light(box, sun(), Vec3.zero())
    put_mesh(box, create_cube(1.5), unlit_material(EngineColor(r: 0.2, g: 0.6, b: 0.8, a: 1.0)), Vec3(x: 0.4, y: -0.3, z: 5.0))
    expect_same_picture("unlit", box)
```

</details>

#### shows the nearest mesh whichever is drawn first

- Put a red box in front of a green one, and attach the red one first
- Attach the green one first: the picture stays the same
   - Expected: result.differing equals `NONE`


<details>
<summary>Executable SSpec</summary>

Runnable source: 19 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val missing = reason_without_gpu()
if missing != "":
    print "not run: {missing}"
else:
    val red = unlit_material(EngineColor.red())
    val green = unlit_material(EngineColor.green())
    val near = Vec3(x: 0.0, y: 0.0, z: 5.0)
    val far = Vec3(x: 0.0, y: 0.0, z: 9.0)
    step("Put a red box in front of a green one, and attach the red one first")
    var red_first = scene_with_camera()
    put_mesh(red_first, create_cube(1.0), red, near)
    put_mesh(red_first, create_cube(4.0), green, far)
    expect_same_picture("red first", red_first)
    step("Attach the green one first: the picture stays the same")
    var green_first = scene_with_camera()
    put_mesh(green_first, create_cube(4.0), green, far)
    put_mesh(green_first, create_cube(1.0), red, near)
    val result = compare(draw_on_gpu(red_first), draw_on_gpu(green_first))
    expect(result.differing).to_equal(NONE)
```

</details>

#### sends meshes again only when they change

- Draw the ball twice, and move the camera in between
   - Expected: renderer.uploads equals `ONCE`
- Attach a box: the meshes are sent once more and both are drawn
   - Expected: renderer.uploads equals `TWICE`
   - Expected: renderer.stats.draw_calls equals `TWICE`


<details>
<summary>Executable SSpec</summary>

Runnable source: 22 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val missing = reason_without_gpu()
if missing != "":
    print "not run: {missing}"
else:
    match GpuForwardRenderer3D.create(WIDTH, HEIGHT):
        Err(reason): expect(reason).to_equal("")
        Ok(renderer):
            step("Draw the ball twice, and move the camera in between")
            var scene = sunlit_ball()
            image_from(renderer, scene)
            scene.nodes.set_position(scene.camera, Vec3(x: 0.4, y: 0.0, z: 0.0))
            val moved = image_from(renderer, scene)
            expect(renderer.uploads).to_equal(ONCE)
            expect(compare(moved, draw_on_cpu(scene)).differing).to_be_less_than(EDGE_PIXELS_ALLOWED + 1)
            step("Attach a box: the meshes are sent once more and both are drawn")
            put_mesh(scene, create_cube(0.7), unlit_material(EngineColor.green()), Vec3(x: 1.8, y: 0.0, z: 5.0))
            val both = image_from(renderer, scene)
            print "uploads={renderer.uploads} draw_calls={renderer.stats.draw_calls}"
            expect(renderer.uploads).to_equal(TWICE)
            expect(renderer.stats.draw_calls).to_equal(TWICE)
            expect(compare(both, draw_on_cpu(scene)).differing).to_be_less_than(EDGE_PIXELS_ALLOWED + 1)
            renderer.destroy()
```

</details>

#### leaves out triangles that name missing vertices

- Take a box whose last triangle names vertex 9999, and one names -1
- The other triangles are drawn as on the CPU


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val missing = reason_without_gpu()
if missing != "":
    print "not run: {missing}"
else:
    step("Take a box whose last triangle names vertex 9999, and one names -1")
    val box = create_cube(1.5)
    var indices = box.indices
    indices[indices.len() - 1] = 9999
    indices[indices.len() - 4] = -1
    var scene = scene_with_camera()
    put_mesh(scene, MeshData(vertices: box.vertices, indices: indices, aabb_min: box.aabb_min, aabb_max: box.aabb_max), unlit_material(EngineColor.red()), Vec3(x: 0.4, y: 0.3, z: 5.0))
    step("The other triangles are drawn as on the CPU")
    expect_same_picture("damaged box", scene)
```

</details>

#### gives a reason for a size it cannot draw and resizes to one it can

- Ask for an image without a width
- Resize a small renderer, first to a size that is too large
   - Expected: renderer.width equals `WIDTH / 2`
- Then to 96 by 64, and draw at that size


<details>
<summary>Executable SSpec</summary>

Runnable source: 23 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val missing = reason_without_gpu()
if missing != "":
    print "not run: {missing}"
else:
    step("Ask for an image without a width")
    match GpuForwardRenderer3D.create(0, HEIGHT):
        Ok(_): expect("a renderer").to_equal("an error")
        Err(reason): expect(reason).to_contain("0x64")
    match GpuForwardRenderer3D.create(WIDTH / 2, HEIGHT / 2):
        Err(reason): expect(reason).to_equal("")
        Ok(renderer):
            step("Resize a small renderer, first to a size that is too large")
            match renderer.resize(100000, HEIGHT):
                Ok(_): expect("resized").to_equal("an error")
                Err(reason): expect(reason).to_contain("100000x64")
            expect(renderer.width).to_equal(WIDTH / 2)
            step("Then to 96 by 64, and draw at that size")
            match renderer.resize(WIDTH, HEIGHT):
                Err(reason): expect(reason).to_equal("")
                Ok(_): pass_dn
            val scene = sunlit_ball()
            expect(compare(image_from(renderer, scene), draw_on_cpu(scene)).differing).to_be_less_than(EDGE_PIXELS_ALLOWED + 1)
            renderer.destroy()
```

</details>

#### clears the image when the camera is missing

- Draw with a node that carries no camera
   - Expected: pixels.len() equals `WIDTH * HEIGHT`
   - Expected: filled equals `NONE`


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val missing = reason_without_gpu()
if missing != "":
    print "not run: {missing}"
else:
    step("Draw with a node that carries no camera")
    var scene = sunlit_ball()
    val no_camera = scene.nodes.create_node("no camera")
    val pixels = draw_on_gpu(Scene(nodes: scene.nodes, components: scene.components, camera: no_camera))
    var filled = 0
    for p in pixels:
        if p != EMPTY: filled = filled + 1
    expect(pixels.len()).to_equal(WIDTH * HEIGHT)
    expect(filled).to_equal(NONE)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 7 |
| Active scenarios | 7 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


## Related Documentation

- **Plan:** `doc/03_plan/ui/graphics/engine/game_engine_2d3d_unification_plan_2026-06-12.md`
- **Design:** `doc/05_design/simple_3d_graph_ir.md`
- **Research:** `doc/01_research/ui/graphics/3d/game_engine_3d_integration.md`


</details>
