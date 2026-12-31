# Drawing 3D scenes on the graphics card

> Draw a 3D scene with the GPU and read the image, without a window.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 10 | 10 | 0 | 0 |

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
The renderer needs a Vulkan 1.1 driver with a graphics queue. It opens no window
and needs no display. The scenarios below draw only where such a driver exists.
Elsewhere they print `not run:` and the reason, and prove nothing.

It draws unlit and Phong materials without textures. Physically based materials
get Phong lighting, as in ForwardRenderer3D. Shadows and transparency are
missing. To show frames in an Engine3D window use GpuPainter3D, see
engine3d_gpu_painter_spec.

The image is close to the CPU's, not identical:
- colours may differ by 1 of 255,
- pixels on the edge of a triangle may go to the other side,
- triangles that reach behind the camera are cut at the near plane,
- an orthographic camera with a far plane beyond 10000 cannot order meshes that
  are less than about 0.01 apart. A perspective camera can.

## Verification guidance and troubleshooting
| You see | Reason | What to do |
|---|---|---|
| `Vulkan: cannot load ...` | No Vulkan loader is installed | Install the driver of the graphics card |
| `... has no graphics support` | The first device can only compute | Select another device with SLANG_VK_DEVICE |
| `uploads` grows every frame | A mesh changes every frame, so all are sent again | Move the node instead of the vertices |
| Frames cost more than the GPU's time | Every frame checks all vertices for changes on the CPU | Set `fixed_meshes` if no mesh changes in place |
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

#### gives the CPU renderer's picture for turned, stretched and shiny meshes

- Move the camera and light a wide highlight with three lights
- Turn the ball and stretch it along one axis
- Move the whole scene ten million units away
- Look at a plane from above, then from below


<details>
<summary>Executable SSpec</summary>

Runnable source: 29 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val missing = reason_without_gpu()
if missing != "":
    print "not run: {missing}"
else:
    step("Move the camera and light a wide highlight with three lights")
    var scene = scene_with_camera()
    scene.nodes.set_position(scene.camera, Vec3(x: 0.8, y: 0.5, z: -0.5))
    put_light(scene, directional_light(Vec3(x: 0.1, y: -0.1, z: 1.0), EngineColor.white(), 0.5), Vec3.zero())
    put_light(scene, point_light(EngineColor(r: 1.0, g: 0.2, b: 0.2, a: 1.0), 1.0, 5.0), Vec3(x: 2.0, y: 0.0, z: 1.0))
    put_light(scene, point_light(EngineColor(r: 0.2, g: 0.2, b: 1.0, a: 1.0), 1.0, 5.0), Vec3(x: -2.0, y: 1.0, z: 1.0))
    val ball = put_mesh(scene, create_sphere(1.2, 24, 16), phong_material(EngineColor(r: 0.4, g: 0.4, b: 0.3, a: 0.5), 0.0), Vec3(x: 0.6, y: 0.2, z: 5.0))
    step("Turn the ball and stretch it along one axis")
    scene.nodes.set_rotation(ball, Quaternion.from_axis_angle(Vec3(x: 0.3, y: 0.5, z: 1.0).normalized(), Angle(radians: 0.9)))
    scene.nodes.set_scale(ball, Vec3(x: 1.5, y: 0.7, z: 1.0))
    expect_same_picture("turned", scene)
    step("Move the whole scene ten million units away")
    var remote = scene_with_camera()
    val there = 10000000.0
    remote.nodes.set_position(remote.camera, Vec3(x: there, y: 0.0, z: there))
    put_light(remote, point_light(EngineColor.white(), 2.0, 5.0), Vec3(x: there + 1.5, y: 1.0, z: there + 2.0))
    put_mesh(remote, create_sphere(1.2, 24, 16), phong_material(EngineColor(r: 0.5, g: 0.8, b: 0.9, a: 1.0), 0.0), Vec3(x: there, y: 0.0, z: there + 5.0))
    expect_same_picture("remote", remote)
    step("Look at a plane from above, then from below")
    for angle in [-1.2, 1.2]:
        var flat = scene_with_camera()
        put_light(flat, sun(), Vec3.zero())
        val plane = put_mesh(flat, create_plane(3.0, 3.0), phong_material(EngineColor(r: 0.4, g: 0.7, b: 0.3, a: 1.0), 4.0), Vec3(x: 0.1, y: 0.1, z: 5.0))
        flat.nodes.set_rotation(plane, Quaternion.from_axis_angle(Vec3(x: 1.0, y: 0.0, z: 0.0), Angle(radians: angle)))
        expect_same_picture("plane", flat)
```

</details>

#### shows the nearest mesh whichever is drawn first

- Put a red box in front of a green one, and attach the red one first
- Attach the green one first: the picture stays the same
   - Expected: result.differing equals `NONE`
- Put two boxes in the same place: the one attached first stays
- Put boxes 0.5 apart, 60 units away, where the camera sees from 0.00001 to 10000


<details>
<summary>Executable SSpec</summary>

Runnable source: 29 lines folded for reproduction.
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
    step("Put two boxes in the same place: the one attached first stays")
    var same_place = scene_with_camera()
    put_mesh(same_place, create_cube(1.5), red, near)
    put_mesh(same_place, create_cube(1.5), green, near)
    expect_same_picture("same place", same_place)
    step("Put boxes 0.5 apart, 60 units away, where the camera sees from 0.00001 to 10000")
    var thin_gap = scene_with_depth_range(0.00001, 10000.0)
    put_mesh(thin_gap, create_cube(20.0), red, Vec3(x: 0.0, y: 0.0, z: 70.5))
    put_mesh(thin_gap, create_cube(20.0), green, Vec3(x: 3.0, y: 0.0, z: 70.0))
    expect_same_picture("thin gap", thin_gap)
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

#### notices edited meshes unless they are declared fixed

- Draw a box, then a wider one with as many vertices
- Draw it with other indices, so that some sides are missing
- Set fixed_meshes to save the check: an edit is then not noticed
   - Expected: renderer.uploads equals `sent`
- Call forget_meshes after the edit to send the meshes again
   - Expected: renderer.uploads equals `sent + 1`
   - Expected: compare(fresh, before).differing equals `NONE`


<details>
<summary>Executable SSpec</summary>

Runnable source: 37 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val missing = reason_without_gpu()
if missing != "":
    print "not run: {missing}"
else:
    match GpuForwardRenderer3D.create(WIDTH, HEIGHT):
        Err(reason): expect(reason).to_equal("")
        Ok(renderer):
            val material = unlit_material(EngineColor.red())
            val place = Vec3(x: 0.3, y: 0.2, z: 5.0)
            step("Draw a box, then a wider one with as many vertices")
            var small = scene_with_camera()
            put_mesh(small, create_cube(1.0), material, place)
            val before = image_from(renderer, small)
            var wide = scene_with_camera()
            put_mesh(wide, create_cube(1.8), material, place)
            val wider = image_from(renderer, wide)
            expect(compare(wider, draw_on_cpu(wide)).differing).to_be_less_than(EDGE_PIXELS_ALLOWED + 1)
            expect(compare(wider, before).differing).to_be_greater_than(EDGE_PIXELS_ALLOWED)
            step("Draw it with other indices, so that some sides are missing")
            val box = create_cube(1.8)
            var indices = box.indices
            for i in 0..indices.len():
                if i >= 6: indices[i] = indices[0]
            var open_box = scene_with_camera()
            put_mesh(open_box, MeshData(vertices: box.vertices, indices: indices, aabb_min: box.aabb_min, aabb_max: box.aabb_max), material, place)
            expect(compare(image_from(renderer, open_box), draw_on_cpu(open_box)).differing).to_be_less_than(EDGE_PIXELS_ALLOWED + 1)
            val sent = renderer.uploads
            step("Set fixed_meshes to save the check: an edit is then not noticed")
            renderer.fixed_meshes = true
            image_from(renderer, small)
            expect(renderer.uploads).to_equal(sent)
            step("Call forget_meshes after the edit to send the meshes again")
            renderer.forget_meshes()
            val fresh = image_from(renderer, small)
            expect(renderer.uploads).to_equal(sent + 1)
            expect(compare(fresh, before).differing).to_equal(NONE)
            renderer.destroy()
```

</details>

#### skips meshes outside the view and draws the others in their own colours

- Attach a box far to the left, then one across the left edge and one in the middle
- Two boxes are drawn, as on the CPU
   - Expected: renderer.stats.draw_calls equals `TWICE`


<details>
<summary>Executable SSpec</summary>

Runnable source: 17 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val missing = reason_without_gpu()
if missing != "":
    print "not run: {missing}"
else:
    step("Attach a box far to the left, then one across the left edge and one in the middle")
    var scene = scene_with_camera()
    put_mesh(scene, create_cube(1.0), unlit_material(EngineColor.white()), Vec3(x: -40.0, y: 0.0, z: 6.0))
    put_mesh(scene, create_cube(2.0), unlit_material(EngineColor.red()), Vec3(x: -4.8, y: 0.0, z: 6.0))
    put_mesh(scene, create_cube(1.0), unlit_material(EngineColor.green()), Vec3(x: 0.5, y: 0.0, z: 6.0))
    step("Two boxes are drawn, as on the CPU")
    expect_same_picture("two of three", scene)
    match GpuForwardRenderer3D.create(WIDTH, HEIGHT):
        Err(reason): expect(reason).to_equal("")
        Ok(renderer):
            image_from(renderer, scene)
            expect(renderer.stats.draw_calls).to_equal(TWICE)
            renderer.destroy()
```

</details>

#### leaves out triangles that name missing vertices

- Take a box whose last triangle names vertex 9999, and one names -1
- The other triangles are drawn as on the CPU, and a box behind the camera is not


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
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
    put_mesh(scene, create_cube(1.0), unlit_material(EngineColor.red()), Vec3(x: 0.0, y: 0.0, z: -9.0))
    step("The other triangles are drawn as on the CPU, and a box behind the camera is not")
    expect_same_picture("damaged box", scene)
```

</details>

#### gives a reason for a size it cannot draw and resizes to one it can

- Ask for an image without a width
- Resize a small renderer, first to a size that is too large
   - Expected: renderer.width equals `WIDTH / 2`
- Then to 96 by 64, and draw at that size
- After destroy, drawing and reading give a reason


<details>
<summary>Executable SSpec</summary>

Runnable source: 30 lines folded for reproduction.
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
            step("After destroy, drawing and reading give a reason")
            renderer.destroy()
            match renderer.get_pixels():
                Ok(_): expect("pixels").to_equal("an error")
                Err(reason): expect(reason).to_contain("destroyed")
            match renderer.render_scene(scene.nodes, scene.components, scene.camera):
                Ok(_): expect("a picture").to_equal("an error")
                Err(reason): expect(reason).to_contain("closed")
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
| Total scenarios | 10 |
| Active scenarios | 10 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


## Related Documentation

- **Plan:** `doc/03_plan/ui/graphics/engine/game_engine_2d3d_unification_plan_2026-06-12.md`
- **Design:** `doc/05_design/simple_3d_graph_ir.md`
- **Research:** `doc/01_research/ui/graphics/3d/game_engine_3d_integration.md`


</details>
