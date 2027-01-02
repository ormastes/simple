# Drawing 3D scenes and reading their cost

> Build a 3D scene, draw it and read the figures that tell where the time goes.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 8 | 8 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Drawing 3D scenes and reading their cost

Build a 3D scene, draw it and read the figures that tell where the time goes.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Other |
| Status | Active |
| Requirements | N/A |
| Plan | doc/03_plan/ui/graphics/engine/game_engine_2d3d_unification_plan_2026-06-12.md |
| Design | doc/05_design/simple_3d_graph_ir.md |
| Research | doc/01_research/ui/graphics/3d/game_engine_3d_integration.md |
| Source | `test/03_system/engine/render_3d_performance_spec.spl` |
| Updated | 2027-01-02 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Build a 3D scene, draw it and read the figures that tell where the time goes.
This manual is for people who draw 3D scenes with the engine and want them fast.

**Requirements:** N/A
**Plan:** doc/03_plan/ui/graphics/engine/game_engine_2d3d_unification_plan_2026-06-12.md
**Design:** doc/05_design/simple_3d_graph_ir.md
**Research:** doc/01_research/ui/graphics/3d/game_engine_3d_integration.md

## Operator workflow
1. Put a camera, a light and meshes into a node store and a component registry.
2. Draw with ForwardRenderer3D for Phong and unlit materials, or with
   ReferenceRenderer3D for physically based ones.
3. Read `vertices_shaded` and `pixels_tested`, or `meshes_drawn` and `pixels_shaded`, after
   a frame.
4. Time a native build with test/05_perf/graphics_3d/bench_forward_reference_3d.spl.

## Compatibility and limitations
Both renderers run on the CPU, on one thread. So does the engine's Vulkan 3D
backend, despite its name. To draw on the GPU use GpuForwardRenderer3D, see
render_3d_gpu_spec.

The figures count work. They are the same on every machine, so they show whether
a change makes a scene cheaper, but not how many milliseconds a frame takes.
Timings from an interpreted run say nothing about a compiled program.

## Verification guidance and troubleshooting
| You see | Reason | What to do |
|---|---|---|
| `vertices_shaded` near three times the triangle count | Triangles do not share vertices | Index the mesh so that neighbours use the same vertex |
| `pixels_tested` far above the size of the image | Forward meshes cover each other | Use ReferenceRenderer3D, which shades only what is visible, or leave hidden meshes out |
| `meshes_drawn` near the number of all meshes | One mesh holds much that is out of view | Split large meshes; a mesh is skipped only when all of it is outside the view |
| `pixels_shaded` is 0 | Nothing is in front of the camera | The camera looks along +Z; check positions and the near plane |
| An empty image | The scene was drawn without its camera node | Pass the node that carries the Camera component |

## Scenarios

### 3D rendering performance

#### draws a lit ball in the middle of the image

- Create a node store for positions and a registry for what the nodes are
- Add a camera. At the origin it looks along +Z
- Add a sun that shines along +Z
- Add a red ball five units in front of the camera
- Create a renderer of 48 by 48 pixels, clear it and draw
- Read the image: the ball is red in the middle and the corner stays empty
   - Exec capture: after_step
   - Evidence: execution result verified by 2 expected checks
   - Expected: renderer.pixels[0] equals `EMPTY`
   - Expected: renderer.stats.draw_calls equals `ONE_MESH`


<details>
<summary>Executable SSpec</summary>

Runnable source: 27 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-RENDER3D-PERF-001
step("Create a node store for positions and a registry for what the nodes are")
var nodes = NodeStore3D.create()
var components = ComponentRegistry3D.create()
step("Add a camera. At the origin it looks along +Z")
val camera = nodes.create_node("camera")
components.attach(camera, Component3D.Camera(data: Camera3DData.perspective(Angle(radians: 1.0), 1.0, 0.1, 100.0)))
step("Add a sun that shines along +Z")
val sun = nodes.create_node("sun")
components.attach(sun, Component3D.Light(data: directional_light(Vec3(x: 0.0, y: 0.0, z: 1.0), EngineColor.white(), 0.8)))
step("Add a red ball five units in front of the camera")
val ball = nodes.create_node("ball")
nodes.set_position(ball, Vec3(x: 0.0, y: 0.0, z: 5.0))
components.attach(ball, Component3D.Mesh(mesh: create_sphere(1.0, 16, 8), material: phong_material(EngineColor.red(), 32.0)))
step("Create a renderer of 48 by 48 pixels, clear it and draw")
var renderer = ForwardRenderer3D.create(SIZE, SIZE)
renderer.clear()
renderer.render_scene(nodes, components, camera)
step("Read the image: the ball is red in the middle and the corner stays empty")
val middle = renderer.pixels[SIZE / 2 * SIZE + SIZE / 2]
val red = middle / 16777216
val green = middle / 65536 % 256
print "draw_calls={renderer.stats.draw_calls} triangles={renderer.stats.triangles} vertices_shaded={renderer.vertices_shaded} pixels_tested={renderer.pixels_tested}"
expect(red).to_be_greater_than(100)
expect(red).to_be_greater_than(green)
expect(renderer.pixels[0]).to_equal(EMPTY)
expect(renderer.stats.draw_calls).to_equal(ONE_MESH)
```

</details>

#### lights a shared vertex once however many triangles use it

- Attach one ball, whose neighbouring triangles share their vertices
- Compare vertices_shaded with the mesh: both are 325
   - Exec capture: after_step
   - Evidence: execution result verified by 2 expected checks
   - Expected: renderer.vertices_shaded equals `ball.vertices.len()`
   - Expected: ball.vertices.len() equals `BALL_VERTICES`
- Lighting all 1,728 triangle corners would cost over four times as much


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-RENDER3D-PERF-002
step("Attach one ball, whose neighbouring triangles share their vertices")
val ball = create_sphere(1.0, 24, 12)
var scene = scene_with_camera_and_sun()
put_mesh(scene, ball, phong_material(EngineColor.red(), 32.0), Vec3(x: 0.0, y: 0.0, z: 5.0))
val renderer = draw_forward(scene)
step("Compare vertices_shaded with the mesh: both are 325")
print "vertices={ball.vertices.len()} corners={ball.indices.len()} vertices_shaded={renderer.vertices_shaded}"
expect(renderer.vertices_shaded).to_equal(ball.vertices.len())
expect(ball.vertices.len()).to_equal(BALL_VERTICES)
step("Lighting all 1,728 triangle corners would cost over four times as much")
expect(ball.indices.len()).to_be_greater_than(renderer.vertices_shaded * 4)
```

</details>

#### tests only the pixels a triangle covers, not its bounding box

- Draw a thin triangle from one corner of the image to the other
- Compare pixels_tested with the pixels that were drawn: both are 45
   - Exec capture: after_step
   - Evidence: execution result verified by 2 expected checks
   - Expected: renderer.pixels_tested equals `covered`
   - Expected: covered equals `THIN_TRIANGLE_PIXELS`
- The bounding box is almost the whole image of 2,304 pixels


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-RENDER3D-PERF-003
step("Draw a thin triangle from one corner of the image to the other")
var scene = scene_with_camera_and_sun()
val thin = flat_triangle(Vec3(x: -2.6, y: -2.6, z: 5.0), Vec3(x: 2.6, y: 2.5, z: 5.0), Vec3(x: 2.5, y: 2.6, z: 5.0))
put_mesh(scene, thin, unlit_material(EngineColor.white()), Vec3.zero())
val renderer = draw_forward(scene)
step("Compare pixels_tested with the pixels that were drawn: both are 45")
val covered = drawn_pixels(renderer.pixels)
print "bounding_box={SIZE * SIZE} pixels_tested={renderer.pixels_tested} covered={covered}"
expect(covered).to_be_greater_than(20)
expect(renderer.pixels_tested).to_equal(covered)
expect(covered).to_equal(THIN_TRIANGLE_PIXELS)
step("The bounding box is almost the whole image of 2,304 pixels")
expect(SIZE * SIZE).to_be_greater_than(renderer.pixels_tested * 10)
```

</details>

#### draws exactly the pixels that a test of every pixel finds

- Scatter 8 flat triangles, some of them partly outside the image
- Draw them with the renderer and with a plain test of every pixel
- Compare which triangle every pixel shows
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: wrong equals `NO_PIXELS`


<details>
<summary>Executable SSpec</summary>

Runnable source: 30 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-RENDER3D-PERF-004
step("Scatter 8 flat triangles, some of them partly outside the image")
var scene = scene_with_camera_and_sun()
var plain = PlainRaster(pixels: [EMPTY; SIZE * SIZE], depth: [1.0; SIZE * SIZE])
for i in 0..8:
    val z = 3.0 + i.to_f64() * 0.1
    val corners = [random_corner(z), random_corner(z), random_corner(z)]
    val shade = (i + 1).to_f64() / 64.0
    put_mesh(scene, flat_triangle(corners[0], corners[1], corners[2]), unlit_material(EngineColor(r: shade, g: 0.5, b: 0.25, a: 1.0)), Vec3.zero())
    plain_draw(plain, corners, i + 1)
step("Draw them with the renderer and with a plain test of every pixel")
val renderer = draw_forward(scene)
step("Compare which triangle every pixel shows")
var wrong = 0
var at = 0
while at < SIZE * SIZE:
    val owner = plain.pixels[at]
    # Triangle n has red n / 64: about four steps of 255 between two of
    # them, so one step lost in rounding cannot hide a wrong triangle.
    val red = renderer.pixels[at] / 16777216
    val expected = owner * 255 / 64
    if owner == EMPTY:
        if renderer.pixels[at] != EMPTY: wrong = wrong + 1
    elif red != expected and red != expected - 1:
        wrong = wrong + 1
    at = at + 1
print "pixels={SIZE * SIZE} drawn={drawn_pixels(renderer.pixels)} wrong={wrong}"
expect(drawn_pixels(renderer.pixels)).to_be_greater_than(SIZE * SIZE / 2)
expect(drawn_pixels(renderer.pixels)).to_be_less_than(SIZE * SIZE)
expect(wrong).to_equal(NO_PIXELS)
```

</details>

#### shades each visible pixel once however many surfaces hide behind it

- Draw one physically based cube that fills the image
- Draw it again with six more cubes behind it, the farthest first
- Compare pixels_shaded, 2,304 both times, and the two images
   - Exec capture: after_step
   - Evidence: execution result verified by 3 expected checks
   - Expected: one.pixels_shaded equals `SIZE * SIZE`
   - Expected: seven.pixels_shaded equals `one.pixels_shaded`
   - Expected: count_differences(image_of(one), image_of(seven)) equals `NO_PIXELS`


<details>
<summary>Executable SSpec</summary>

Runnable source: 16 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-RENDER3D-PERF-005
step("Draw one physically based cube that fills the image")
var single = scene_with_camera_and_sun()
put_mesh(single, create_cube(9.0), pbr_material(EngineColor.red(), 0.0, 0.5), Vec3(x: 0.0, y: 0.0, z: 8.0))
val one = draw_reference(single)
step("Draw it again with six more cubes behind it, the farthest first")
var layered = scene_with_camera_and_sun()
for i in 0..6:
    put_mesh(layered, create_cube(9.0), pbr_material(EngineColor.blue(), 0.0, 0.5), Vec3(x: 0.0, y: 0.0, z: 14.0 - i.to_f64()))
put_mesh(layered, create_cube(9.0), pbr_material(EngineColor.red(), 0.0, 0.5), Vec3(x: 0.0, y: 0.0, z: 8.0))
val seven = draw_reference(layered)
step("Compare pixels_shaded, 2,304 both times, and the two images")
print "layers=1 pixels_shaded={one.pixels_shaded} layers=7 pixels_shaded={seven.pixels_shaded}"
expect(one.pixels_shaded).to_equal(SIZE * SIZE)
expect(seven.pixels_shaded).to_equal(one.pixels_shaded)
expect(count_differences(image_of(one), image_of(seven))).to_equal(NO_PIXELS)
```

</details>

#### goes through the meshes in view only, and draws the same picture

- Put one ball in front of the camera and draw it with physically based lighting
- Add one ball behind the camera, one beyond its range and one on each of the four sides
- Read meshes_drawn: one of seven, and not a pixel differs
   - Exec capture: after_step
   - Evidence: execution result verified by 2 expected checks
   - Expected: crowd.meshes_drawn equals `ONE_MESH`
   - Expected: count_differences(image_of(alone), image_of(crowd)) equals `NO_PIXELS`
- Add a ball at the edge, and one whose stored bounding box is out of date: both are drawn
   - Expected: more.meshes_drawn equals `3`


<details>
<summary>Executable SSpec</summary>

Runnable source: 23 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-RENDER3D-PERF-007
step("Put one ball in front of the camera and draw it with physically based lighting")
var scene = scene_with_camera_and_sun()
val ball = create_sphere(1.0, 16, 8)
put_mesh(scene, ball, pbr_material(EngineColor.red(), 0.0, 0.5), Vec3(x: 0.0, y: 0.0, z: 5.0))
val alone = draw_reference(scene)
step("Add one ball behind the camera, one beyond its range and one on each of the four sides")
for at in [Vec3(x: 0.0, y: 0.0, z: -5.0), Vec3(x: 0.0, y: 0.0, z: 150.0), Vec3(x: 9.0, y: 0.0, z: 5.0),
           Vec3(x: -9.0, y: 0.0, z: 5.0), Vec3(x: 0.0, y: 9.0, z: 5.0), Vec3(x: 0.0, y: -9.0, z: 5.0)]:
    put_mesh(scene, ball, pbr_material(EngineColor.red(), 0.0, 0.5), at)
val crowd = draw_reference(scene)
step("Read meshes_drawn: one of seven, and not a pixel differs")
print "meshes={crowd.objects.len()} meshes_drawn={crowd.meshes_drawn}"
expect(crowd.meshes_drawn).to_equal(ONE_MESH)
expect(crowd.pixels_shaded).to_be_greater_than(NO_PIXELS)
expect(count_differences(image_of(alone), image_of(crowd))).to_equal(NO_PIXELS)
step("Add a ball at the edge, and one whose stored bounding box is out of date: both are drawn")
put_mesh(scene, ball, pbr_material(EngineColor.red(), 0.0, 0.5), Vec3(x: 3.0, y: 0.0, z: 5.0))
val stale = MeshData(vertices: ball.vertices, indices: ball.indices, aabb_min: Vec3(x: 90.0, y: 0.0, z: 0.0), aabb_max: Vec3(x: 91.0, y: 1.0, z: 1.0))
put_mesh(scene, stale, pbr_material(EngineColor.white(), 0.0, 0.5), Vec3(x: 0.0, y: 0.0, z: 3.0))
val more = draw_reference(scene)
expect(more.meshes_drawn).to_equal(3)
expect(more.pixels_shaded).to_be_greater_than(crowd.pixels_shaded)
```

</details>

#### never skips a flat mesh that lies exactly on the edge of the range

- Turn the camera in 60 steps, each time with a card exactly at its far plane, 100 units away
- Rounding puts it a hair inside or outside. It counts as in view every time
   - Expected: drawn equals `60`


<details>
<summary>Executable SSpec</summary>

Runnable source: 17 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-RENDER3D-PERF-007
step("Turn the camera in 60 steps, each time with a card exactly at its far plane, 100 units away")
var drawn = 0
for k in 0..60:
    var scene = scene_with_camera_and_sun()
    val turn = Quaternion.from_axis_angle(Vec3(x: 0.3, y: 1.0, z: 0.1).normalized(), Angle(radians: 0.1 * k.to_f64()))
    scene.nodes.set_rotation(scene.camera, turn)
    val node = scene.nodes.create_node("card")
    scene.nodes.set_rotation(node, turn)
    scene.nodes.set_position(node, turn.rotate_vector(Vec3(x: 0.0, y: 0.0, z: 100.0)))
    val card = flat_triangle(Vec3(x: -1.0, y: -1.0, z: 0.0), Vec3(x: 1.0, y: -1.0, z: 0.0), Vec3(x: 0.0, y: 1.0, z: 0.0))
    scene.components.attach(node, Component3D.Mesh(mesh: card, material: pbr_material(EngineColor.red(), 0.0, 0.5)))
    var renderer = ReferenceRenderer3D.create(4, 4)
    renderer.render_scene(scene.nodes, scene.components, scene.camera)
    drawn = drawn + renderer.meshes_drawn
step("Rounding puts it a hair inside or outside. It counts as in view every time")
expect(drawn).to_equal(60)
```

</details>

#### ignores invalid and invisible triangles without spending pixels

- Attach a triangle without area, one outside the image and one with a missing vertex
- Read the figures: nothing was tested and nothing was drawn
   - Exec capture: after_step
   - Evidence: execution result verified by 2 expected checks
   - Expected: renderer.pixels_tested equals `NO_PIXELS`
   - Expected: drawn_pixels(renderer.pixels) equals `NO_PIXELS`


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-RENDER3D-PERF-006
step("Attach a triangle without area, one outside the image and one with a missing vertex")
var scene = scene_with_camera_and_sun()
val white = unlit_material(EngineColor.white())
val point = Vec3(x: 0.0, y: 0.0, z: 5.0)
put_mesh(scene, flat_triangle(point, point, point), white, Vec3.zero())
put_mesh(scene, flat_triangle(Vec3(x: 50.0, y: 0.0, z: 5.0), Vec3(x: 51.0, y: 0.0, z: 5.0), Vec3(x: 50.0, y: 1.0, z: 5.0)), white, Vec3.zero())
val whole = flat_triangle(Vec3(x: -1.0, y: -1.0, z: 5.0), Vec3(x: 1.0, y: -1.0, z: 5.0), Vec3(x: 0.0, y: 1.0, z: 5.0))
put_mesh(scene, compute_aabb(MeshData(vertices: whole.vertices, indices: [0, 1, 7], aabb_min: Vec3.zero(), aabb_max: Vec3.zero())), white, Vec3.zero())
val renderer = draw_forward(scene)
step("Read the figures: nothing was tested and nothing was drawn")
print "pixels_tested={renderer.pixels_tested} drawn={drawn_pixels(renderer.pixels)}"
expect(renderer.pixels_tested).to_equal(NO_PIXELS)
expect(drawn_pixels(renderer.pixels)).to_equal(NO_PIXELS)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 8 |
| Active scenarios | 8 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


## Related Documentation

- **Plan:** `doc/03_plan/ui/graphics/engine/game_engine_2d3d_unification_plan_2026-06-12.md`
- **Design:** `doc/05_design/simple_3d_graph_ir.md`
- **Research:** `doc/01_research/ui/graphics/3d/game_engine_3d_integration.md`


</details>
