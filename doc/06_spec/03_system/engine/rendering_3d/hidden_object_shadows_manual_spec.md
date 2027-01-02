# hidden_object_shadows_manual_spec

> How to get the shadow of an object that is not in the picture itself: behind a wall, or

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 4 | 4 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# hidden_object_shadows_manual_spec

How to get the shadow of an object that is not in the picture itself: behind a wall, or

## At a Glance

| Field | Value |
|-------|-------|
| Category | Other |
| Status | Active |
| Source | `test/03_system/engine/rendering_3d/hidden_object_shadows_manual_spec.spl` |
| Updated | 2027-01-02 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience

How to get the shadow of an object that is not in the picture itself: behind a wall, or
outside the edge of the view. For people who place cameras in a scene and read shadows.

## Operator workflow

1. Turn shadows on: `engine.reference.shadow = Some(ShadowMapConfig.default_config())`.
2. Give the scene a directional light. The first one casts the shadows.
3. Use `pbr_material` for the surface that receives the shadow.
4. Draw with `render_scene(camera)`. To see a hidden object, draw the same scene through a
   second camera.

What the camera sees never decides what casts a shadow. To leave an object out altogether,
remove its mesh.

## Compatibility and limitations

Covers the CPU reference renderer that `Engine3D` uses for PBR materials. Phong and Unlit
surfaces cast shadows on PBR ones, but show none themselves. The GPU forward renderer
draws no shadows of its own. Neither renderer has mirrors, so an object cannot be seen in
one; a second camera is the nearest thing. (`apply_ssr` of the separate `gpu/engine3d` only
reflects what is in the picture already.) Shadows come from one directional light, the first
in the order of the nodes.

## Verification guidance and troubleshooting

A missing shadow usually means that `shadow` is None, or that no light is directional. A
stepped edge comes from the `resolution` of the map, which is spread over the whole scene: a
far away object makes every shadow coarser. `soft_shadows` blurs the edge by one step.

## Scenarios

### Shadows of objects outside the picture

#### keeps the shadow of a car that is hidden behind a wall

- Look at the empty scene: a wall covers the right half of the picture
- Park a car behind the near wall: x -0.75 to -0.25, one unit before the back wall
- No pixel shows the car, and its shadow lies at x 0.25 to 0.75
   - Expected: scene.pixels_of(car) equals `0`
   - Expected: parked equals `[empty[0], SHADED, SHADED, empty[3], empty[4], empty[5], empty[6], empty[7]]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Look at the empty scene: a wall covers the right half of the picture")
var scene = Scene.sunny()
scene.engine.create_mesh_node("near wall", plate(-1.0, 0.0, 3.0), unlit_material(EngineColor.white()))
val empty = scene.lit_row()
step("Park a car behind the near wall: x -0.75 to -0.25, one unit before the back wall")
val car = scene.engine.create_mesh_node("car", plate(-0.75, -0.25, 4.0), pbr_material(GREY, 0.0, 1.0))
val parked = scene.row(scene.camera)
step("No pixel shows the car, and its shadow lies at x 0.25 to 0.75")
expect(scene.pixels_of(car)).to_equal(0)
expect(parked).to_equal([empty[0], SHADED, SHADED, empty[3], empty[4], empty[5], empty[6], empty[7]])
scene.engine.destroy()
```

</details>

#### keeps the shadow of a car outside the edge of the view

- Look at the empty back wall
- Park a car to the right of the picture: x -1.75 to -1.25, two units before the wall
   - Expected: scene.pixels_of(car) equals `0`
   - Expected: parked equals `[empty[0], SHADED, SHADED, empty[3], empty[4], empty[5], empty[6], empty[7]]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Look at the empty back wall")
var scene = Scene.sunny()
val empty = scene.lit_row()
step("Park a car to the right of the picture: x -1.75 to -1.25, two units before the wall")
val car = scene.engine.create_mesh_node("car", plate(-1.75, -1.25, 3.0), pbr_material(GREY, 0.0, 1.0))
val parked = scene.row(scene.camera)
expect(scene.pixels_of(car)).to_equal(0)
expect(parked).to_equal([empty[0], SHADED, SHADED, empty[3], empty[4], empty[5], empty[6], empty[7]])
scene.engine.destroy()
```

</details>

#### keeps the shadow of a car behind the camera

- Park a car two units behind the camera, 7 units before the back wall
   - Expected: scene.pixels_of(car) equals `0`
   - Expected: parked equals `[empty[0], SHADED, SHADED, empty[3], empty[4], empty[5], empty[6], empty[7]]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Park a car two units behind the camera, 7 units before the back wall")
var scene = Scene.sunny()
val empty = scene.lit_row()
val car = scene.engine.create_mesh_node("car", plate(-6.75, -6.25, -2.0), pbr_material(GREY, 0.0, 1.0))
val parked = scene.row(scene.camera)
expect(scene.pixels_of(car)).to_equal(0)
expect(parked).to_equal([empty[0], SHADED, SHADED, empty[3], empty[4], empty[5], empty[6], empty[7]])
scene.engine.destroy()
```

</details>

#### shows the hidden car through a second camera

- Hide a car behind the near wall and put in a second camera that only sees what lies beyond the wall
- The first camera shows none of it; the second shows 2 of 8 columns
   - Expected: scene.pixels_of(car) equals `0`
   - Expected: scene.pixels_of(car) equals `16`
- The first picture is the same after the second was drawn
   - Expected: scene.pixels_of(car) equals `0`
   - Expected: first equals `before`


<details>
<summary>Executable SSpec</summary>

Runnable source: 17 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Hide a car behind the near wall and put in a second camera that only sees what lies beyond the wall")
var scene = Scene.sunny()
scene.engine.create_mesh_node("near wall", plate(-1.0, 0.0, 3.0), unlit_material(EngineColor.white()))
val car = scene.engine.create_mesh_node("car", plate(-0.75, -0.25, 4.0), pbr_material(GREY, 0.0, 1.0))
val second = scene.engine.create_node("second camera")
scene.engine.attach_component(second, Component3D.Camera(data: Camera3DData.orthographic(1.0, 1.0, 3.5, 10.0)))
step("The first camera shows none of it; the second shows 2 of 8 columns")
val before = scene.row(scene.camera)
expect(scene.pixels_of(car)).to_equal(0)
val _ = scene.row(second)
expect(scene.pixels_of(car)).to_equal(16)
step("The first picture is the same after the second was drawn")
val first = scene.row(scene.camera)
expect(scene.pixels_of(car)).to_equal(0)
expect(first).to_equal(before)
expect(first[0]).to_be_greater_than(first[1])
scene.engine.destroy()
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 4 |
| Active scenarios | 4 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>
