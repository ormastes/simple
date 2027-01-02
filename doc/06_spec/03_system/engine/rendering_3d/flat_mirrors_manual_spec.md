# flat_mirrors_manual_spec

> How to put a mirror into a 3D scene, and what it shows. For people who build scenes with

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 10 | 10 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# flat_mirrors_manual_spec

How to put a mirror into a 3D scene, and what it shows. For people who build scenes with

## At a Glance

| Field | Value |
|-------|-------|
| Category | Other |
| Status | Active |
| Source | `test/03_system/engine/rendering_3d/flat_mirrors_manual_spec.spl` |
| Updated | 2027-01-02 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience

How to put a mirror into a 3D scene, and what it shows. For people who build scenes with
rear-view mirrors, shop windows or polished walls.

## Operator workflow

1. Make a mesh whose corners all lie in one plane, with `pbr_material`.
   `pbr_material(EngineColor.white(), 1.0, 0.0)` is a perfect mirror. A coloured metal
   tints the picture. `metallic` 0 reflects like glass: 4% straight on, more at a slant.
2. Name its node: `engine.reference.mirrors = [node]`.
3. Draw with `render_scene(camera)`.
4. Check that `engine.reference.refused_mirrors` is empty. It lists mirrors that were drawn
   as ordinary surfaces, because they have no flat mesh with a PBR material.

A mirror shows everything on the side you look at it from, also what the camera itself cannot
see: behind a wall, outside the view or behind the camera. Picking a mirror's pixel gives the
mirror, not the object in it. What lies beyond the far distance of the camera, measured along
the way over the mirror, is missing, and so may be anything less than a millimetre in front of it.

## Compatibility and limitations

Covers the CPU reference renderer that `Engine3D` uses for PBR materials; the GPU forward
renderer ignores `mirrors`. Each visible mirror draws the scene once more, and shades only the
pixels it covers. Unsupported: curved or blurred mirrors (`roughness` changes the highlight of
lights only), a reflection in a mirror seen in another mirror, light that a mirror throws onto
other things, and seeing through glass. A normal map bends the light of lamps, not the picture. What a mirror shows goes through the tone curve of PBR
materials, so a Phong or Unlit object looks somewhat different there than directly. Where a
mirror shows no object, it shows `engine.reference.background`.

## Verification guidance and troubleshooting

The strictest check is the twin: the picture in a mirror must equal the picture of a scene
built the other way round behind it, seen without the mirror. A black mirror usually means
that `background` is still black and nothing stands in front of it.

## Scenarios

### Flat mirrors

#### shows a car that is hidden behind a wall

- Park an orange car behind a wall and put a mirror beside it
- No pixel belongs to the car: at its place the wall is in front
   - Expected: slot >= 0 and scene.engine.reference.objects[slot].raw == car.raw is false
   - Expected: scene.owner(13) equals `wall.raw`
- The mirror shows it at x -0.75, and nothing next to it
- Picking that pixel gives the mirror, and the finished picture shows the car too
   - Expected: scene.owner(9) equals `scene.engine.reference.mirrors[0].raw`
- Take the car away: the mirror is empty


<details>
<summary>Executable SSpec</summary>

Runnable source: 20 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Park an orange car behind a wall and put a mirror beside it")
var scene = Scene.corner(chrome())
val wall = scene.add(plate(-4.0, 2.0, -2.0, 2.0), unlit_material(EngineColor.white()))
val car = scene.add(plate(-3.2, 5.5, -2.8, 6.0), unlit_material(ORANGE))
scene.draw()
step("No pixel belongs to the car: at its place the wall is in front")
for slot in scene.engine.reference.object_slots:
    expect(slot >= 0 and scene.engine.reference.objects[slot].raw == car.raw).to_equal(false)
expect(scene.owner(13)).to_equal(wall.raw)
step("The mirror shows it at x -0.75, and nothing next to it")
expect_light(scene.light(9), 0.5, 0.25, 0.0)
expect_light(scene.light(8), 0.0, 0.0, 0.0)
step("Picking that pixel gives the mirror, and the finished picture shows the car too")
expect(scene.owner(9)).to_equal(scene.engine.reference.mirrors[0].raw)
expect((scene.engine.renderer.get_pixels()[7 * 16 + 9] >> 24) & 255).to_be_greater_than(100)
step("Take the car away: the mirror is empty")
scene.engine.components.detach_all(car)
scene.draw()
expect_light(scene.light(9), 0.0, 0.0, 0.0)
scene.engine.destroy()
```

</details>

<details>
<summary>Advanced: equals the same room built the other way round</summary>

#### equals the same room built the other way round

- Draw a room with a lit metal, two shiny parts and a plain wall in a mirror at z = 4
- Draw the twin room behind z = 4 without a mirror
- Every pixel the mirror owns has the same light as in the twin
- The same for a camera without perspective


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Draw a room with a lit metal, two shiny parts and a plain wall in a mirror at z = 4")
step("Draw the twin room behind z = 4 without a mirror")
step("Every pixel the mirror owns has the same light as in the twin")
expect_twins(Camera3DData.perspective(Angle.from_degrees(30.0), 1.0, 0.1, 50.0))
step("The same for a camera without perspective")
expect_twins(Camera3DData.orthographic(1.0, 1.0, 0.1, 50.0))
```

</details>


</details>

#### shows shadows

- Let the sun shine along -X: the mirror throws a shadow on the wall it shows
- Without shadows the wall in the mirror is lit by the sun
- With shadows only the ambient light of 0.1 is left


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Let the sun shine along -X: the mirror throws a shadow on the wall it shows")
var scene = Scene.corner(chrome())
val sun = scene.engine.create_node("sun")
scene.engine.attach_component(sun, Component3D.Light(data: directional_light(Vec3(x: -1.0, y: 0.0, z: 0.0), EngineColor.white(), 1.0)))
scene.add(plate(-3.0, 3.0, -3.0, 7.0), pbr_material(EngineColor.white(), 0.0, 1.0))
step("Without shadows the wall in the mirror is lit by the sun")
scene.draw()
expect(scene.light(7).r).to_be_greater_than(0.3)
step("With shadows only the ambient light of 0.1 is left")
scene.engine.reference.shadow = Some(ShadowMapConfig(resolution: 512, bias: 0.05, normal_bias: 0.0, soft_shadows: false))
scene.draw()
expect_light(scene.light(7), 0.1, 0.1, 0.1)
scene.engine.destroy()
```

</details>

#### leaves out what stands behind the mirror

- Put an orange plate behind the mirror, where its mirror image would be in view


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Put an orange plate behind the mirror, where its mirror image would be in view")
var scene = Scene.corner(chrome())
scene.add(plate(3.0, 4.0, 3.0, 7.0), unlit_material(ORANGE))
scene.draw()
for column in 6..10:
    expect_light(scene.light(column), 0.0, 0.0, 0.0)
scene.engine.destroy()
```

</details>

#### is not hidden by the wall it is set into

- Put a white wall in the plane of the mirror, and add it first


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Put a white wall in the plane of the mirror, and add it first")
var scene = Scene.with_camera(Camera3DData.orthographic(4.0, 1.0, 0.1, 20.0))
val mirror = scene.add(plate(-1.0, 6.0, 1.0, 4.0), chrome())
scene.add(plate(-2.0, 7.0, 2.0, 3.0), unlit_material(EngineColor.white()))
scene.add(plate(-3.0, 3.0, -3.0, 7.0), unlit_material(ORANGE))
scene.engine.reference.mirrors = [mirror]
scene.draw()
for column in 6..10:
    if scene.owner(column) == mirror.raw:
        expect_light(scene.light(column), 0.5, 0.25, 0.0)
expect(scene.owner(5)).to_be_greater_than(-1)
scene.engine.destroy()
```

</details>

#### shows what almost touches a mirror 28 km wide

- Stand a plate 19 cm wide on it, 4 cm in front of the spot that column 7 shows
   - Expected: scene.owner(7) equals `mirror.raw`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
var scene = Scene.with_camera(Camera3DData.orthographic(4.0, 1.0, 0.1, 20.0))
val mirror = scene.add(plate(-10000.0, 10005.0, 10000.0, -9995.0), chrome())
step("Stand a plate 19 cm wide on it, 4 cm in front of the spot that column 7 shows")
scene.add(plate(0.2, 4.6, 0.2, 4.79), unlit_material(ORANGE))
scene.engine.reference.mirrors = [mirror]
scene.draw()
expect(scene.owner(7)).to_equal(mirror.raw)
expect_light(scene.light(7), 0.5, 0.25, 0.0)
scene.engine.destroy()
```

</details>

#### draws two mirrors, textures, ambient light and the background

- Put a second mirror beside the first, and look at a wall that ends halfway
- Both show the red wall in the ambient light of 0.2, and the background past its end
- Shade 32 pixels for the mirrors and 28 for the wall in them, no others
   - Expected: scene.engine.reference.pixels_shaded equals `60`


<details>
<summary>Executable SSpec</summary>

Runnable source: 18 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Put a second mirror beside the first, and look at a wall that ends halfway")
var scene = Scene.corner(chrome())
val second = scene.add(plate(1.0, 4.0, 3.0, 2.0), chrome())
scene.engine.reference.mirrors.push(second)
scene.engine.reference.background = LinearRgb(r: 0.0, g: 0.0, b: 0.3)
scene.engine.reference.ambient = LinearRgb.gray(0.2)
scene.engine.reference.textures = [CpuTexture(id: 7, width: 1, height: 1, data: [255, 0, 0, 255])]
var paint = pbr_material(EngineColor.white(), 0.0, 1.0)
paint.albedo_texture = TextureId(raw: 7)
scene.add(plate(-3.5, 2.0, -3.5, 5.5), paint)
scene.draw()
step("Both show the red wall in the ambient light of 0.2, and the background past its end")
expect_light(scene.light(3), 0.2, 0.0, 0.0)
expect_light(scene.light(7), 0.2, 0.0, 0.0)
expect_light(scene.light(9), 0.0, 0.0, 0.3)
step("Shade 32 pixels for the mirrors and 28 for the wall in them, no others")
expect(scene.engine.reference.pixels_shaded).to_equal(60)
scene.engine.destroy()
```

</details>

#### reflects a little in glass and tints in gold

- Look at 45 degrees into black glass: 4% straight on, 4.207% at this slant
- A metal mirror multiplies by its colour, apart from the same slant term


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Look at 45 degrees into black glass: 4% straight on, 4.207% at this slant")
var glass = Scene.corner(pbr_material(EngineColor.black(), 0.0, 0.0))
glass.add(plate(-3.0, 3.0, -3.0, 7.0), unlit_material(EngineColor.white()))
glass.draw()
# oracle: 0.04 + 0.96 * (1 - cos 45)^5
expect_light(glass.light(7), 0.0420693, 0.0420693, 0.0420693)
glass.engine.destroy()
step("A metal mirror multiplies by its colour, apart from the same slant term")
var gold = Scene.corner(pbr_material(ORANGE, 1.0, 0.0))
gold.add(plate(-3.0, 3.0, -3.0, 7.0), unlit_material(EngineColor.white()))
gold.draw()
expect_light(gold.light(7), 0.5010777, 0.2516166, 0.0021555)
gold.engine.destroy()
```

</details>

#### works from both sides and for a moved mirror

- Turn the corners of the mirror mesh around: the picture stays
- Move the mirror one unit to the left: its picture moves along
   - Expected: scene.owner(9) equals `-1`


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Turn the corners of the mirror mesh around: the picture stays")
var scene = Scene.corner(chrome())
scene.add(plate(-3.0, 3.0, -3.0, 7.0), unlit_material(ORANGE))
val back = scene.add(plate(1.0, 4.0, -1.0, 6.0), chrome())
scene.engine.components.detach_all(scene.engine.reference.mirrors[0])
scene.engine.reference.mirrors = [back]
scene.draw()
expect_light(scene.light(7), 0.5, 0.25, 0.0)
step("Move the mirror one unit to the left: its picture moves along")
scene.engine.nodes.set_position(back, Vec3(x: 1.0, y: 0.0, z: 0.0))
scene.draw()
expect_light(scene.light(5), 0.5, 0.25, 0.0)
expect(scene.owner(9)).to_equal(-1)
scene.engine.destroy()
```

</details>

#### says which mirrors it cannot draw

- Name a mesh bent by 3 mm, a Phong plate and a good mirror
   - Expected: scene.engine.reference.refused_mirrors.map(\n: n.raw) equals `[folded.raw, dull.raw]`
- Name only the good one: the list is empty again
   - Expected: scene.engine.reference.refused_mirrors.len() equals `0`
- Take away every PBR mesh: nothing is left that can be a mirror
   - Expected: scene.engine.reference.refused_mirrors.map(\n: n.raw) equals `[dull.raw]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 20 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Name a mesh bent by 3 mm, a Phong plate and a good mirror")
var scene = Scene.corner(chrome())
var bent = plate(2.0, 5.0, 3.0, 5.0)
bent.vertices[2] = Vertex3D.create(Vec3(x: 3.0, y: 1.0, z: 5.003), Vec3(x: 0.0, y: 0.0, z: -1.0), 1.0, 0.0)
val folded = scene.add(bent, chrome())
val dull = scene.add(plate(-3.0, 5.0, -2.0, 5.0), phong_material(ORANGE, 16.0))
scene.engine.reference.mirrors = [folded, dull, scene.engine.reference.mirrors[0]]
scene.draw()
expect(scene.engine.reference.refused_mirrors.map(\n: n.raw)).to_equal([folded.raw, dull.raw])
step("Name only the good one: the list is empty again")
scene.engine.reference.mirrors = [scene.engine.reference.mirrors[2]]
scene.draw()
expect(scene.engine.reference.refused_mirrors.len()).to_equal(0)
step("Take away every PBR mesh: nothing is left that can be a mirror")
for node in [folded, scene.engine.reference.mirrors[0]]:
    scene.engine.components.detach_all(node)
scene.engine.reference.mirrors = [dull]
scene.draw()
expect(scene.engine.reference.refused_mirrors.map(\n: n.raw)).to_equal([dull.raw])
scene.engine.destroy()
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


</details>
