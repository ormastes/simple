# Drawing a game's frames on the graphics card

> Let an Engine3D program draw its frames with the GPU instead of the CPU.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 4 | 4 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Drawing a game's frames on the graphics card

Let an Engine3D program draw its frames with the GPU instead of the CPU.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Other |
| Status | Active |
| Requirements | N/A |
| Plan | doc/03_plan/ui/graphics/engine/game_engine_2d3d_unification_plan_2026-06-12.md |
| Design | doc/05_design/simple_3d_graph_ir.md |
| Research | doc/01_research/ui/graphics/3d/game_engine_3d_integration.md |
| Source | `test/03_system/engine/engine3d_gpu_painter_spec.spl` |
| Updated | 2026-12-31 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Let an Engine3D program draw its frames with the GPU instead of the CPU.
This manual is for people who write 3D programs with Engine3D and GameLoop3D.

**Requirements:** N/A
**Plan:** doc/03_plan/ui/graphics/engine/game_engine_2d3d_unification_plan_2026-06-12.md
**Design:** doc/05_design/simple_3d_graph_ir.md
**Research:** doc/01_research/ui/graphics/3d/game_engine_3d_integration.md

## Operator workflow
1. Create the engine, then `GpuPainter3D.create(engine)`.
2. Where the program calls `engine.render_scene(camera)`, call
   `painter.render_scene(engine, camera)`. The rest of the program stays as it is.
3. Read `painter.problem`. It is empty if the last frame came from the GPU.
4. Call `painter.destroy()` before `engine.destroy()`.

The example examples/11_advanced/game3d/slider_arm/main.spl does this.

## Compatibility and limitations
Without a usable GPU, or when it cannot draw a frame, the painter draws on the CPU.
Unlit and Phong meshes come from the GPU and may differ slightly from the CPU's
picture, see render_3d_gpu_spec. PBR meshes are still drawn on the CPU.
Where a Phong or Unlit mesh covers a PBR mesh, single pixels on its edge can show
the background. A GPU frame updates `engine.renderer.depth` only where a PBR mesh
shows.

Use the painter for scenes with many triangles. Every GPU frame is copied back,
which costs about 4 ms at 640 x 480 and 25 ms at 1920 x 1080. A few boxes are drawn
faster by the CPU. Time your size with
test/05_perf/graphics_3d/bench_engine3d_gpu_painter.spl. Native, NVIDIA Thor,
1920 x 1080, per frame:

| Triangles | CPU | GPU | GPU with `fixed_meshes` |
|---|---|---|---|
| 48 | 5 ms | 25 ms | 25 ms |
| 30,720 | 64 ms | 31 ms | 26 ms |
| 327,680 | 354 ms | 78 ms | 26 ms |

These scenarios use an engine without a window. They do not show that a window
displays the picture: run the example as a native program for that. Scenarios that need a GPU print `not run:` and the reason
where there is none, and prove nothing there.

## Verification guidance and troubleshooting
| You see | Reason | What to do |
|---|---|---|
| `problem` is not empty | The frame was drawn on the CPU for this reason | Install a Vulkan driver, or choose a size from 1 to 8192 |
| Frames with many triangles are slow | Every frame checks all vertices for changes | Set `fixed_meshes` of the painter's `gpu` if no mesh changes in place |

## Scenarios

### Drawing a game's frames on the graphics card

#### puts the engine's picture into the engine's renderer

- Create a game with a lit ball in front of a blue background
- Draw a frame with the painter and compare it with the engine's own
- Change the picture's shape and compare again


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Create a game with a lit ball in front of a blue background")
val game = game_with_ball()
val painter = GpuPainter3D.create(game.engine)
if painter.problem != "":
    print "not run: {painter.problem}"
else:
    step("Draw a frame with the painter and compare it with the engine's own")
    expect_cpu_picture("ball", game, painter)
    step("Change the picture's shape and compare again")
    game.engine.renderer.resize(72, 80)
    expect_cpu_picture("other shape", game, painter)
painter.destroy()
game.engine.destroy()
```

</details>

#### draws PBR meshes together with the others

- Put a PBR ball behind an unlit ball, and another PBR ball in front of a Phong ball
- The picture and the counts are the engine's own


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Put a PBR ball behind an unlit ball, and another PBR ball in front of a Phong ball")
val game = new_game()
add_ball(game, pbr_material(orange(), 0.0, 0.6), -1.0, 6.0)
add_ball(game, unlit_material(EngineColor.green()), -1.6, 4.5)
add_ball(game, phong_material(orange(), 32.0), 1.6, 6.0)
add_ball(game, pbr_material(EngineColor.white(), 0.0, 0.9), 1.0, 4.5)
val painter = GpuPainter3D.create(game.engine)
if painter.problem != "":
    print "not run: {painter.problem}"
else:
    step("The picture and the counts are the engine's own")
    expect_cpu_picture("mixed", game, painter)
painter.destroy()
game.engine.destroy()
```

</details>

#### draws on the CPU and gives the reason when the GPU cannot

- Close the GPU behind the painter's back and move the ball
- The new frame is exactly the CPU's, and the reason is kept
- After destroy, frames still appear


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Close the GPU behind the painter's back and move the ball")
val game = game_with_ball()
val painter = GpuPainter3D.create(game.engine)
painter.render_scene(game.engine, game.camera)
if val Some(gpu) = painter.gpu:
    gpu.destroy()
game.engine.nodes.set_position(game.camera, Vec3(x: 0.5, y: 0.0, z: 0.0))
step("The new frame is exactly the CPU's, and the reason is kept")
expect_exact_cpu_picture(game, painter)
step("After destroy, frames still appear")
painter.destroy()
painter.destroy()
expect_exact_cpu_picture(game, painter)
expect(painter.problem).to_contain("destroyed")
game.engine.destroy()
```

</details>

#### starts to use the GPU when an empty picture gets a size

- Create the painter while the engine has no picture
- Give the engine a size and draw
   - Expected: painter.problem equals `works.problem`
   - Expected: is_mostly_drawn(copy_of(game.engine.renderer.get_pixels())) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Create the painter while the engine has no picture")
val game = game_with_ball()
game.engine.renderer.resize(0, 0)
val painter = GpuPainter3D.create(game.engine)
expect(painter.problem.len()).to_be_greater_than(0)
step("Give the engine a size and draw")
game.engine.renderer.resize(WIDTH, HEIGHT)
val works = GpuPainter3D.create(game.engine)
painter.render_scene(game.engine, game.camera)
expect(painter.problem).to_equal(works.problem)
expect(is_mostly_drawn(copy_of(game.engine.renderer.get_pixels()))).to_equal(true)
works.destroy()
painter.destroy()
game.engine.destroy()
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


## Related Documentation

- **Plan:** `doc/03_plan/ui/graphics/engine/game_engine_2d3d_unification_plan_2026-06-12.md`
- **Design:** `doc/05_design/simple_3d_graph_ir.md`
- **Research:** `doc/01_research/ui/graphics/3d/game_engine_3d_integration.md`


</details>
