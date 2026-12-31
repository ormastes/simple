# Choosing a 2D backend and trusting its figures

> Ask for a 2D backend by name, draw with it, and prove whether the GPU did the work.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 5 | 5 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Choosing a 2D backend and trusting its figures

Ask for a 2D backend by name, draw with it, and prove whether the GPU did the work.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Other |
| Status | Active |
| Requirements | doc/02_requirements/nfr/engine2d_vulkan_2d_perf.md |
| Plan | doc/03_plan/ui/graphics/engine/game_engine_2d3d_unification_plan_2026-06-12.md |
| Design | doc/05_design/simple_3d_graph_ir.md |
| Research | doc/01_research/ui/graphics/3d/game_engine_3d_integration.md |
| Source | `test/03_system/engine/render_2d_backend_choice_spec.spl` |
| Updated | 2026-12-31 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Ask for a 2D backend by name, draw with it, and prove whether the GPU did the work.
This manual is for people who draw with Engine2D and report how fast it is.

**Requirements:** doc/02_requirements/nfr/engine2d_vulkan_2d_perf.md
**Plan:** doc/03_plan/ui/graphics/engine/game_engine_2d3d_unification_plan_2026-06-12.md
**Design:** doc/05_design/simple_3d_graph_ir.md
**Research:** doc/01_research/ui/graphics/3d/game_engine_3d_integration.md

## Operator workflow
1. Ask for one backend with Engine2D.create_requested_backend. It never falls
   back: you get that backend or an error with the reason.
2. Draw, call present, and read with read_pixels_with_source.
3. For a GPU claim, check that vulkan_accepted_compute_submit_count grew while
   you drew, and read vulkan_device_name: llvmpipe is a driver that runs on the
   CPU. The name of the backend alone proves nothing.
4. Time a native build with test/05_perf/graphics_2d/bench_2d_1080p_ops.spl.

## Compatibility and limitations
Names are cpu, cpu_simd, vulkan and others that depend on the machine. The
Vulkan scenario accepts a machine without Vulkan only when Engine2D says why.

## Verification guidance and troubleshooting
| You see | Reason | What to do |
|---|---|---|
| `backend unavailable: vulkan` | No driver, or no permission for the device | Read the reason in the message; draw with `cpu_simd` meanwhile |
| `compiled without the vulkan cargo feature` | `simple run` of the bootstrap seed has no Vulkan, its test runner has | Use `simple test`, or a native build |
| The submit count does not grow | The operation ran on the CPU | Do not report its time as a GPU time |
| Timings far from the benchmark | The program was interpreted | Compile natively first |

## Scenarios

### 2D backend choice

#### draws on the CPU backend that was asked for

- Ask for the cpu backend
- Fill the background, draw one 10 by 6 rectangle at (4, 5) and present
- Read the pixels together with their source
   - Exec capture: after_step
   - Evidence: execution result verified by 3 expected checks
   - Expected: engine.backend_name() equals `cpu`
   - Expected: shot.pixels.len() equals `ALL_PIXELS`
   - Expected: count_wrong_pixels(shot.pixels) equals `NO_PIXELS`


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-RENDER2D-BACKEND-001
step("Ask for the cpu backend")
val engine = open_backend("cpu")
step("Fill the background, draw one 10 by 6 rectangle at (4, 5) and present")
engine.clear(BACKGROUND)
engine.draw_rect_filled(4, 5, 10, 6, ORANGE)
engine.present()
step("Read the pixels together with their source")
val shot = engine.read_pixels_with_source()
print "asked=cpu ran={engine.backend_name()} source={shot.source} wrong={count_wrong_pixels(shot.pixels)}"
expect(engine.backend_name()).to_equal("cpu")
expect(shot.pixels.len()).to_equal(ALL_PIXELS)
expect(count_wrong_pixels(shot.pixels)).to_equal(NO_PIXELS)
engine.shutdown()
```

</details>

#### gives the same pixels on the CPU and CPU-SIMD backends

- Draw the same card on cpu_simd
- Compare every pixel with what the drawing calls asked for
   - Exec capture: after_step
   - Evidence: execution result verified by 2 expected checks
   - Expected: shot.pixels.len() equals `ALL_PIXELS`
   - Expected: count_wrong_pixels(shot.pixels) equals `NO_PIXELS`


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-RENDER2D-BACKEND-002
step("Draw the same card on cpu_simd")
val engine = open_backend("cpu_simd")
draw_card(engine)
val shot = engine.read_pixels_with_source()
step("Compare every pixel with what the drawing calls asked for")
print "asked=cpu_simd ran={engine.backend_name()} source={shot.source} wrong={count_wrong_pixels(shot.pixels)}"
expect(shot.pixels.len()).to_equal(ALL_PIXELS)
expect(count_wrong_pixels(shot.pixels)).to_equal(NO_PIXELS)
engine.shutdown()
```

</details>

#### blends a large translucent rectangle evenly on both CPU backends

- Cover most of a 160 by 120 surface with half transparent white, on each backend
- Check that every covered pixel has the one blended colour and the rest is background
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: uneven equals `NO_PIXELS`


<details>
<summary>Executable SSpec</summary>

Runnable source: 30 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-RENDER2D-BACKEND-005
step("Cover most of a 160 by 120 surface with half transparent white, on each backend")
var images: [[u32]] = []
for name in ["cpu", "cpu_simd"]:
    match Engine2D.create_requested_backend(160, 120, name):
        Ok(engine):
            engine.clear(BACKGROUND)
            engine.draw_rect_filled(5, 4, 150, 110, 0x80FFFFFFu32)
            engine.present()
            images.push(engine.read_pixels_with_source().pixels)
            engine.shutdown()
        Err(reason): fail("no {name} backend: {reason}")
step("Check that every covered pixel has the one blended colour and the rest is background")
val blended = images[0][60 * 160 + 80]
var uneven = 0
for image in images:
    var at = 0
    while at < image.len():
        val x = at % 160
        val y = at / 160
        val covered = x >= 5 and x < 155 and y >= 4 and y < 114
        val wanted = if covered: blended else: BACKGROUND
        if image[at] != wanted: uneven = uneven + 1
        at = at + 1
print "blended={blended} uneven={uneven}"
# Half of white over 0x20 is close to 0x90
val green = (blended >> 8) & 0xFFu32
expect(green.to_i64()).to_be_greater_than(0x8C)
expect(green.to_i64()).to_be_less_than(0x94)
expect(uneven).to_equal(NO_PIXELS)
```

</details>

#### proves GPU work with a growing submit count or says why there is none

- Ask for the vulkan backend
- Draw the card and read it back
- Check the pixels, the device, and that it accepted work for them
   - Exec capture: after_step
   - Evidence: execution result verified by 2 expected checks
   - Expected: engine.backend_name() equals `vulkan`
   - Expected: count_wrong_pixels(shot.pixels) equals `NO_PIXELS`
- Read the reason: there is no silent fallback to the CPU


<details>
<summary>Executable SSpec</summary>

Runnable source: 20 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-RENDER2D-BACKEND-003
step("Ask for the vulkan backend")
match Engine2D.create_requested_backend(SIZE, SIZE, "vulkan"):
    Ok(engine):
        val before = engine.vulkan_accepted_compute_submit_count()
        step("Draw the card and read it back")
        draw_card(engine)
        val shot = engine.read_pixels_with_source()
        val submits = engine.vulkan_accepted_compute_submit_count() - before
        step("Check the pixels, the device, and that it accepted work for them")
        print "asked=vulkan ran={engine.backend_name()} device={engine.vulkan_device_name()} source={shot.source} submits={submits} wrong={count_wrong_pixels(shot.pixels)}"
        expect(engine.backend_name()).to_equal("vulkan")
        expect(submits).to_be_greater_than(0)
        expect(engine.vulkan_device_name().len()).to_be_greater_than(0)
        expect(count_wrong_pixels(shot.pixels)).to_equal(NO_PIXELS)
        engine.shutdown()
    Err(reason):
        step("Read the reason: there is no silent fallback to the CPU")
        print "asked=vulkan ran=none reason={reason}"
        expect(reason).to_contain("vulkan")
```

</details>

#### rejects an unknown backend instead of drawing with another one

- Ask for a backend that does not exist
- Read the error message
   - Exec capture: after_step


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-RENDER2D-BACKEND-004
step("Ask for a backend that does not exist")
var answer = ""
match Engine2D.create_requested_backend(SIZE, SIZE, "etch_a_sketch"):
    Ok(engine): answer = "drew with " + engine.backend_name()
    Err(reason): answer = reason
step("Read the error message")
print "asked=etch_a_sketch answer={answer}"
expect(answer).to_contain("etch_a_sketch")
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 5 |
| Active scenarios | 5 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


## Related Documentation

- **Requirements:** `doc/02_requirements/nfr/engine2d_vulkan_2d_perf.md`
- **Plan:** `doc/03_plan/ui/graphics/engine/game_engine_2d3d_unification_plan_2026-06-12.md`
- **Design:** `doc/05_design/simple_3d_graph_ir.md`
- **Research:** `doc/01_research/ui/graphics/3d/game_engine_3d_integration.md`


</details>
