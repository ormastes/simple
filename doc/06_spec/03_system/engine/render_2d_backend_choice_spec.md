# Choosing a 2D backend and trusting its figures

> Ask for a 2D backend by name, draw with it, and prove whether the GPU did the work.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 4 | 4 | 0 | 0 |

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
   you drew. The name of the backend alone does not prove it.
4. Time a native build with test/05_perf/graphics_2d/bench_2d_1080p_ops.spl.

## Compatibility and limitations
Names are cpu, cpu_simd, vulkan and others that depend on the machine. The
Vulkan scenario accepts a machine without Vulkan only when Engine2D says why.

## Verification guidance and troubleshooting
| You see | Reason | What to do |
|---|---|---|
| `backend unavailable: vulkan` | No driver, or no permission for the device | Read the reason in the message; draw with `cpu_simd` meanwhile |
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

#### proves GPU work with a growing submit count or says why there is none

- Ask for the vulkan backend
- Draw the card and read it back
- Check the pixels and that the GPU accepted work for them
   - Exec capture: after_step
   - Evidence: execution result verified by 2 expected checks
   - Expected: engine.backend_name() equals `vulkan`
   - Expected: count_wrong_pixels(shot.pixels) equals `NO_PIXELS`
- Read the reason: there is no silent fallback to the CPU


<details>
<summary>Executable SSpec</summary>

Runnable source: 19 lines folded for reproduction.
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
        step("Check the pixels and that the GPU accepted work for them")
        print "asked=vulkan ran={engine.backend_name()} source={shot.source} submits={submits} wrong={count_wrong_pixels(shot.pixels)}"
        expect(engine.backend_name()).to_equal("vulkan")
        expect(submits).to_be_greater_than(0)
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
| Total scenarios | 4 |
| Active scenarios | 4 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


## Related Documentation

- **Requirements:** `doc/02_requirements/nfr/engine2d_vulkan_2d_perf.md`
- **Plan:** `doc/03_plan/ui/graphics/engine/game_engine_2d3d_unification_plan_2026-06-12.md`
- **Design:** `doc/05_design/simple_3d_graph_ir.md`
- **Research:** `doc/01_research/ui/graphics/3d/game_engine_3d_integration.md`


</details>
