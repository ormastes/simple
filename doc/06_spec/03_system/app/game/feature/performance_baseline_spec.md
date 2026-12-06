# 2D & 3D Performance Baseline Benchmarks (Warmup + Percentiles)

> This specification measures warmup-adjusted scene load latency, fixed-step

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 1 | 1 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# 2D & 3D Performance Baseline Benchmarks (Warmup + Percentiles)

This specification measures warmup-adjusted scene load latency, fixed-step

## At a Glance

| Field | Value |
|-------|-------|
| Feature IDs | #GAME-PERF-006 |
| Category | Game Framework |
| Status | Active |
| Requirements | doc/02_requirements/nfr/simple_game_framework.md |
| Plan | doc/03_plan/app/game_platform/simple_game_framework_carbon_review_replan_2026-12-06.md |
| Design | doc/05_design/app/game_platform/simple_game_framework_carbon_architecture_v1.md |
| Research | doc/01_research/local/simple_game_framework.md |
| Source | `test/03_system/app/game/feature/performance_baseline_spec.spl` |
| Updated | 2026-12-06 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and Audience
This specification measures warmup-adjusted scene load latency, fixed-step
simulation percentiles (`p50`, `p95`, `p99`), and software frame rasterization
times for Coin Garden (2D) and Sky Steps (3D), backing NFR-GAME-006.

## Scope, Assumptions and Preconditions
- **Scope:** `GameTest` (Coin Garden) and `GameTest3D` (Sky Steps) under monotonic nanosecond timing (`std.nogc_sync_mut.io.time_ops.time_now_nanos`).
- **Preconditions:** Canonical Coin Garden & Sky Steps projects present; diagnostic Rust-seed interpreter (`bin/local/simple --mode=interpreter`) or compiled binary.

## Overview
1. Measure cold+warm load time for Coin Garden and Sky Steps manifests.
2. Run 20 warmup ticks, then time 80 fixed ticks each for 2D and 3D and compute sorted `p50`, `p95`, `p99` microseconds per tick.
3. Measure headless 2D framebuffer rasterization and 3D top-down silhouette projection latencies.
4. Emit structured `PERF_SUMMARY` telemetry for the performance baseline report.

## Syntax
```simple
use std.nogc_sync_mut.io.time_ops.{time_now_nanos}
use std.game2d.{GameTest}
use std.game3d.{GameTest3D}
```

## Operator workflow and Verification
```bash
SIMPLE_LIB=src/lib bin/simple test test/03_system/app/game/feature/performance_baseline_spec.spl --mode=interpreter
```

## Troubleshooting and Evidence
- Warmup ticks run prior to sampling to stabilize interpreter caches before recording percentile latencies.
- Results are explicitly tagged by execution tier (`bin/local/simple --mode=interpreter`).
- Retained evidence: printed `PERF_SUMMARY` with scene load ms, step p50/p95/p99 us, and render us.

## Compatibility and limitations
Interpreter mode carries bytecode/tree-walk dispatch overhead relative to AOT compiled binaries; percentile ordering `p50 <= p95 <= p99` and non-zero timing sanity are asserted directly.

## Scenarios

### Game Framework Performance Baseline

#### captures warmup-adjusted load, p50/p95/p99 step, and raster timings for Coin Garden and Sky Steps

- Measure Coin Garden 2D load, 80-tick p50/p95/p99 step latency, and headless raster latency
- Measure Sky Steps 3D load, 80-tick p50/p95/p99 step latency, and silhouette raster latency
   - Expected: p50_2 <= p95_2 is true
   - Expected: p95_2 <= p99_2 is true
   - Expected: p50_3 <= p95_3 is true
   - Expected: p95_3 <= p99_3 is true
   - Expected: load2_us > 0 is true
   - Expected: load3_us > 0 is true
   - Expected: p99_2 < 100_000 is true
   - Expected: p99_3 < 100_000 is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 67 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GAME-012
# @req NFR-GAME-006
step("Measure Coin Garden 2D load, 80-tick p50/p95/p99 step latency, and headless raster latency")
val t_load2_0 = time_now_nanos()
var g2 = GameTest.open(COIN_GARDEN_MANIFEST).unwrap().with_coin_garden_rules()
val load2_us = (time_now_nanos() - t_load2_0) / 1000

val frame2 = action_frame_from_controller(1.0, 0.0, false, false, false, false, InputContext.Gameplay)
var w2: i64 = 0
while w2 < 20:
    g2.step(frame2)
    w2 = w2 + 1
var times2_us: [i64] = []
var s2: i64 = 0
while s2 < 80:
    val a = time_now_nanos()
    g2.step(frame2)
    val dt_us = (time_now_nanos() - a) / 1000
    times2_us.push(if dt_us > 0: dt_us else: 1)
    s2 = s2 + 1
val sorted2 = _sort_i64(times2_us)
val p50_2 = sorted2[40]
val p95_2 = sorted2[76]
val p99_2 = sorted2[79]

val t_ren2_0 = time_now_nanos()
val _ = g2.capture_frame()
val ren2_us = (time_now_nanos() - t_ren2_0) / 1000

step("Measure Sky Steps 3D load, 80-tick p50/p95/p99 step latency, and silhouette raster latency")
val t_load3_0 = time_now_nanos()
var g3 = GameTest3D.open(SKY_STEPS_MANIFEST).unwrap().with_sky_steps_rules()
val load3_us = (time_now_nanos() - t_load3_0) / 1000

val frame3 = action_frame_from_controller(0.0, 1.0, false, false, false, false, InputContext.Gameplay)
var w3: i64 = 0
while w3 < 20:
    g3.step(frame3)
    w3 = w3 + 1
var times3_us: [i64] = []
var s3: i64 = 0
while s3 < 80:
    val a3 = time_now_nanos()
    g3.step(frame3)
    val dt3_us = (time_now_nanos() - a3) / 1000
    times3_us.push(if dt3_us > 0: dt3_us else: 1)
    s3 = s3 + 1
val sorted3 = _sort_i64(times3_us)
val p50_3 = sorted3[40]
val p95_3 = sorted3[76]
val p99_3 = sorted3[79]

val t_ren3_0 = time_now_nanos()
val _ = g3.host.render_top_down_silhouette(160, 240)
val ren3_us = (time_now_nanos() - t_ren3_0) / 1000

print "PERF_SUMMARY: 2d_load_us={load2_us} 2d_step_p50_us={p50_2} 2d_step_p95_us={p95_2} 2d_step_p99_us={p99_2} 2d_ren_us={ren2_us} 3d_load_us={load3_us} 3d_step_p50_us={p50_3} 3d_step_p95_us={p95_3} 3d_step_p99_us={p99_3} 3d_ren_us={ren3_us}"

# oracle: percentile ordering p50 <= p95 <= p99 holds and steps stay bounded
expect(p50_2 <= p95_2).to_equal(true)
expect(p95_2 <= p99_2).to_equal(true)
expect(p50_3 <= p95_3).to_equal(true)
expect(p95_3 <= p99_3).to_equal(true)
expect(load2_us > 0).to_equal(true)
expect(load3_us > 0).to_equal(true)
expect(p99_2 < 100_000).to_equal(true)
expect(p99_3 < 100_000).to_equal(true)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 1 |
| Active scenarios | 1 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


## Related Documentation

- **Requirements:** `doc/02_requirements/nfr/simple_game_framework.md`
- **Plan:** `doc/03_plan/app/game_platform/simple_game_framework_carbon_review_replan_2026-12-06.md`
- **Design:** `doc/05_design/app/game_platform/simple_game_framework_carbon_architecture_v1.md`
- **Research:** `doc/01_research/local/simple_game_framework.md`


</details>
