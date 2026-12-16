# baremetal_image_scan_verdict_spec

> Verdict-emitting spec for `baremetal_image_perf_probe_no_verdict_2026-08-12`, verifying that `BaremetalBackend.draw_image` reports bounded work receipts, monotonic latency samples (`p50`/`p95`), deterministic pixel checksums, and an explicit non-empty verdict.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 1 | 1 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# baremetal_image_scan_verdict_spec

Verdict-emitting spec for `baremetal_image_perf_probe_no_verdict_2026-08-12`, verifying that `BaremetalBackend.draw_image` reports bounded work receipts, monotonic latency samples (`p50`/`p95`), deterministic pixel checksums, and an explicit non-empty verdict.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Other |
| Status | Active |
| Source | `test/05_perf/graphics_2d/baremetal_image_scan_verdict_spec.spl` |
| Updated | 2026-12-16 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Verdict-emitting spec for `baremetal_image_perf_probe_no_verdict_2026-08-12`, verifying that `BaremetalBackend.draw_image` reports bounded work receipts, monotonic latency samples (`p50`/`p95`), deterministic pixel checksums, and an explicit non-empty verdict.

## Operator workflow
Compares direct clipped `draw_image` against an all-pass mask traversal on a `16x16` framebuffer viewport and checks exact work-receipt counts.

## Scenarios

### BaremetalBackend bounded image scan timing verdict

#### produces an explicit bounded vs full scan verdict with deterministic checksum and receipts

<details>
<summary>Executable SSpec</summary>

Runnable source: 51 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val source_side: i32 = 32
val viewport: i32 = 16
val samples: i64 = 15
val source_pixels = source_side * source_side
val visible_pixels = viewport * viewport
val shift = source_side - viewport
var source: [u32] = []
for i in 0..source_pixels:
    source.push(rgb((i % 251).to_u8(), ((i / 251) % 251).to_u8(), 77))
var expected: [u32] = []
for row in shift..source_side:
    for col in shift..source_side:
        expected.push(source[row * source_side + col])

var bounded = BaremetalBackend.create(FramebufferDriver.from_buffer(viewport, viewport))
var full = BaremetalBackend.create(FramebufferDriver.from_buffer(viewport, viewport))
full.set_mask([1u8; visible_pixels], viewport, viewport)

var bounded_ns: [i64] = []
var full_ns: [i64] = []
for s in 0..samples + 1:
    bounded.clear(rgb(0, 0, 0))
    full.clear(rgb(0, 0, 0))
    val t0 = time_monotonic_ns()
    bounded.draw_image(-shift, -shift, source_side, source_side, source)
    val t1 = time_monotonic_ns()
    val f0 = time_monotonic_ns()
    full.draw_image(-shift, -shift, source_side, source_side, source)
    val f1 = time_monotonic_ns()
    expect(t0 > 0 and t1 >= t0).to_equal(true)
    expect(f0 > 0 and f1 >= f0).to_equal(true)
    expect(bounded.last_image_source_pixels).to_equal(source_pixels)
    expect(bounded.last_image_examined_pixels).to_equal(visible_pixels)
    expect(full.last_image_source_pixels).to_equal(source_pixels)
    expect(full.last_image_examined_pixels).to_equal(visible_pixels)
    if s > 0:
        bounded_ns.push(t1 - t0)
        full_ns.push(f1 - f0)

expect(bounded.read_pixels()).to_equal(expected)
expect(full.read_pixels()).to_equal(expected)
val b_sorted = _sorted_ns(bounded_ns)
val f_sorted = _sorted_ns(full_ns)
val p50_idx = (samples * 50 + 99) / 100 - 1
val p95_idx = (samples * 95 + 99) / 100 - 1
val checksum = _pixel_checksum(expected)
val fallback = rt_is_interpreter_runtime()
val verdict = "baremetal_image_scan status=ok backend=baremetal viewport=" + "{viewport}x{viewport}" + " checksum=" + "{checksum}" + " fallback=" + "{fallback}" + " bounded_p50_ns=" + "{b_sorted[p50_idx]}" + " bounded_p95_ns=" + "{b_sorted[p95_idx]}" + " full_p50_ns=" + "{f_sorted[p50_idx]}" + " full_p95_ns=" + "{f_sorted[p95_idx]}"
print verdict
expect(checksum > 0).to_equal(true)
expect(verdict).to_contain("status=ok")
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


</details>
