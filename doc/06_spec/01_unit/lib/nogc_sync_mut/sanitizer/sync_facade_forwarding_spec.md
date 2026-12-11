# sync_facade_forwarding_spec

> Shows that the `std.nogc_sync_mut.sanitizer.*` and `std.nogc_sync_mut.mem_tracker.*`

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 2 | 2 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# sync_facade_forwarding_spec

Shows that the `std.nogc_sync_mut.sanitizer.*` and `std.nogc_sync_mut.mem_tracker.*`

## At a Glance

| Field | Value |
|-------|-------|
| Category | Standard Library |
| Status | Active |
| Source | `test/01_unit/lib/nogc_sync_mut/sanitizer/sync_facade_forwarding_spec.spl` |
| Updated | 2026-12-11 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Shows that the `std.nogc_sync_mut.sanitizer.*` and `std.nogc_sync_mut.mem_tracker.*`
paths still work after the implementations moved to `nogc_async_mut` (WP-1A),
and that they reach the same implementation rather than a second copy.
Audience: owners of code that imports the sync-tier paths, such as
`src/compiler/90.tools/leak_check`.
## Operator workflow
bin/simple test test/01_unit/lib/nogc_sync_mut/sanitizer/sync_facade_forwarding_spec.spl
## Compatibility and limitations
Covers the cooperative API only. Unsupported: anything that enables the memory
tracker, which needs runtime externs the interpreter does not register.
## Verification guidance and troubleshooting
If a scenario cannot resolve a name, a facade's re-export list has drifted from
the implementation in `src/lib/nogc_async_mut/sanitizer/`.

## Scope
The modules imported by this spec, driven through their public functions only.
## Assumptions and preconditions
Run from the repository root. No hardware, network or deployed service is needed.
## Traceability
Each scenario names the requirement ids it covers.
## Evidence
Each scenario builds a capture string from the values it observed and asserts on that string, so a failure shows the observed values.
## Generation history
The manual under doc/06_spec is generated from this file by spipe-docgen; change the spec, not the manual.

## Scenarios

### nogc_sync_mut sanitizer and mem_tracker facades after the pack inversion

#### runs the cooperative checks through the sync-tier import paths

**Manual warnings:**
- invalid capture metadata value: "sync_facade_checks" (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Drive ASan, TSan lock order, UBSan arithmetic and MSan through std.nogc_sync_mut
- Read back each sanitizer's verdicts
   - Expected: in_bounds is true
   - Expected: out_of_bounds is false
   - Expected: first.kind equals `asan`
   - Expected: tsan_error_count() equals `1)  # oracle: one reverse lock-order acquisition`
   - Expected: shifted equals `40)  # oracle: 5 << 3`
   - Expected: div_zero equals `0)  # oracle: division by zero is reported and yields 0`
   - Expected: ubsan_error_count() equals `1)  # oracle: only the division is an error`
   - Expected: before_init is false
   - Expected: after_init is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 36 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SAN-001
asan_reset()
tsan_reset()
ubsan_reset()
msan_reset()
step("Drive ASan, TSan lock order, UBSan arithmetic and MSan through std.nogc_sync_mut")
asan_enable()
asan_on_alloc(3, 16, "buffer")
val in_bounds = asan_check_bounds(3, 8, 8)
val out_of_bounds = asan_check_bounds(3, 12, 8)
tsan_enable()
tsan_set_thread(1)
tsan_lock_acquire("a")
tsan_lock_acquire("b")
tsan_set_thread(2)
tsan_lock_acquire("b")
tsan_lock_acquire("a")
ubsan_enable()
val shifted = ubsan_shl_i64(5, 3)
val div_zero = ubsan_div_i64(10, 0)
msan_enable()
msan_alloc_uninit("region", 8)
val before_init = msan_check_init("region")
msan_init("region")
val after_init = msan_check_init("region")
step("Read back each sanitizer's verdicts")
val first: SanEvent = asan_get_events()[0]
expect(in_bounds).to_equal(true)
expect(out_of_bounds).to_equal(false)
expect(first.kind).to_equal("asan")
expect(tsan_error_count()).to_equal(1)  # oracle: one reverse lock-order acquisition
expect(shifted).to_equal(40)  # oracle: 5 << 3
expect(div_zero).to_equal(0)  # oracle: division by zero is reported and yields 0
expect(ubsan_error_count()).to_equal(1)  # oracle: only the division is an error
expect(before_init).to_equal(false)
expect(after_init).to_equal(true)
```

</details>

#### rejects the idea of a second implementation: sync and async paths share one state (negative case)

**Manual warnings:**
- invalid capture metadata value: "sync_async_shared_state" (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Enable and record through the sync path only
- Observe the same state through the async path and build a tracker record via the sync type path
   - Expected: rejected is false
   - Expected: async_asan.asan_is_enabled() is true
   - Expected: async_asan.asan_error_count() equals `asan_error_count()`
   - Expected: async_asan.asan_error_count() equals `1)  # oracle: the one out-of-bounds probe above`
   - Expected: entry.tag equals `compiler`


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SAN-009
asan_reset()
step("Enable and record through the sync path only")
asan_enable()
asan_on_alloc(11, 4, "shared")
val rejected = asan_check_bounds(11, 4, 1)
step("Observe the same state through the async path and build a tracker record via the sync type path")
val entry = MemLeakEntry(alloc_id: 41, size: 64, tag: "compiler")
expect(rejected).to_equal(false)
expect(async_asan.asan_is_enabled()).to_equal(true)
expect(async_asan.asan_error_count()).to_equal(asan_error_count())
expect(async_asan.asan_error_count()).to_equal(1)  # oracle: the one out-of-bounds probe above
expect(entry.tag).to_equal("compiler")
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 2 |
| Active scenarios | 2 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

## Provenance

Source: `test/01_unit/lib/nogc_sync_mut/sanitizer/sync_facade_forwarding_spec.spl`; SHA-256: `eb5d8982c3a67eca098052104114e90f50704f21e22934f28581920a99d476b9`.
