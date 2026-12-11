# asan_reuse_and_bounds_spec

> Regression oracles for two address-sanitizer defects listed as SPY-C3 in

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 2 | 2 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# asan_reuse_and_bounds_spec

Regression oracles for two address-sanitizer defects listed as SPY-C3 in

## At a Glance

| Field | Value |
|-------|-------|
| Category | Standard Library |
| Status | Active |
| Source | `test/01_unit/lib/sanitizer/asan_reuse_and_bounds_spec.spl` |
| Updated | 2026-12-11 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Regression oracles for two address-sanitizer defects listed as SPY-C3 in
doc/03_plan/release/1.0.0/spy_sessions_and_sanitizers_carbon_review_replan_2026-12-11.md.
Audience: anyone changing the cooperative ASan helpers who needs to know that an
allocation id can be reused after a free and that a bounds check cannot be
defeated by arithmetic wrap-around.
## Operator workflow
bin/simple test test/01_unit/lib/sanitizer/asan_reuse_and_bounds_spec.spl
## Compatibility and limitations
Drives the cooperative API only; the generational object directory has its own
spec. Unsupported: instrumented (automatic) ASan.
## Verification guidance and troubleshooting
Both scenarios failed before the fix: the reused id reported a use-after-free,
and the wrapped offset was accepted as in bounds.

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

### ASan allocation id reuse and overflow-safe bounds

#### accepts access to an allocation whose id was freed and then allocated again

**Manual warnings:**
- invalid capture metadata value: "asan_id_reuse" (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Allocate id 7, free it, then allocate id 7 again
- Check access and a bound that only the second, larger allocation satisfies
   - Expected: live is true
   - Expected: in_second is true
   - Expected: asan_error_count() equals `0)  # oracle: no use-after-free is reported for the live allocation`


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SAN-002
asan_reset()
asan_enable()
step("Allocate id 7, free it, then allocate id 7 again")
asan_on_alloc(7, 16, "first")
asan_on_free(7)
asan_on_alloc(7, 32, "second")
step("Check access and a bound that only the second, larger allocation satisfies")
val live = asan_check_access(7)
val in_second = asan_check_bounds(7, 24, 8)
expect(live).to_equal(true)
expect(in_second).to_equal(true)
expect(asan_error_count()).to_equal(0)  # oracle: no use-after-free is reported for the live allocation
```

</details>

#### rejects an out-of-range access whose offset plus size would wrap (boundary negative case)

**Manual warnings:**
- invalid capture metadata value: "asan_bounds_wrap" (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Allocate 16 bytes and probe with an offset near the i64 maximum
- Check the wrapped access, a negative size, and the last valid byte
   - Expected: wrapped is false
   - Expected: negative is false
   - Expected: last_byte is true
   - Expected: asan_error_count() equals `2)  # oracle: exactly the two rejected probes are recorded`


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SAN-003
asan_reset()
asan_enable()
step("Allocate 16 bytes and probe with an offset near the i64 maximum")
asan_on_alloc(9, 16, "buffer")
step("Check the wrapped access, a negative size, and the last valid byte")
val wrapped = asan_check_bounds(9, I64_MAX, 8)
val negative = asan_check_bounds(9, 4, -1)
val last_byte = asan_check_bounds(9, 15, 1)
expect(wrapped).to_equal(false)
expect(negative).to_equal(false)
expect(last_byte).to_equal(true)
expect(asan_error_count()).to_equal(2)  # oracle: exactly the two rejected probes are recorded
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

Source: `test/01_unit/lib/sanitizer/asan_reuse_and_bounds_spec.spl`; SHA-256: `d29ce1c8503ef89a0ae8f3adb75f45c608129ebc801c3c32f629c05284ff8365`.
