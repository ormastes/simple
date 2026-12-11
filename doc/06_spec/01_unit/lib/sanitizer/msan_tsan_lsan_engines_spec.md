# msan_tsan_lsan_engines_spec

> Verifies 2-plane 4 KiB MSan byte initialization and bidirectional overlapping memmove,

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 3 | 3 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# msan_tsan_lsan_engines_spec

Verifies 2-plane 4 KiB MSan byte initialization and bidirectional overlapping memmove,

## At a Glance

| Field | Value |
|-------|-------|
| Category | Standard Library |
| Status | Active |
| Source | `test/01_unit/lib/sanitizer/msan_tsan_lsan_engines_spec.spl` |
| Updated | 2026-12-11 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and Audience
Verifies 2-plane 4 KiB MSan byte initialization and bidirectional overlapping memmove,
FastTrack vector-clock synchronization and reader-set upgrade, and bounded LSan reachability.

Scope: std.nogc_async_mut.sanitizer.{msan_two_plane_v1, tsan_fasttrack_v1, lsan_reachability_v1}
Requirements: REQ-SAN-012, REQ-SAN-014, REQ-SAN-015, REQ-SAN-016, REQ-SAN-017, REQ-SAN-026, REQ-SAN-027, REQ-SAN-029, REQ-SPY-010
Research: doc/01_research/local/spy_sessions_and_sanitizers_carbon.md
Plan: doc/03_plan/release/1.0.0/spy_sessions_and_sanitizers_carbon_review_replan_2026-12-11.md
Architecture: doc/04_architecture/spy_sessions_and_sanitizers_carbon_v1.md
Design: doc/05_design/spy_sessions_and_sanitizers_carbon_design_2026-12-11.md

## Assumptions and preconditions
Run from the repository root. No hardware, network or deployed service is needed.
## Operator workflow
Run `bin/simple test test/01_unit/lib/sanitizer/msan_tsan_lsan_engines_spec.spl`; every scenario is expected to pass.
## Evidence
Each scenario builds a capture string from the values it observed and asserts on that string, so a failure shows the observed values.
## Limitations
Interpreter-mode evidence. Native behaviour is qualified separately by the probes under test/fixtures/spy.
## Verification guidance and troubleshooting
A failing scenario prints the expected and the observed value; fix the module named in the failing step and re-run this spec.
## Generation history
The manual under doc/06_spec is generated from this file by spipe-docgen; change the spec, not the manual.

## Scenarios

#### tracks 2-plane MSan bits across 4 KiB memmove boundaries and signed FFI short-reads (boundary case)

_Section: Primary workflow_

- Initialize partial bytes, execute overlapping forward/backward memmove across byte 4096, and test negative FFI status
   - Expected: inv_ok is true
   - Expected: neg_ffi equals `0) # explained: negative FFI error marks 0 initialized bytes`
   - Expected: short_ffi equals `4) # explained: short FFI read commits exact 4 bytes only`
   - Expected: byte_4094 == MsanBitStateV1.Defined is true
   - Expected: byte_4099 == MsanBitStateV1.KnownUninitialized is true
   - Expected: tail_ffi == MsanBitStateV1.UnknownHistory is true
   - Expected: masked_state == MsanBitStateV1.Defined is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 25 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SAN-012
# @req REQ-SAN-014
# @req REQ-SAN-026
step("Initialize partial bytes, execute overlapping forward/backward memmove across byte 4096, and test negative FFI status")
val eng = msan_engine_new_v1(1048576)
msan_mark_range_v1(eng, 1, 4092, 4, MsanBitStateV1.Defined)
msan_mark_range_v1(eng, 1, 4096, 4, MsanBitStateV1.KnownUninitialized)
msan_memmove_bytes_v1(eng, 1, 4092, 1, 4094, 6)
val neg_ffi = msan_apply_ffi_read_summary_v1(eng, 2, 0, 16, -5)
val short_ffi = msan_apply_ffi_read_summary_v1(eng, 2, 0, 16, 4)
msan_and_mask_byte_v1(eng, 3, 0, 1, 4098, 0 as u8)
val masked_state = msan_get_byte_state_v1(eng, 3, 0)
val byte_4094 = msan_get_byte_state_v1(eng, 1, 4094)
val byte_4099 = msan_get_byte_state_v1(eng, 1, 4099)
val tail_ffi = msan_get_byte_state_v1(eng, 2, 10)
val inv_ok = msan_verify_disjoint_invariant_v1(eng)
val capture_msan = "inv={inv_ok}|neg={neg_ffi}|short={short_ffi}"
expect(inv_ok).to_equal(true)
expect(neg_ffi).to_equal(0) # explained: negative FFI error marks 0 initialized bytes
expect(short_ffi).to_equal(4) # explained: short FFI read commits exact 4 bytes only
expect(byte_4094 == MsanBitStateV1.Defined).to_equal(true)
expect(byte_4099 == MsanBitStateV1.KnownUninitialized).to_equal(true)
expect(tail_ffi == MsanBitStateV1.UnknownHistory).to_equal(true)
expect(masked_state == MsanBitStateV1.Defined).to_equal(true)
expect(capture_msan).to_contain("short=4")
```

</details>

#### detects unordered FastTrack races, upgrades reader vectors, and enforces token matching (negative case)

- Run 3-task shared readers followed by one synchronized vs one unsynchronized writer and relaxed atomic flag
   - Expected: matched is true
   - Expected: race_rep.race_detected is true
   - Expected: clean_rep.race_detected is false
   - Expected: part_rep.partial_history is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 25 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SAN-015
# @req REQ-SAN-016
# @req REQ-SAN-027
# @req REQ-SPY-010
step("Run 3-task shared readers followed by one synchronized vs one unsynchronized writer and relaxed atomic flag")
val eng = tsan_ft_new_v1(false, false)
tsan_ft_check_access_v1(eng, 1, 90, 0, 8, false)
tsan_ft_check_access_v1(eng, 2, 90, 0, 8, false)
# Task 3 synchronized with task 1 only (mismatched token for task 2) -> still races with task 2
tsan_ft_release_v1(eng, 1, 777)
val matched = tsan_ft_acquire_v1(eng, 3, 777)
tsan_ft_relaxed_atomic_access_v1(eng, 2)
val race_rep = tsan_ft_check_access_v1(eng, 3, 90, 0, 8, true)
# Now synchronize task 4 with both task 2 and task 3 on disjoint range
tsan_ft_release_v1(eng, 3, 888)
tsan_ft_acquire_v1(eng, 4, 888)
val clean_rep = tsan_ft_check_access_v1(eng, 4, 90, 16, 4, false)
val partial_eng = tsan_ft_new_v1(true, false)
val part_rep = tsan_ft_check_access_v1(partial_eng, 1, 91, 0, 4, false)
val capture_tsan = "matched={matched}|race={race_rep.race_detected}|clean={clean_rep.race_detected}|partial={part_rep.partial_history}"
expect(matched).to_equal(true)
expect(race_rep.race_detected).to_equal(true)
expect(clean_rep.race_detected).to_equal(false)
expect(part_rep.partial_history).to_equal(true)
expect(capture_tsan).to_contain("race=true")
```

</details>

#### distinguishes unreachable graphs from downgraded mark-queue overflow (boundary negative case)

- Scan root->child with strict vs conservative interior edge, then trigger mark-queue overflow
   - Expected: full_cons.scan_complete is true
   - Expected: full_cons.unreachable_ids.len() equals `1) # explained: node 40 is definitively unreachable`
   - Expected: full_cons.conservative_ids.len() equals `1) # explained: node 30 held via interior edge`
   - Expected: overflow_res.downgraded_incomplete is true
   - Expected: overflow_res.unreachable_ids.len() equals `0) # explained: overflow never fabricates false unreachable leaks`


<details>
<summary>Executable SSpec</summary>

Runnable source: 18 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SAN-017
# @req REQ-SAN-029
step("Scan root->child with strict vs conservative interior edge, then trigger mark-queue overflow")
val live = [10, 20, 30, 40]
val roots = [10]
val edges = [
    LsanNodeEdgeV1(from_id: 10, to_id: 20, is_interior: false),
    LsanNodeEdgeV1(from_id: 20, to_id: 30, is_interior: true)
]
val full_cons = lsan_scan_reachability_v1(live, roots, edges, LsanInteriorPolicyV1.ConservativeInterior, 16, false)
val overflow_res = lsan_scan_reachability_v1(live, roots, edges, LsanInteriorPolicyV1.ConservativeInterior, 2, false)
val capture_lsan = "unreach={full_cons.unreachable_ids.len()}|cons={full_cons.conservative_ids.len()}|ov={overflow_res.downgraded_incomplete}"
expect(full_cons.scan_complete).to_equal(true)
expect(full_cons.unreachable_ids.len()).to_equal(1) # explained: node 40 is definitively unreachable
expect(full_cons.conservative_ids.len()).to_equal(1) # explained: node 30 held via interior edge
expect(overflow_res.downgraded_incomplete).to_equal(true)
expect(overflow_res.unreachable_ids.len()).to_equal(0) # explained: overflow never fabricates false unreachable leaks
expect(capture_lsan).to_contain("ov=true")
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 3 |
| Active scenarios | 3 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

## Provenance

Source: `test/01_unit/lib/sanitizer/msan_tsan_lsan_engines_spec.spl`; SHA-256: `42df5becec97d2e12b40966e50deba171ddca2b72042f309b156c523afd113cd`.
