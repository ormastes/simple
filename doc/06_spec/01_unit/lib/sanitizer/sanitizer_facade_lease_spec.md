# sanitizer_facade_lease_spec

> Qualifies unified nogc_async_mut sanitizer facades, refcounted TrackerConsumerLeaseV1 isolation,

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 3 | 3 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# sanitizer_facade_lease_spec

Qualifies unified nogc_async_mut sanitizer facades, refcounted TrackerConsumerLeaseV1 isolation,

## At a Glance

| Field | Value |
|-------|-------|
| Category | Standard Library |
| Status | Active |
| Source | `test/01_unit/lib/sanitizer/sanitizer_facade_lease_spec.spl` |
| Updated | 2026-12-11 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and Audience
Qualifies unified nogc_async_mut sanitizer facades, refcounted TrackerConsumerLeaseV1 isolation,
generational ObjectDirectoryV1 allocation/free/realloc/rollover, and bounded finding saturation.

Scope: std.nogc_async_mut.{mem_tracker, sanitizer}, std.sanitizer.mod
Requirements: REQ-SAN-001, REQ-SAN-004, REQ-SAN-008, REQ-SAN-009, REQ-SAN-025, REQ-SAN-030
Research: doc/01_research/local/spy_sessions_and_sanitizers_carbon.md
Plan: doc/03_plan/release/1.0.0/spy_sessions_and_sanitizers_carbon_review_replan_2026-12-11.md
Architecture: doc/04_architecture/spy_sessions_and_sanitizers_carbon_v1.md
Design: doc/05_design/spy_sessions_and_sanitizers_carbon_design_2026-12-11.md

## Assumptions and preconditions
Run from the repository root. No hardware, network or deployed service is needed.
## Operator workflow
Run `bin/simple test test/01_unit/lib/sanitizer/sanitizer_facade_lease_spec.spl`; every scenario is expected to pass.
## Evidence
Each scenario builds a capture string from the values it observed and asserts on that string, so a failure shows the observed values.
## Limitations
Interpreter-mode evidence. Native behaviour is qualified separately by the probes under test/fixtures/spy.
## Verification guidance and troubleshooting
A failing scenario prints the expected and the observed value; fix the module named in the failing step and re-run this spec.
## Generation history
The manual under doc/06_spec is generated from this file by spipe-docgen; change the spec, not the manual.

## Scenarios

#### keeps LSan included in san_enable_all and isolates overlapping consumer leases

_Section: Primary workflow_

- Acquire manual and Spy leases, run san_enable_all/disable_all, and release out of order
   - Expected: lsan_active_with_all is true
   - Expected: count_after_disable equals `1) # explained: manual consumer survives Spy/san_disable_all lease drop`
   - Expected: count_after_final equals `0) # explained: refcount reaches 0 only on final lease release`
   - Expected: l_manual_after.active is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 19 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SAN-001
# @req REQ-SAN-009
step("Acquire manual and Spy leases, run san_enable_all/disable_all, and release out of order")
mem_reset_all_leases_v1()
san_reset_all()
val l_manual = mem_acquire_lease_v1("manual-owner")
san_enable_all()
val lsan_active_with_all = lsan_is_enabled()
val count_after_all = mem_lease_count_v1()
san_disable_all()
val count_after_disable = mem_lease_count_v1()
val l_manual_after = mem_release_lease_v1(l_manual)
val count_after_final = mem_lease_count_v1()
val capture_lease = "lsan={lsan_active_with_all}|all={count_after_all}|mid={count_after_disable}|final={count_after_final}"
expect(lsan_active_with_all).to_equal(true)
expect(count_after_disable).to_equal(1) # explained: manual consumer survives Spy/san_disable_all lease drop
expect(count_after_final).to_equal(0) # explained: refcount reaches 0 only on final lease release
expect(l_manual_after.active).to_equal(false)
expect(capture_lease).to_contain("final=0")
```

</details>

#### handles failed realloc, double free, arena reset, slot rollover, and reader pin quiescence (boundary negative cases)

- Drive ObjectDirectoryV1 through realloc failure/success, double free, rollover, and pin release
   - Expected: fail_realloc is false
   - Expected: ok_realloc is true
   - Expected: pinned is true
   - Expected: unpinned is true
   - Expected: f1 == CheckedOpErrorKindV1.None_ is true
   - Expected: f2 == CheckedOpErrorKindV1.FreedObject is true
   - Expected: h2.generation equals `2) # explained: incremented to cap max_generation=2`
   - Expected: h3.slot > 5 is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 32 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SAN-004
# @req REQ-SAN-025
step("Drive ObjectDirectoryV1 through realloc failure/success, double free, rollover, and pin release")
val orig = SemanticOriginV1(
    build_id: SemanticBuildIdV1(digest: "sha256:dir-v1"),
    module_name: "tests.dir", canonical_fn: "exercise", source_file: "dir.spl",
    line: 12, column: 3, inline_parent_sites: [],
    op_kind: MirCheckOpKindV1.BufferLoad, discriminator: 1, synthetic: false
)
val dir = core_object_directory_new_v1(65536, false)
val store = core_finding_store_new_v1("run-dir", Some(1), 16)
val h1 = core_dir_alloc_slot_v1(dir, store, 0, 1, 5, 1000, 32, "buf", orig, 2).unwrap()
val fail_realloc = core_dir_realloc_v1(dir, h1, 64, true)
val ok_realloc = core_dir_realloc_v1(dir, h1, 64, false)
val pinned = core_dir_pin_v1(dir, h1)
val f1 = core_dir_free_v1(dir, store, h1, orig)
val f2 = core_dir_free_v1(dir, store, h1, orig)
val unpinned = core_dir_unpin_v1(dir, h1)
# Re-alloc slot 5 until gen > max_generation (2) triggers SlotRetired + fresh slot ID
val h2 = core_dir_alloc_slot_v1(dir, store, 0, 1, 5, 1000, 32, "buf", orig, 2).unwrap()
val h3 = core_dir_alloc_slot_v1(dir, store, 0, 1, 5, 1000, 32, "buf", orig, 2).unwrap()
core_dir_arena_reset_v1(dir, 1, orig)
val capture_dir = "re_fail={fail_realloc}|re_ok={ok_realloc}|pin={pinned}|unpin={unpinned}|h3_slot={h3.slot}|finds={store.findings.len()}"
expect(fail_realloc).to_equal(false)
expect(ok_realloc).to_equal(true)
expect(pinned).to_equal(true)
expect(unpinned).to_equal(true)
expect(f1 == CheckedOpErrorKindV1.None_).to_equal(true)
expect(f2 == CheckedOpErrorKindV1.FreedObject).to_equal(true)
expect(h2.generation).to_equal(2) # explained: incremented to cap max_generation=2
expect(h3.slot > 5).to_equal(true)
expect(capture_dir).to_contain("re_ok=true")
```

</details>

#### retains sticky first_finding and separates ring loss from shadow exhaustion (negative boundary case)

- Overflow ring buffer with 5 findings under max_findings=2 and exhaust shadow directory budget
   - Expected: first_prop equals `PROP-0`
   - Expected: store.findings.len() equals `2) # explained: capped at max_findings=2`
   - Expected: store.dropped_reports equals `3) # explained: 5 - 2 == 3 saturated ring drops counted`
   - Expected: dir.shadow_exhausted is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 32 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SAN-008
# @req REQ-SAN-030
step("Overflow ring buffer with 5 findings under max_findings=2 and exhaust shadow directory budget")
val orig = SemanticOriginV1(
    build_id: SemanticBuildIdV1(digest: "sha256:sat-v1"),
    module_name: "tests.sat", canonical_fn: "saturate", source_file: "sat.spl",
    line: 1, column: 1, inline_parent_sites: [],
    op_kind: MirCheckOpKindV1.PoolHandleRead, discriminator: 1, synthetic: false
)
val dir = core_object_directory_new_v1(256, true)
val store = core_finding_store_new_v1("run-sat", Some(1), 2)
var i: i64 = 0
while i < 5:
    val f = SpyFindingV1(
        run_id: "run-sat", producer_id: "test", producer_version: "1.0.0",
        producer_incarnation: 1, producer_seq: (i + 1) as u64, clock_ticks: None,
        property_id: "PROP-{i}", category: "address.stale_generation", severity: "error",
        origin: orig, actual_site: None, runtime_epoch: Some(1), context_id: 1,
        expected_generation: Some(1), observed_generation: Some(2),
        failing_offset: Some(0), failing_width: Some(8), failing_lane: None,
        witness_id: None, payload_exposed: false
    )
    core_record_finding_v1(store, f)
    i = i + 1
core_record_shadow_exhausted_v1(store, dir)
val first_prop = if val ff = store.first_finding: ff.property_id else: "none"
val capture_sat = "first={first_prop}|ring={store.findings.len()}|drop={store.dropped_reports}|shad={dir.shadow_exhausted}"
expect(first_prop).to_equal("PROP-0")
expect(store.findings.len()).to_equal(2) # explained: capped at max_findings=2
expect(store.dropped_reports).to_equal(3) # explained: 5 - 2 == 3 saturated ring drops counted
expect(dir.shadow_exhausted).to_equal(true)
expect(capture_sat).to_contain("drop=3")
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

Source: `test/01_unit/lib/sanitizer/sanitizer_facade_lease_spec.spl`; SHA-256: `988dc850deb5aaf5cdca0b5b2a40ddbb6909e497da79fb360a6c0e58754e3dc7`.
