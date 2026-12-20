# reader_pin_gc_guard_spec

> Reader-pin GC authority refusal acceptance for compiler-cache maintainers. The fixture

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 4 | 4 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# reader_pin_gc_guard_spec

Reader-pin GC authority refusal acceptance for compiler-cache maintainers. The fixture

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/02_integration/compiler/cache/reader_pin_gc_guard_spec.spl` |
| Updated | 2026-11-30 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Reader-pin GC authority refusal acceptance for compiler-cache maintainers. The fixture
uses canonical absolute, exclusively claimed roots while retaining the original
positive and hostile-input oracles. This is test portability debt repair.

## Operator workflow
Review and admit a supported descriptor-bound cache host provider before running
this spec. Inspect the original typed root/publication failure before any
secondary digest or readback assertion. Preserve the owned fixture on failure.

## Compatibility and limitations
Functional status is UNVERIFIED. The selected P1 Windows producer6a34e043
(recorded source156d68b87ed07d900f0ee4b354a390bd026bf5f0) has an explicitly
unsupported cache-host authority seam. These known unsupported cases have not
been rerun. NativeC Windows implementation presence is not RC71 qualification;
a supported NativeC provider and immutable candidate binding remain pending.
No permission bypass, fallback, production API change or in-development product
tag is introduced. Current manual generation is source metadata, not testPASS.
Tracking: doc/08_tracking/bug/cache_authority_fixture_roots_nonportable_2026_12_01.md

## Scenarios

### reader pin GC guard

#### validates a real pin but refuses the non-generation-bound GC barrier

- Create a real host pin and revalidate every bound identity field
   - Expected: reader_pin_authority(pin).opaque_handle > 0 is true
   - Expected: guard.reader_epoch() equals `8`
   - Expected: guard.generation() equals `6`
   - Expected: guard.validate_live_pin_identity(pin, 101).is_ok() is true
- Refuse before epoch mutation because begin cannot atomically bind generation
- Prove refusal left even-epoch reader admission usable
   - Expected: reader_pin_authority(second).opaque_handle > 0 is true
   - Expected: guard.validate_live_pin_identity(second, 103).is_ok() is true
   - Expected: release_pin(second) equals `0`
   - Expected: release_pin(pin) equals `0`
   - Expected: guard.close() is true
   - Expected: guard.close() is false
   - Expected: file_delete(root_path + ".claim") is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 39 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Create a real host pin and revalidate every bound identity field")
val root_path = reader_gc_owned_root("guard").unwrap()
val manifest = digest("manifest")
val pin = acquire_pin(root_path, 8, 6, manifest, 100)
expect(reader_pin_authority(pin).opaque_handle > 0).to_equal(true)
var guard = reader_pin_gc_guard_open(root_path, 8, 6).unwrap()
expect(guard.reader_epoch()).to_equal(8)
expect(guard.generation()).to_equal(6)
expect(guard.validate_live_pin_identity(pin, 101).is_ok()).to_equal(true)
var tampered = pin
tampered.boot_identity_digest = digest("other-boot")
expect(guard.validate_live_pin_identity(tampered, 101)).to_equal(
    Err(ReaderPinGcGuardError.PinGenerationMismatch))
expect(guard.validate_live_pin_identity(pin, 10100)).to_equal(
    Err(ReaderPinGcGuardError.PinGenerationMismatch))
expect(guard.begin_authoritative_final_scan(10, 6)).to_equal(
    Err(ReaderPinGcGuardError.PinGenerationMismatch))

step("Refuse before epoch mutation because begin cannot atomically bind generation")
val refused = guard.begin_authoritative_final_scan(8, 6)
expect(refused).to_equal(
    Err(ReaderPinGcGuardError.HostGenerationBindingUnavailable))

step("Prove refusal left even-epoch reader admission usable")
val second = acquire_pin(root_path, 8, 6, manifest, 102)
expect(reader_pin_authority(second).opaque_handle > 0).to_equal(true)
expect(guard.validate_live_pin_identity(second, 103).is_ok()).to_equal(true)
expect(release_pin(second)).to_equal(0)
expect(guard.validate_live_pin_identity(second, 104)).to_equal(
    Err(ReaderPinGcGuardError.PinGenerationMismatch))
expect(release_pin(pin)).to_equal(0)
expect(guard.close()).to_equal(true)
expect(guard.validate_live_pin_identity(pin, 105)).to_equal(
    Err(ReaderPinGcGuardError.Released))
expect(guard.begin_authoritative_final_scan(8, 6)).to_equal(
    Err(ReaderPinGcGuardError.Released))
expect(guard.close()).to_equal(false)
dir_remove_all(root_path)
expect(file_delete(root_path + ".claim")).to_equal(true)
```

</details>

#### does not mistake caller generation or stale pin fields for host authority

<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val root_path = reader_gc_owned_root("mismatch").unwrap()
val pin = acquire_pin(root_path, 12, 9, digest("current"), 200)
var stale_guard = reader_pin_gc_guard_open(root_path, 12, 8).unwrap()
expect(stale_guard.validate_live_pin_identity(pin, 201)).to_equal(
    Err(ReaderPinGcGuardError.PinGenerationMismatch))
expect(stale_guard.begin_authoritative_final_scan(12, 8)).to_equal(
    Err(ReaderPinGcGuardError.HostGenerationBindingUnavailable))
expect(stale_guard.close()).to_equal(true)
expect(release_pin(pin)).to_equal(0)
dir_remove_all(root_path)
expect(file_delete(root_path + ".claim")).to_equal(true)
```

</details>

#### keeps old packs and mature orphans ineligible without complete root authority

- Check two-generation and grace arithmetic as advisory facts only
   - Expected: reader_pin_gc_orphan_age_ready(4, 5, 1000, 5000, 1000) is false
   - Expected: reader_pin_gc_orphan_age_ready(4, 6, 1000, 1999, 1000) is false
   - Expected: reader_pin_gc_orphan_age_ready(4, 6, 1000, 2000, 1000) is true
- Refuse deletion because complete host roots pins and unlink are unavailable
   - Expected: reader_pin_gc_authoritative_delete_available() is false
   - Expected: reader_pin_gc_retired_generation_must_retain() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Check two-generation and grace arithmetic as advisory facts only")
expect(reader_pin_gc_orphan_age_ready(4, 5, 1000, 5000, 1000)).to_equal(false)
expect(reader_pin_gc_orphan_age_ready(4, 6, 1000, 1999, 1000)).to_equal(false)
expect(reader_pin_gc_orphan_age_ready(4, 6, 1000, 2000, 1000)).to_equal(true)
expect(reader_pin_gc_orphan_age_ready(
    0x7ffffffffffffffd, 0x7fffffffffffffff,
    0x7ffffffffffffffd, 0x7fffffffffffffff, 2)).to_equal(true)

step("Refuse deletion because complete host roots pins and unlink are unavailable")
expect(reader_pin_gc_authoritative_delete_available()).to_equal(false)
expect(reader_pin_gc_delete_blocker()).to_equal(
    "complete_host_root_pin_snapshot_and_descriptor_unlink_unavailable")
expect(reader_pin_gc_retired_generation_must_retain()).to_equal(true)
```

</details>

#### rejects invalid epochs and absent roots before creating a guard

<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val owned = reader_gc_owned_root("absent-parent").unwrap()
val absent = owned + "/never-created"
expect(is_dir(absent)).to_equal(false)
expect(reader_pin_gc_guard_open(absent, 8, 1)).to_equal(
    Err(ReaderPinGcGuardError.RootUnavailable))
expect(reader_pin_gc_guard_open(absent, 9, 1)).to_equal(
    Err(ReaderPinGcGuardError.InvalidInput))
dir_remove_all(owned)
expect(file_delete(owned + ".claim")).to_equal(true)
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


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-CSM-008`
- `REQ-CSM-012`
- `REQ-CSM-024`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `e3e3f12093a1e57e5de80f9a1eaacf3f229b6cf829eef208ee1e2c638b5df7cb`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `e3e3f12093a1e57e5de80f9a1eaacf3f229b6cf829eef208ee1e2c638b5df7cb`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `e3e3f12093a1e57e5de80f9a1eaacf3f229b6cf829eef208ee1e2c638b5df7cb`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **76/100**; effective score: **49/100**; blockers: **1**.

SSpec documentization score: 49/100
source: 02_integration/compiler/cache/reader_pin_gc_guard_spec.spl
mirror: doc/06_spec/02_integration/compiler/cache/reader_pin_gc_guard_spec.md (current)
findings: 10 blockers: 1
  narrative=100 structure=80 oracle=70
  traceability=60 evidence=80 coverage=100 maintainability=45
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
  raw=76; blocker cap makes effective=49
02_integration/compiler/cache/reader_pin_gc_guard_spec.spl:1:1: advice SSDOC-MNT-001 [maintainability] (-15): multiple scenarios form a flat, unfolded presentation
  why: Long flat dumps obscure the primary workflow.
  improve: Group secondary detail and keep the primary workflow visible.
02_integration/compiler/cache/reader_pin_gc_guard_spec.spl:1:1: advice SSDOC-MNT-007 [maintainability] (-10): research, plan, architecture, or design metadata links are incomplete
  why: Reviewers need selected lifecycle evidence, not inferred project state.
  improve: Link the selected lifecycle artifacts or configure a reasoned scope suppression.
02_integration/compiler/cache/reader_pin_gc_guard_spec.spl:1:1: advice SSDOC-ORA-003 [oracle] (-30): 5 unexplained numeric expected value(s)
  why: Reviewers need to know why a magic expected value is authoritative.
  improve: Name the authoritative expected value or add a '# oracle:' explanation.
02_integration/compiler/cache/reader_pin_gc_guard_spec.spl:1:1: blocker SSDOC-TRC-003 [traceability] (-40): 3 declared requirement(s) have no scenario binding
  why: A requirement list without scenario evidence is inventory, not traceability.
  improve: Bind the stable requirement ID inside its executable scenario or explicit blocked case.
02_integration/compiler/cache/reader_pin_gc_guard_spec.spl:81:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'validates a real pin but refuses the non-generation-bound GC barrier' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
02_integration/compiler/cache/reader_pin_gc_guard_spec.spl:122:1: warning SSDOC-BEH-001 [structure] (-10): scenario 'does not mistake caller generation or stale pin fields for host authority' has no visible step flow
  why: Ordered visible actions make the manual operable.
  improve: Add ordered step("...") calls for meaningful actions.
02_integration/compiler/cache/reader_pin_gc_guard_spec.spl:135:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'keeps old packs and mature orphans ineligible without complete root authority' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
02_integration/compiler/cache/reader_pin_gc_guard_spec.spl:150:1: warning SSDOC-BEH-001 [structure] (-10): scenario 'rejects invalid epochs and absent roots before creating a guard' has no visible step flow
  why: Ordered visible actions make the manual operable.
  improve: Add ordered step("...") calls for meaningful actions.
doc/06_spec/02_integration/compiler/cache/reader_pin_gc_guard_spec.md:1:1: advice SSDOC-MNT-005 [maintainability] (-10): generated manual lacks verification or troubleshooting guidance
  why: Operators need recovery and evidence interpretation guidance.
  improve: Author verification and recovery facts in SSpec and regenerate.
doc/06_spec/02_integration/compiler/cache/reader_pin_gc_guard_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions, evidence, recovery/troubleshooting
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
