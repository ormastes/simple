# gateway_reader_pin_spec

> Descriptor-pinned cache gateway acceptance for compiler-cache maintainers. The fixture

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 3 | 3 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# gateway_reader_pin_spec

Descriptor-pinned cache gateway acceptance for compiler-cache maintainers. The fixture

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/02_integration/compiler/cache/gateway_reader_pin_spec.spl` |
| Updated | 2026-11-30 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Descriptor-pinned cache gateway acceptance for compiler-cache maintainers. The fixture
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

### descriptor-pinned cache gateway

#### serves only a canonical object whose catalog generation and manifest match

- Publish canonical bytes, pin one even generation, and verify the descriptor-backed hit
   - Expected: hit.present is true
   - Expected: hit.canonical_bytes equals `envelope`
   - Expected: subject.release_direct_read_pin(pin).is_ok() is true
   - Expected: file_delete(root + ".claim") is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 18 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Publish canonical bytes, pin one even generation, and verify the descriptor-backed hit")
val root = gateway_reader_owned_root("reader").unwrap()
val envelope = canonical_cache_encode_envelope_v1(
    canonical_cache_kind_source_blob_v1(), 1, [1, 2, 3])
val object = verified_cas_put_v1(root, "source_blob", envelope).unwrap()
val manifest = digest("3")
val catalog = CacheCatalogProjectionV1.memory().unwrap()
catalog.apply(ActionRootRecordV1(sequence: 0, action_digest: digest("a"),
    object_kind: "source_blob", object_digest: object,
    manifest_digest: manifest), 6).unwrap()
var subject = gateway(root, catalog, manifest)
val pin = subject.begin_direct_read(10000).unwrap()
val hit = subject.lookup_verified_action(digest("a"), pin).unwrap()
expect(hit.present).to_equal(true)
expect(hit.canonical_bytes).to_equal(envelope)
expect(subject.release_direct_read_pin(pin).is_ok()).to_equal(true)
dir_remove_all(root)
expect(file_delete(root + ".claim")).to_equal(true)
```

</details>

#### rejects corruption, forged and expired pins, generation changes, and odd GC admission

- Exercise every fail-closed reader authority boundary
   - Expected: observed_now >= short_pin.expires_monotonic is true
   - Expected: expired.is_err() is true
   - Expected: expired.unwrap_err().code equals `CacheErrorCodeV1.CachePinExpired`
   - Expected: stale_generation.is_err() is true
   - Expected: stale_generation.unwrap_err().code equals `CacheErrorCodeV1.CachePinExpired`
   - Expected: subject.release_direct_read_pin(ordinary).is_ok() is true
   - Expected: regression.is_err() is true
   - Expected: regression.unwrap_err().code equals `CacheErrorCodeV1.CacheUnavailable`
   - Expected: cache_host_reader_gc_begin_v1(host_root, 8) equals `9`
   - Expected: gc_refused.is_err() is true
   - Expected: gc_refused.unwrap_err().code equals `CacheErrorCodeV1.CachePinExpired`
   - Expected: cache_host_reader_gc_end_v1(host_root, 9, 7) equals `10`
   - Expected: file_write(verified_cas_object_path_v1(root, "source_blob", object).unwrap(), "00") is true
   - Expected: file_delete(root + ".claim") is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 65 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Exercise every fail-closed reader authority boundary")
val root = gateway_reader_owned_root("hostile").unwrap()
val envelope = canonical_cache_encode_envelope_v1(
    canonical_cache_kind_source_blob_v1(), 1, [7, 8, 9])
val object = verified_cas_put_v1(root, "source_blob", envelope).unwrap()
val manifest = digest("3")
val catalog = CacheCatalogProjectionV1.memory().unwrap()
catalog.apply(ActionRootRecordV1(sequence: 0, action_digest: digest("a"),
    object_kind: "source_blob", object_digest: object,
    manifest_digest: manifest), 6).unwrap()
var subject = gateway(root, catalog, manifest)
val pin = subject.begin_direct_read(10000).unwrap()
val forged = DirectReadPinV1(pin_id: "1", process_instance_nonce: pin.process_instance_nonce,
    boot_identity_digest: pin.boot_identity_digest,
    reader_admission_epoch: pin.reader_admission_epoch,
    journal_superblock_generation: pin.journal_superblock_generation,
    pinned_manifest_digest: pin.pinned_manifest_digest,
    created_monotonic: pin.created_monotonic,
    expires_monotonic: pin.expires_monotonic,
    namespace_entry_digest: pin.namespace_entry_digest)
expect(subject.get_verified("source_blob", object,
    CacheLimitsV1(max_bytes: 1024, max_entries: 1), forged).is_err()).to_equal(true)
val short_pin = subject.begin_direct_read(5).unwrap()
var observed_now = time_now_monotonic_ms()
var wait_polls = 0
while observed_now < short_pin.expires_monotonic and wait_polls < 2000:
    thread_sleep(1)
    observed_now = time_now_monotonic_ms()
    wait_polls = wait_polls + 1
expect(observed_now >= short_pin.expires_monotonic).to_equal(true)
val expired = subject.get_verified("source_blob", object,
    CacheLimitsV1(max_bytes: 1024, max_entries: 1), short_pin)
expect(expired.is_err()).to_equal(true)
expect(expired.unwrap_err().code).to_equal(CacheErrorCodeV1.CachePinExpired)

val generation_pin = subject.begin_direct_read(10000).unwrap()
subject.journal_generation = 7
val stale_generation = subject.lookup_verified_action(digest("a"), generation_pin)
expect(stale_generation.is_err()).to_equal(true)
expect(stale_generation.unwrap_err().code).to_equal(CacheErrorCodeV1.CachePinExpired)
subject.journal_generation = 6
val ordinary = subject.begin_direct_read(10000).unwrap()
expect(subject.release_direct_read_pin(ordinary).is_ok()).to_equal(true)
val regression_subject = gateway(root, catalog, manifest)
regression_subject.monotonic_now = time_now_monotonic_ms() + 1000000
val regression = regression_subject.begin_direct_read(10000)
expect(regression.is_err()).to_equal(true)
expect(regression.unwrap_err().code).to_equal(CacheErrorCodeV1.CacheUnavailable)
val host_root = cache_host_open_root_v1(root)
expect(cache_host_reader_gc_begin_v1(host_root, 8)).to_equal(9)
val gc_refused = subject.lookup_verified_action(digest("a"), generation_pin)
expect(gc_refused.is_err()).to_equal(true)
expect(gc_refused.unwrap_err().code).to_equal(CacheErrorCodeV1.CachePinExpired)
expect(cache_host_reader_gc_end_v1(host_root, 9, 7)).to_equal(10)
_ = cache_host_close_root_v1(host_root)
# RED gap: no public fault-injection surface can make the trusted
# monotonic provider return a negative value without a fake selector.
expect(file_write(verified_cas_object_path_v1(root, "source_blob", object).unwrap(), "00")).to_equal(true)
subject.reader_admission_epoch = 10
subject.journal_generation = 7
val fresh = subject.begin_direct_read(10000).unwrap()
expect(subject.get_verified("source_blob", object,
    CacheLimitsV1(max_bytes: 1024, max_entries: 1), fresh).is_err()).to_equal(true)
dir_remove_all(root)
expect(file_delete(root + ".claim")).to_equal(true)
```

</details>

#### keeps native_object fail closed until a canonical codec tag exists

<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val root = path_absolute(get_temp_dir() + "/simple-cache-gateway-native-object-{rt_getpid()}")
expect(verified_cas_object_path_v1(root, "native_object", digest("a")).is_err()).to_equal(true)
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

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-CSM-001`
- `REQ-CSM-003`
- `REQ-CSM-006`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `edec16a777c49ab7efeea114636d97797972211e3cc3bf5d54fe56a93505fb3b`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `edec16a777c49ab7efeea114636d97797972211e3cc3bf5d54fe56a93505fb3b`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `edec16a777c49ab7efeea114636d97797972211e3cc3bf5d54fe56a93505fb3b`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **80/100**; effective score: **49/100**; blockers: **1**.

SSpec documentization score: 49/100
source: 02_integration/compiler/cache/gateway_reader_pin_spec.spl
mirror: doc/06_spec/02_integration/compiler/cache/gateway_reader_pin_spec.md (current)
findings: 9 blockers: 1
  narrative=100 structure=90 oracle=80
  traceability=60 evidence=80 coverage=100 maintainability=45
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
  raw=80; blocker cap makes effective=49
02_integration/compiler/cache/gateway_reader_pin_spec.spl:1:1: advice SSDOC-MNT-001 [maintainability] (-15): multiple scenarios form a flat, unfolded presentation
  why: Long flat dumps obscure the primary workflow.
  improve: Group secondary detail and keep the primary workflow visible.
02_integration/compiler/cache/gateway_reader_pin_spec.spl:1:1: advice SSDOC-MNT-007 [maintainability] (-10): research, plan, architecture, or design metadata links are incomplete
  why: Reviewers need selected lifecycle evidence, not inferred project state.
  improve: Link the selected lifecycle artifacts or configure a reasoned scope suppression.
02_integration/compiler/cache/gateway_reader_pin_spec.spl:1:1: advice SSDOC-ORA-003 [oracle] (-20): 2 unexplained numeric expected value(s)
  why: Reviewers need to know why a magic expected value is authoritative.
  improve: Name the authoritative expected value or add a '# oracle:' explanation.
02_integration/compiler/cache/gateway_reader_pin_spec.spl:1:1: blocker SSDOC-TRC-003 [traceability] (-40): 3 declared requirement(s) have no scenario binding
  why: A requirement list without scenario evidence is inventory, not traceability.
  improve: Bind the stable requirement ID inside its executable scenario or explicit blocked case.
02_integration/compiler/cache/gateway_reader_pin_spec.spl:76:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'serves only a canonical object whose catalog generation and manifest match' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
02_integration/compiler/cache/gateway_reader_pin_spec.spl:96:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'rejects corruption, forged and expired pins, generation changes, and odd GC admission' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
02_integration/compiler/cache/gateway_reader_pin_spec.spl:163:1: warning SSDOC-BEH-001 [structure] (-10): scenario 'keeps native_object fail closed until a canonical codec tag exists' has no visible step flow
  why: Ordered visible actions make the manual operable.
  improve: Add ordered step("...") calls for meaningful actions.
doc/06_spec/02_integration/compiler/cache/gateway_reader_pin_spec.md:1:1: advice SSDOC-MNT-005 [maintainability] (-10): generated manual lacks verification or troubleshooting guidance
  why: Operators need recovery and evidence interpretation guidance.
  improve: Author verification and recovery facts in SSpec and regenerate.
doc/06_spec/02_integration/compiler/cache/gateway_reader_pin_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions, evidence, recovery/troubleshooting
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
