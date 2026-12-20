# coherent_snapshot_cas_spec

> Coherent snapshot and immutable CAS acceptance for compiler-cache maintainers. The fixture

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 9 | 9 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# coherent_snapshot_cas_spec

Coherent snapshot and immutable CAS acceptance for compiler-cache maintainers. The fixture

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/02_integration/compiler/cache/coherent_snapshot_cas_spec.spl` |
| Updated | 2026-11-30 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Coherent snapshot and immutable CAS acceptance for compiler-cache maintainers. The fixture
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

### coherent snapshot freezer

#### accepts one anchored same-handle generation

- Freeze bytes from one anchored handle
   - Expected: snapshot_attempt_stable_v1(stable) is true
   - Expected: frozen.is_ok() is true
   - Expected: frozen.unwrap().source_blobs.len() equals `1`
   - Expected: frozen.unwrap().accepted_attempt equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Freeze bytes from one anchored handle")
val stable = attempt([102, 110, 32, 109, 97, 105, 110],
    "b".repeat(64), "stable-1", "c".repeat(64),
    [102, 110, 32, 109, 97, 105, 110])
expect(snapshot_attempt_stable_v1(stable)).to_equal(true)
val frozen = freeze_compile_snapshot_v1([stable], metadata())
expect(frozen.is_ok()).to_equal(true)
expect(frozen.unwrap().source_blobs.len()).to_equal(1)
expect(frozen.unwrap().accepted_attempt).to_equal(0)
```

</details>

#### retries once after same-stat content mutation and accepts only the second generation

- Discard a changed first generation before publication
   - Expected: snapshot_attempt_stable_v1(changed) is false
   - Expected: frozen.accepted_attempt equals `1`
   - Expected: frozen.rejected_attempt_digests.len() equals `1`
   - Expected: frozen.source_blobs[0].source_bytes equals `[98]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Discard a changed first generation before publication")
val changed = attempt([97], "b".repeat(64), "stable-1", "c".repeat(64), [98])
val stable = attempt([98], "b".repeat(64), "stable-1", "c".repeat(64), [98])
expect(snapshot_attempt_stable_v1(changed)).to_equal(false)
val frozen = freeze_compile_snapshot_v1([changed, stable], metadata()).unwrap()
expect(frozen.accepted_attempt).to_equal(1)
expect(frozen.rejected_attempt_digests.len()).to_equal(1)
expect(frozen.source_blobs[0].source_bytes).to_equal([98])
```

</details>

#### returns source_snapshot_unstable after the second mutation

- Reject two changing generations
   - Expected: frozen.is_err() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Reject two changing generations")
val first = attempt([97], "physical-2", "stable-1", "dir-1", [97])
val second = attempt([98], "physical-3", "stable-1", "dir-1", [98])
val frozen = freeze_compile_snapshot_v1([first, second], metadata())
expect(frozen.is_err()).to_equal(true)
```

</details>

#### rejects a candidate appearing in an anchored directory

- Revalidate ordered positive and negative candidates
   - Expected: snapshot_attempt_stable_v1(changed) is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Revalidate ordered positive and negative candidates")
val changed = attempt([97], "b".repeat(64), "stable-1", "9".repeat(64), [97])
expect(snapshot_attempt_stable_v1(changed)).to_equal(false)
```

</details>

#### rejects case or Unicode normalization alias candidates

- Reject ambiguous logical resolution candidates
   - Expected: resolution_witness_valid_v1(witness) is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Reject ambiguous logical resolution candidates")
val digest = source_blob_digest_v1([97])
val first = candidate("pkg/A.spl", digest)
val second = ResolutionCandidateV1(
    order: 1, logical_path: "pkg/a.spl", normalization_key: "pkg/A.spl",
    physical_identity_digest: "8".repeat(64),
    parent_directory_generation_digest: "c".repeat(64), entry_kind: "regular",
    exists: true, selected: false, content_digest: digest,
    symlink_chain_digest: "d".repeat(64))
val witness = make_resolution_witness_v1(
    "e".repeat(64), "f".repeat(64), [first, second], 0, [])
expect(resolution_witness_valid_v1(witness)).to_equal(false)
```

</details>

#### rejects root, namespace, duplicate source, and unproved absence mismatches

- Bind every witness and absence to one root namespace
   - Expected: snapshot_attempt_stable_v1(wrong_root) is false
   - Expected: snapshot_attempt_stable_v1(duplicate) is false
   - Expected: snapshot_attempt_stable_v1(unproved_absence) is false
   - Expected: freeze_compile_snapshot_v1([stable], wrong_metadata).is_err() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 37 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Bind every witness and absence to one root namespace")
val stable = attempt([97], "b".repeat(64), "stable-1",
    "c".repeat(64), [97])
val wrong_root = SnapshotAttemptV1(
    root_trust_digest: "0".repeat(64), sources: stable.sources,
    resolution_witnesses: stable.resolution_witnesses,
    negative_candidates: stable.negative_candidates,
    directory_generations_before: stable.directory_generations_before,
    directory_generations_after: stable.directory_generations_after,
    generated_inputs_before: [], generated_inputs_after: [])
expect(snapshot_attempt_stable_v1(wrong_root)).to_equal(false)
val duplicate = SnapshotAttemptV1(
    root_trust_digest: stable.root_trust_digest,
    sources: [stable.sources[0], stable.sources[0]],
    resolution_witnesses: stable.resolution_witnesses,
    negative_candidates: [],
    directory_generations_before: stable.directory_generations_before,
    directory_generations_after: stable.directory_generations_after,
    generated_inputs_before: [], generated_inputs_after: [])
expect(snapshot_attempt_stable_v1(duplicate)).to_equal(false)
val unproved_absence = SnapshotAttemptV1(
    root_trust_digest: stable.root_trust_digest, sources: stable.sources,
    resolution_witnesses: stable.resolution_witnesses,
    negative_candidates: [NegativeCandidateV1(
        anchor: logical("pkg"), logical_candidate: logical("pkg/missing.spl"),
        absence_witness_digest: "7".repeat(64))],
    directory_generations_before: stable.directory_generations_before,
    directory_generations_after: stable.directory_generations_after,
    generated_inputs_before: [], generated_inputs_after: [])
expect(snapshot_attempt_stable_v1(unproved_absence)).to_equal(false)
val wrong_metadata = SnapshotFreezeMetadataV1(
    repository_namespace_digest: "9".repeat(64),
    path_policy_digest: "1".repeat(64), configuration_digest: "2".repeat(64),
    target_layout_digest: "3".repeat(64), compiler_owner_digest: "4".repeat(64),
    runtime_digest: "5".repeat(64), provider_manifests: [],
    toolchain_component_digests: [])
expect(freeze_compile_snapshot_v1([stable], wrong_metadata).is_err()).to_equal(true)
```

</details>

### verified immutable CAS

#### shares identical envelopes across checkout-relative presentation roots

- Verify content identity excludes checkout location
   - Expected: dir_create_all(base + "/worktree-a") is true
   - Expected: dir_create_all(base + "/worktree-b") is true
   - Expected: first equals `second`
   - Expected: loaded.present is true
   - Expected: loaded.canonical_envelope equals `envelope`
   - Expected: file_delete(base + ".claim") is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Verify content identity excludes checkout location")
val base = coherent_cas_owned_root("shared").unwrap()
expect(dir_create_all(base + "/worktree-a")).to_equal(true)
expect(dir_create_all(base + "/worktree-b")).to_equal(true)
val envelope = canonical_cache_encode_envelope_v1(canonical_cache_kind_source_blob_v1(), 1, [1, 2, 3, 0, 255])
val first = verified_cas_put_v1("{base}/worktree-a", "source_blob", envelope).unwrap()
val second = verified_cas_put_v1("{base}/worktree-b", "source_blob", envelope).unwrap()
expect(first).to_equal(second)
val loaded = verified_cas_get_v1("{base}/worktree-b", "source_blob", second, 1024).unwrap()
expect(loaded.present).to_equal(true)
expect(loaded.canonical_envelope).to_equal(envelope)
dir_remove_all(base)
expect(file_delete(base + ".claim")).to_equal(true)
```

</details>

#### quarantines digest corruption instead of serving bytes

- Reject and quarantine a corrupt immutable object
   - Expected: file_write(path, "00") is true
   - Expected: verified_cas_get_v1(base, "source_blob", digest, 1024).is_err() is true
   - Expected: file_exists(path) is false
   - Expected: file_delete(base + ".claim") is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Reject and quarantine a corrupt immutable object")
val base = coherent_cas_owned_root("corrupt").unwrap()
val envelope = canonical_cache_encode_envelope_v1(canonical_cache_kind_source_blob_v1(), 1, [9, 8, 7])
val digest = verified_cas_put_v1(base, "source_blob", envelope).unwrap()
val path = verified_cas_object_path_v1(base, "source_blob", digest).unwrap()
expect(file_write(path, "00")).to_equal(true)
expect(verified_cas_get_v1(base, "source_blob", digest, 1024).is_err()).to_equal(true)
expect(file_exists(path)).to_equal(false)
dir_remove_all(base)
expect(file_delete(base + ".claim")).to_equal(true)
```

</details>

#### rejects a final-component symlink without reading its target

- Reject CAS pathname substitution attacks
   - Expected: file_write(target, "secret") is true
   - Expected: file_delete(path) is true
   - Expected: rt_package_create_symlink(target, path) equals `0`
   - Expected: verified_cas_get_v1(base, "source_blob", digest, 1024).is_err() is true
   - Expected: file_exists(target) is true
   - Expected: file_delete(base + ".claim") is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Reject CAS pathname substitution attacks")
val base = coherent_cas_owned_root("symlink").unwrap()
val envelope = canonical_cache_encode_envelope_v1(canonical_cache_kind_source_blob_v1(), 1, [4, 5, 6])
val digest = verified_cas_put_v1(base, "source_blob", envelope).unwrap()
val path = verified_cas_object_path_v1(base, "source_blob", digest).unwrap()
val target = "{base}/attacker-target"
expect(file_write(target, "secret")).to_equal(true)
expect(file_delete(path)).to_equal(true)
expect(rt_package_create_symlink(target, path)).to_equal(0)
expect(verified_cas_get_v1(base, "source_blob", digest, 1024).is_err()).to_equal(true)
expect(file_exists(target)).to_equal(true)
dir_remove_all(base)
expect(file_delete(base + ".claim")).to_equal(true)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 9 |
| Active scenarios | 9 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-CSM-001`
- `REQ-CSM-002`
- `REQ-CSM-003`
- `REQ-CSM-006`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `263736d40352ea5bd73366aa1763e535855d235532911982e37813ec36ffa245`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `263736d40352ea5bd73366aa1763e535855d235532911982e37813ec36ffa245`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `263736d40352ea5bd73366aa1763e535855d235532911982e37813ec36ffa245`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **78/100**; effective score: **49/100**; blockers: **1**.

SSpec documentization score: 49/100
source: 02_integration/compiler/cache/coherent_snapshot_cas_spec.spl
mirror: doc/06_spec/02_integration/compiler/cache/coherent_snapshot_cas_spec.md (current)
findings: 9 blockers: 1
  narrative=100 structure=100 oracle=70
  traceability=60 evidence=70 coverage=100 maintainability=45
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
  raw=78; blocker cap makes effective=49
02_integration/compiler/cache/coherent_snapshot_cas_spec.spl:1:1: advice SSDOC-MNT-001 [maintainability] (-15): multiple scenarios form a flat, unfolded presentation
  why: Long flat dumps obscure the primary workflow.
  improve: Group secondary detail and keep the primary workflow visible.
02_integration/compiler/cache/coherent_snapshot_cas_spec.spl:1:1: advice SSDOC-MNT-007 [maintainability] (-10): research, plan, architecture, or design metadata links are incomplete
  why: Reviewers need selected lifecycle evidence, not inferred project state.
  improve: Link the selected lifecycle artifacts or configure a reasoned scope suppression.
02_integration/compiler/cache/coherent_snapshot_cas_spec.spl:1:1: advice SSDOC-ORA-003 [oracle] (-30): 5 unexplained numeric expected value(s)
  why: Reviewers need to know why a magic expected value is authoritative.
  improve: Name the authoritative expected value or add a '# oracle:' explanation.
02_integration/compiler/cache/coherent_snapshot_cas_spec.spl:1:1: blocker SSDOC-TRC-003 [traceability] (-40): 4 declared requirement(s) have no scenario binding
  why: A requirement list without scenario evidence is inventory, not traceability.
  improve: Bind the stable requirement ID inside its executable scenario or explicit blocked case.
02_integration/compiler/cache/coherent_snapshot_cas_spec.spl:116:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'accepts one anchored same-handle generation' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
02_integration/compiler/cache/coherent_snapshot_cas_spec.spl:127:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'retries once after same-stat content mutation and accepts only the second generation' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
02_integration/compiler/cache/coherent_snapshot_cas_spec.spl:137:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'returns source_snapshot_unstable after the second mutation' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
doc/06_spec/02_integration/compiler/cache/coherent_snapshot_cas_spec.md:1:1: advice SSDOC-MNT-005 [maintainability] (-10): generated manual lacks verification or troubleshooting guidance
  why: Operators need recovery and evidence interpretation guidance.
  improve: Author verification and recovery facts in SSpec and regenerate.
doc/06_spec/02_integration/compiler/cache/coherent_snapshot_cas_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions, evidence, recovery/troubleshooting
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
