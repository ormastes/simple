# reverse_reference_coordinator_p5_spec

> Reverse-reference coordinator persistence acceptance for compiler-cache maintainers. The fixture

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 11 | 11 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# reverse_reference_coordinator_p5_spec

Reverse-reference coordinator persistence acceptance for compiler-cache maintainers. The fixture

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/02_integration/compiler/cache/reverse_reference_coordinator_p5_spec.spl` |
| Updated | 2026-11-30 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Reverse-reference coordinator persistence acceptance for compiler-cache maintainers. The fixture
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

### L7 P5 reverse-reference coordinator persistence

#### rebuilds an exact inverse for 3000 logical consumers and deduplicates replay

- Invert the declared forward manifests with an independent consumer-count oracle
   - Expected: rebuilt.shards.len() equals `1`
   - Expected: rebuilt.shards[0].sorted_edges.len() equals `3000`
   - Expected: oracle.keys().len() equals `3000`
   - Expected: actual.keys().len() equals `3000`
   - Expected: replay.shards.len() equals `1`
   - Expected: replay.shards[0].sorted_edges.len() equals `1`


<details>
<summary>Executable SSpec</summary>

Runnable source: 31 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Invert the declared forward manifests with an independent consumer-count oracle")
# This models 3000 distinct logical users in one serialized input; it
# does not claim concurrent execution or a concurrency stress test.
val producer = query("provider")
var forwards: [SemanticQueryReadManifestV1] = []
for index in 0..3000:
    val consumer = query("logical-consumer-{index}")
    forwards.push(manifest(consumer,
        [read(producer, consumer, "membership", digest("provider-state"), 0)]))
val rebuilt = rebuild_reverse_shards_from_forward_v1(forwards)
expect(rebuilt.accepted).to_be(true)
expect(rebuilt.shards.len()).to_equal(1)
expect(rebuilt.shards[0].sorted_edges.len()).to_equal(3000)
var oracle: Dict<text, bool> = {}
for forward in forwards:
    oracle[oracle_edge_identity("partition-a", producer, "membership",
        forward.consumer)] = true
expect(oracle.keys().len()).to_equal(3000)
var actual: Dict<text, bool> = {}
for edge in rebuilt.shards[0].sorted_edges:
    val identity = oracle_edge_identity(edge.partition_id, edge.producer,
        edge.facet, edge.consumer)
    expect(oracle.contains_key(identity)).to_be(true)
    actual[identity] = true
expect(actual.keys().len()).to_equal(3000)
for identity in oracle.keys():
    expect(actual.contains_key(identity)).to_be(true)
val replay = rebuild_reverse_shards_from_forward_v1([forwards[0], forwards[0]])
expect(replay.accepted).to_be(true)
expect(replay.shards.len()).to_equal(1)
expect(replay.shards[0].sorted_edges.len()).to_equal(1)
```

</details>

#### rejects conflicting consumers and incomplete manifests, and removes the last edge

- Require byte-identical replay and complete per-read coverage
   - Expected: conflict.shards.len() equals `0`
   - Expected: incomplete.shards.len() equals `0`
   - Expected: prior.shards.len() equals `1`
   - Expected: empty.shards.len() equals `0`
   - Expected: prior.shards[0].sorted_edges.len() equals `1`
   - Expected: prior.shards[0].sorted_edges[0].consumed_fingerprint equals `prior_fingerprint`


<details>
<summary>Executable SSpec</summary>

Runnable source: 28 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Require byte-identical replay and complete per-read coverage")
val producer = query("provider")
val consumer = query("consumer")
val first = manifest(consumer,
    [read(producer, consumer, "membership", digest("old"), 0)])
val conflicting = manifest(consumer,
    [read(producer, consumer, "membership", digest("different"), 0)])
val conflict = rebuild_reverse_shards_from_forward_v1([first, conflicting])
expect(conflict.accepted).to_be(false)
expect(conflict.shards.len()).to_equal(0)
var incomplete_read = read(producer, consumer, "membership", digest("old"), 0)
incomplete_read.completeness = SemanticCoverageV1.Conservative
val incomplete = rebuild_reverse_shards_from_forward_v1(
    [manifest(consumer, [incomplete_read])])
expect(incomplete.accepted).to_be(false)
expect(incomplete.shards.len()).to_equal(0)
val noncanonical = SemanticQueryReadManifestV1(schema: 2,
    consumer: consumer, ordered_reads: [])
expect(rebuild_reverse_shards_from_forward_v1([noncanonical]).accepted).to_be(false)
val prior = rebuild_reverse_shards_from_forward_v1([first])
expect(prior.accepted).to_be(true)
expect(prior.shards.len()).to_equal(1)
val prior_fingerprint = prior.shards[0].sorted_edges[0].consumed_fingerprint
val empty = rebuild_reverse_shards_from_forward_v1([manifest(consumer, [])])
expect(empty.accepted).to_be(true)
expect(empty.shards.len()).to_equal(0)
expect(prior.shards[0].sorted_edges.len()).to_equal(1)
expect(prior.shards[0].sorted_edges[0].consumed_fingerprint).to_equal(prior_fingerprint)
```

</details>

#### deduplicates read identities and groups uneven partition names canonically

- Sort full edge identities before flushing partition groups
   - Expected: same_edge.shards.len() equals `1`
   - Expected: same_edge.shards[0].sorted_edges.len() equals `1`
   - Expected: grouped.shards.map(_.partition_id) equals `["aa", "partition-long", "z"]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 29 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Sort full edge identities before flushing partition groups")
val producer = query("provider")
val consumer = query("consumer")
val repeated = manifest(consumer, [
    read(producer, consumer, "membership", digest("same"), 0),
    read(producer, consumer, "membership", digest("same"), 1)])
val same_edge = rebuild_reverse_shards_from_forward_v1([repeated])
expect(same_edge.accepted).to_be(true)
expect(same_edge.shards.len()).to_equal(1)
expect(same_edge.shards[0].sorted_edges.len()).to_equal(1)
val conflict_reads = [
    read(producer, consumer, "membership", digest("same"), 0),
    read(producer, consumer, "membership", digest("different"), 1)]
expect(rebuild_reverse_shards_from_forward_v1([manifest(consumer, conflict_reads)])
    .accepted).to_be(false)
var partition_manifests: [SemanticQueryReadManifestV1] = []
val partition_names = ["z", "aa", "partition-long"]
for index in 0..partition_names.len():
    val partition = partition_names[index]
    val current_consumer = query("partition-user-{index}")
    val partition_read = SemanticQueryReadV1(producer: producer,
        consumer: current_consumer, facet: "membership", ordinal: 0,
        consumed_fingerprint: digest("partition-state-{index}"),
        witness_digest: digest("partition-witness-{index}"), partition_id: partition,
        completeness: SemanticCoverageV1.Complete)
    partition_manifests.push(manifest(current_consumer, [partition_read]))
val grouped = rebuild_reverse_shards_from_forward_v1(partition_manifests)
expect(grouped.accepted).to_be(true)
expect(grouped.shards.map(_.partition_id)).to_equal(["aa", "partition-long", "z"])
```

</details>

#### unions old and new membership and retains an explicit zero-match witness

- Union old and new candidates before scheduling removed and added matches
   - Expected: union.len() equals `4`


<details>
<summary>Executable SSpec</summary>

Runnable source: 24 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Union old and new candidates before scheduling removed and added matches")
val owner = query("owner")
val old_only = query("old-only")
val shared = query("shared")
val new_only = query("new-only")
val transition = OldNewMembershipV1(owner: owner, dimension: "aspects",
    old_candidates: [shared, old_only], new_candidates: [new_only, shared],
    absence_witness_digest: digest("nonempty-domain"),
    coverage: SemanticCoverageV1.Complete)
val union = old_new_membership_union_v1(transition)
expect(union.len()).to_equal(4)
expect(union.map(_.stable_entity_id).contains("owner")).to_be(true)
expect(union.map(_.stable_entity_id).contains("old-only")).to_be(true)
expect(union.map(_.stable_entity_id).contains("shared")).to_be(true)
expect(union.map(_.stable_entity_id).contains("new-only")).to_be(true)

val zero_match = OldNewMembershipV1(owner: owner, dimension: "aspects",
    old_candidates: [old_only], new_candidates: [],
    absence_witness_digest: digest("zero-match-domain"),
    coverage: SemanticCoverageV1.Complete)
expect(old_new_membership_zero_match_witness_valid_v1(zero_match)).to_be(true)
var missing_witness = zero_match
missing_witness.absence_witness_digest = ""
expect(old_new_membership_zero_match_witness_valid_v1(missing_witness)).to_be(false)
```

</details>

#### persists a canonical shard through verified CAS and reads the typed shard back

- Persist and read a real reverse-reference shard through existing CAS owners
   - Expected: staged.shards.len() equals `1`
   - Expected: persisted.digest.len() equals `64`
   - Expected: shard equals `staged.shards[0]`
   - Expected: replaced.shards[0].sorted_edges.len() equals `1`
   - Expected: replaced.shards[0].sorted_edges[0].consumed_fingerprint equals `digest("new")`
   - Expected: file_delete(root + ".claim") is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 32 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Persist and read a real reverse-reference shard through existing CAS owners")
val root = rr_coordinator_owned_root("persist").unwrap()
val producer = query("producer")
val consumer = query("consumer")
val old_manifest = manifest(consumer,
    [read(producer, consumer, "membership", digest("old"), 0)])
val new_manifest = manifest(consumer,
    [read(producer, consumer, "membership", digest("new"), 0)])
val staged = seed_reverse_shards_v1(old_manifest)
expect(staged.accepted).to_be(true)
expect(staged.shards.len()).to_equal(1)

val persisted = persist_reverse_reference_shard_v1(root, staged.shards[0])
if not persisted.ok:
    fail(persisted.error)
    return
expect(persisted.ok).to_be(true)
expect(persisted.digest.len()).to_equal(64)
val loaded = read_reverse_reference_shard_v1(root, persisted.digest)
expect(loaded.ok).to_be(true)
expect(loaded.present).to_be(true)
match loaded.shard:
    case Some(shard):
        expect(shard).to_equal(staged.shards[0])
    case None: fail("verified CAS omitted the persisted RR shard")

val replaced = stage_reverse_shards_v1(staged.shards, Some(old_manifest), new_manifest, true)
expect(replaced.accepted).to_be(true)
expect(replaced.shards[0].sorted_edges.len()).to_equal(1)
expect(replaced.shards[0].sorted_edges[0].consumed_fingerprint).to_equal(digest("new"))
dir_remove_all(root)
expect(file_delete(root + ".claim")).to_equal(true)
```

</details>

#### preserves old admitted edges when reevaluation fails

- Retain the old RR shard until reevaluation and publication both succeed
   - Expected: failed.rejection_reason equals `reevaluation_failed`
   - Expected: failed.shards equals `old_stage.shards`
   - Expected: failed.shards[0].sorted_edges.len() equals `1`


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Retain the old RR shard until reevaluation and publication both succeed")
val producer = query("producer")
val consumer = query("consumer")
val old_manifest = manifest(consumer,
    [read(producer, consumer, "membership", digest("old"), 0)])
val new_manifest = manifest(consumer, [])
val old_stage = seed_reverse_shards_v1(old_manifest)
expect(old_stage.accepted).to_be(true)
val failed = stage_reverse_shards_v1(old_stage.shards, Some(old_manifest),
    new_manifest, false)
expect(failed.accepted).to_be(false)
expect(failed.rejection_reason).to_equal("reevaluation_failed")
expect(failed.shards).to_equal(old_stage.shards)
expect(failed.shards[0].sorted_edges.len()).to_equal(1)
```

</details>

#### routes only mutations and rejects nil history even for a zero-edge consumer [importance=critical; importance_weight=3]

- Require complete old history for every post-genesis RR mutation
   - Expected: missing.rejection_reason equals `rr_old_history_missing`
   - Expected: missing.shards equals `admitted.shards`
   - Expected: missing.shards[0].sorted_edges.len() equals `1`
   - Expected: missing.shards[0].sorted_edges[0].producer equals `old_producer`
   - Expected: fresh.rejection_reason equals `rr_old_history_missing`
   - Expected: fresh.shards equals `admitted.shards`
   - Expected: missing_empty.rejection_reason equals `rr_old_history_missing`
   - Expected: missing_empty.shards equals `admitted.shards`
   - Expected: authenticated_empty.shards[0].sorted_edges.len() equals `2`


<details>
<summary>Executable SSpec</summary>

Runnable source: 41 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Require complete old history for every post-genesis RR mutation")
val old_producer = query("producer-old-history")
val new_producer = query("producer-new-history")
val consumer = query("consumer-with-history")
val old_manifest = manifest(consumer,
    [read(old_producer, consumer, "membership", digest("old-history"), 0)])
val admitted = seed_reverse_shards_v1(old_manifest)
expect(admitted.accepted).to_be(true)

val replacement = manifest(consumer,
    [read(new_producer, consumer, "membership", digest("new-history"), 0)])
val missing = stage_reverse_shards_v1(admitted.shards, nil,
    replacement, true)
expect(missing.accepted).to_be(false)
expect(missing.rejection_reason).to_equal("rr_old_history_missing")
expect(missing.shards).to_equal(admitted.shards)
expect(missing.shards[0].sorted_edges.len()).to_equal(1)
expect(missing.shards[0].sorted_edges[0].producer).to_equal(old_producer)

val fresh_consumer = query("consumer-without-history")
val fresh = stage_reverse_shards_v1(admitted.shards, nil,
    manifest(fresh_consumer, [read(new_producer, fresh_consumer,
        "membership", digest("fresh-history"), 0)]), true)
expect(fresh.accepted).to_be(false)
expect(fresh.rejection_reason).to_equal("rr_old_history_missing")
expect(fresh.shards).to_equal(admitted.shards)

val zero_edge_consumer = query("consumer-with-complete-empty-history")
val empty_history = manifest(zero_edge_consumer, [])
val first_edge = manifest(zero_edge_consumer,
    [read(new_producer, zero_edge_consumer, "membership",
        digest("first-history"), 0)])
val missing_empty = stage_reverse_shards_v1(admitted.shards, nil,
    first_edge, true)
expect(missing_empty.accepted).to_be(false)
expect(missing_empty.rejection_reason).to_equal("rr_old_history_missing")
expect(missing_empty.shards).to_equal(admitted.shards)
val authenticated_empty = stage_reverse_shards_v1(admitted.shards,
    Some(empty_history), first_edge, true)
expect(authenticated_empty.accepted).to_be(true)
expect(authenticated_empty.shards[0].sorted_edges.len()).to_equal(2)
```

</details>

#### preserves a nonempty admitted shard after a partially staged stale removal

- Discard all in-memory mutations when a later removal is stale
   - Expected: stale.rejection_reason equals `rr_manifest_incomplete`
   - Expected: stale.shards equals `admitted.shards`
   - Expected: stale.shards[0].sorted_edges.len() equals `1`
   - Expected: incomplete.rejection_reason equals `rr_manifest_incomplete`
   - Expected: incomplete.shards equals `admitted.shards`


<details>
<summary>Executable SSpec</summary>

Runnable source: 23 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Discard all in-memory mutations when a later removal is stale")
val producer = query("producer-stale")
val consumer = query("consumer-stale")
val old_manifest = manifest(consumer,
    [read(producer, consumer, "membership", digest("old-stale"), 0)])
val empty_manifest = manifest(consumer, [])
val admitted = seed_reverse_shards_v1(old_manifest)
expect(admitted.accepted).to_be(true)
var mismatched_old = old_manifest
mismatched_old.consumer = query("other-consumer")
val stale = stage_reverse_shards_v1(admitted.shards, Some(mismatched_old),
    empty_manifest, true)
expect(stale.accepted).to_be(false)
expect(stale.rejection_reason).to_equal("rr_manifest_incomplete")
expect(stale.shards).to_equal(admitted.shards)
expect(stale.shards[0].sorted_edges.len()).to_equal(1)
var incomplete_old = old_manifest
incomplete_old.schema = 0
val incomplete = stage_reverse_shards_v1(admitted.shards, Some(incomplete_old),
    empty_manifest, true)
expect(incomplete.accepted).to_be(false)
expect(incomplete.rejection_reason).to_equal("rr_manifest_incomplete")
expect(incomplete.shards).to_equal(admitted.shards)
```

</details>

#### preflights aggregate raw bounds before canonical edge validation

- Keep oversized RR collections from reaching canonical identity construction


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Keep oversized RR collections from reaching canonical identity construction")
val source = file_read(
    "src/compiler/80.driver/cache/reference/reverse_reference_coordinator_v1.spl")
val delta_stage = source.substring(source.index_of("fn _stage_reverse_shards_delta_v1"),
    source.index_of("pub fn stage_reverse_shards_v1"))
expect(delta_stage.index_of("_reverse_stage_preflight_v1(prior, delta)") <
    delta_stage.index_of("_shards_valid_unique_v1(prior)")).to_be(true)
val membership = source.substring(source.index_of("fn _membership_scheduler_preflight_v1"),
    source.index_of("pub fn old_new_membership_union_v1"))
expect(membership.index_of("value.old_candidates.len() >") <
    membership.index_of("_query_list_valid_unique_v1")).to_be(true)
```

</details>

#### reports an absent digest as a typed cache miss

- Keep a missing RR object distinct from a corrupt or rejected read
   - Expected: file_delete(root + ".claim") is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Keep a missing RR object distinct from a corrupt or rejected read")
val root = rr_coordinator_owned_root("miss").unwrap()
val loaded = read_reverse_reference_shard_v1(root, digest("not-persisted"))
expect(loaded.ok).to_be(true)
expect(loaded.present).to_be(false)
expect(loaded.shard).to_be_nil()
dir_remove_all(root)
expect(file_delete(root + ".claim")).to_equal(true)
```

</details>

#### rejects a corrupt persisted RR object through the verified CAS owner

- Treat a changed canonical object as corruption, not a typed cache miss
   - Expected: loaded.error equals `rr_shard_read_rejected`
   - Expected: file_delete(root + ".claim") is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 21 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Treat a changed canonical object as corruption, not a typed cache miss")
val root = rr_coordinator_owned_root("corrupt").unwrap()
val producer = query("producer-corrupt")
val consumer = query("consumer-corrupt")
val staged = seed_reverse_shards_v1(manifest(consumer,
    [read(producer, consumer, "membership", digest("corrupt"), 0)]))
expect(staged.accepted).to_be(true)
val persisted = persist_reverse_reference_shard_v1(root, staged.shards[0])
if not persisted.ok:
    fail(persisted.error)
    return
expect(persisted.ok).to_be(true)
val path = verified_cas_object_path_v1(root, "reverse_reference_shard",
    persisted.digest).unwrap()
expect(file_write(path, "00")).to_be(true)
val loaded = read_reverse_reference_shard_v1(root, persisted.digest)
expect(loaded.ok).to_be(false)
expect(loaded.present).to_be(false)
expect(loaded.error).to_equal("rr_shard_read_rejected")
dir_remove_all(root)
expect(file_delete(root + ".claim")).to_equal(true)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 11 |
| Active scenarios | 11 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-CSM-016`
- `REQ-CSM-017`
- `REQ-CSM-023`
- `REQ-CSM-024`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `1457ab54a49c4f44c2c3e2e87ba57a50a579e676b5998f9958867dc9a09bd7c6`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `1457ab54a49c4f44c2c3e2e87ba57a50a579e676b5998f9958867dc9a09bd7c6`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `1457ab54a49c4f44c2c3e2e87ba57a50a579e676b5998f9958867dc9a09bd7c6`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **78/100**; effective score: **49/100**; blockers: **1**.

SSpec documentization score: 49/100
source: 02_integration/compiler/cache/reverse_reference_coordinator_p5_spec.spl
mirror: doc/06_spec/02_integration/compiler/cache/reverse_reference_coordinator_p5_spec.md (current)
findings: 9 blockers: 1
  narrative=100 structure=100 oracle=70
  traceability=60 evidence=70 coverage=100 maintainability=45
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
  raw=78; blocker cap makes effective=49
02_integration/compiler/cache/reverse_reference_coordinator_p5_spec.spl:1:1: advice SSDOC-MNT-001 [maintainability] (-15): multiple scenarios form a flat, unfolded presentation
  why: Long flat dumps obscure the primary workflow.
  improve: Group secondary detail and keep the primary workflow visible.
02_integration/compiler/cache/reverse_reference_coordinator_p5_spec.spl:1:1: advice SSDOC-MNT-007 [maintainability] (-10): research, plan, architecture, or design metadata links are incomplete
  why: Reviewers need selected lifecycle evidence, not inferred project state.
  improve: Link the selected lifecycle artifacts or configure a reasoned scope suppression.
02_integration/compiler/cache/reverse_reference_coordinator_p5_spec.spl:1:1: advice SSDOC-ORA-003 [oracle] (-30): 21 unexplained numeric expected value(s)
  why: Reviewers need to know why a magic expected value is authoritative.
  improve: Name the authoritative expected value or add a '# oracle:' explanation.
02_integration/compiler/cache/reverse_reference_coordinator_p5_spec.spl:1:1: blocker SSDOC-TRC-003 [traceability] (-40): 4 declared requirement(s) have no scenario binding
  why: A requirement list without scenario evidence is inventory, not traceability.
  improve: Bind the stable requirement ID inside its executable scenario or explicit blocked case.
02_integration/compiler/cache/reverse_reference_coordinator_p5_spec.spl:88:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'rebuilds an exact inverse for 3000 logical consumers and deduplicates replay' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
02_integration/compiler/cache/reverse_reference_coordinator_p5_spec.spl:121:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'rejects conflicting consumers and incomplete manifests, and removes the last edge' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
02_integration/compiler/cache/reverse_reference_coordinator_p5_spec.spl:151:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'deduplicates read identities and groups uneven partition names canonically' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
doc/06_spec/02_integration/compiler/cache/reverse_reference_coordinator_p5_spec.md:1:1: advice SSDOC-MNT-005 [maintainability] (-10): generated manual lacks verification or troubleshooting guidance
  why: Operators need recovery and evidence interpretation guidance.
  improve: Author verification and recovery facts in SSpec and regenerate.
doc/06_spec/02_integration/compiler/cache/reverse_reference_coordinator_p5_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions, evidence, recovery/troubleshooting
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
