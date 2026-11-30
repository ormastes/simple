# SCV Build Change Feed v1 Specification

> `ScvBuildChangeFeedV1` publishes bounded, single-owner snapshot transitions over canonically frozen `BuildFrozenSnapshotV1` universes. Each published event is content-addressed by its before/after snapshot IDs and cursors (`scv_build_feed_event_id_v1`), ensuring that even after bounded retention expires an event, no cursor or event ID is ever reused or misclassified as an unchanged no-op.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 2 | 2 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# SCV Build Change Feed v1 Specification

`ScvBuildChangeFeedV1` publishes bounded, single-owner snapshot transitions over canonically frozen `BuildFrozenSnapshotV1` universes. Each published event is content-addressed by its before/after snapshot IDs and cursors (`scv_build_feed_event_id_v1`), ensuring that even after bounded retention expires an event, no cursor or event ID is ever reused or misclassified as an unchanged no-op.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Requirements | doc/02_requirements/feature/scv_full_phase2_2026-10-27.md |
| Plan | doc/03_plan/app/tools/simple_scv_compiler_tldr_build_cache_implementation_plan_2026-10-27.md |
| Design | doc/05_design/scv_full_phase2_2026-10-27.md |
| Research | doc/01_research/local/scv_full_phase2_2026-10-27.md |
| Source | `test/03_system/app/buildrunner/feature/scv_build_change_feed_v1_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

`ScvBuildChangeFeedV1` publishes bounded, single-owner snapshot transitions over
canonically frozen `BuildFrozenSnapshotV1` universes. Each published event is
content-addressed by its before/after snapshot IDs and cursors
(`scv_build_feed_event_id_v1`), ensuring that even after bounded retention
expires an event, no cursor or event ID is ever reused or misclassified as an
unchanged no-op.

Subscribers track progress through explicit cursors (`ScvBuildCursorV1`). When
a slow subscriber falls behind the retained history floor, polling returns
`StaleCursor` rather than an empty diff; only an explicit resynchronization to
the current snapshot (`scv_build_feed_acknowledge_v1`) restores `CompleteDelta`
delivery. Foreign epochs and future sequences fail closed with `UnknownCursor`.

## Examples

```simple
val initial = scv_build_snapshot_freeze_v1(universe, [], ScvBuildCursorV1("system-feed", 0)).unwrap()
var feed = scv_build_feed_subscribe_v1(scv_build_feed_new_v1(initial, 1).unwrap(), "build", initial.cursor).unwrap()
val next = scv_build_snapshot_freeze_v1(universe, [entry], ScvBuildCursorV1("system-feed", 1)).unwrap()
feed = scv_build_feed_publish_v1(feed, initial.snapshot_id, scv_build_feed_event_id_v1(initial, next), next).unwrap()
val delta = scv_build_feed_poll_subscription_v1(feed, "build")
```

- `scv_build_feed_new_v1(initial, retention)` validates retention bounds (`1..65536`)
  and canonical snapshot integrity before accepting subscribers.
- `scv_build_feed_publish_v1(feed, expected_root, event_id, after)` enforces
  expected-root CAS, sequential cursor advancement, and canonical event IDs.
- `scv_build_feed_poll_subscription_v1(feed, subscriber)` emits `CompleteDelta`
  only when every intervening snapshot transition remains inside retention.
- `scv_build_feed_acknowledge_v1(feed, subscriber, cursor)` resynchronizes a
  stale subscriber directly to an authoritative current snapshot.

## Recovery and troubleshooting

- If `scv_build_feed_poll_subscription_v1` returns `StaleCursor`, read the latest
  frozen snapshot from `feed.current`, rebuild affected downstream inputs from
  that authoritative snapshot, and acknowledge `feed.current.cursor`.
- If `scv_build_feed_poll_v1` returns `UnknownCursor`, verify that the caller's
  cursor epoch matches the active capture epoch and sequence is within bounds.
- If `scv_build_feed_publish_v1` rejects a transition, confirm the expected root
  matches `feed.current.snapshot_id` and `after.cursor.sequence` advances by 1.
- Persisting captured snapshot feeds under a clean temp directory allows replay
  auditing of emitted delta fields without mutating frozen input bytes.

## Scenarios

### SCV publishes complete changes to a bounded build subscriber

#### retains exact frozen pairs and expires a slow reader explicitly

- Freeze an initial managed source universe and persist the staged source payload on disk
   - Text capture: after_step
   - Evidence: text output verified by 2 expected checks
   - Expected: file_write_bytes(src_path, src_bytes) is true
   - Expected: compare_evidence(file_ev, file_oracle).status equals `EvidenceStatus.passed`
- Publish a newly created file through a validated expected-root transition
   - Text capture: after_step
- Verify the subscriber receives CompleteDelta and negative membership invalidation via closed oracle
   - Text capture: after_step
   - Evidence: text output verified by 7 expected checks
   - Expected: delta.status equals `CompleteDelta`
   - Expected: delta.from_snapshot_id equals `initial.snapshot_id`
   - Expected: delta.to_snapshot_id equals `added.snapshot_id`
   - Expected: delta.membership_changed is true
   - Expected: delta.changes[0].path equals `src/new.spl`
   - Expected: delta.changes[0].after!.bytes equals `[1, 2, 3]`
   - Expected: compare_evidence(delta_ev, delta_oracle).status equals `EvidenceStatus.passed`
- Publish a removal past the retention bound and verify StaleCursor and explicit resync
   - Text capture: after_step
   - Evidence: text output verified by 7 expected checks
   - Expected: stale_poll.status equals `StaleCursor`
   - Expected: current.status equals `CompleteDelta`
   - Expected: current.from_snapshot_id equals `removed.snapshot_id`
   - Expected: current.changes.len() equals `0`
   - Expected: foreign_poll.status equals `UnknownCursor`
   - Expected: compare_evidence(expiry_ev, expiry_oracle).status equals `EvidenceStatus.passed`
   - Expected: dir_remove_all(root) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 97 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req SCV-CACHE-05
# @req SCV-CACHE-06
# @req SCV-CACHE-09
step("Freeze an initial managed source universe and persist the staged source payload on disk")
val root = feed_fixture_root_v1()
val src_bytes: [u8] = [1u8, 2u8, 3u8]
val src_path = root + "/new.spl"
expect(file_write_bytes(src_path, src_bytes)).to_equal(true)
val file_cap = capture_file(src_path)
val file_ev = file_capture_to_evidence(file_cap, "scv.feed.source")
val file_oracle = oracle_spec(
    "scv.feed.source",
    [
        check_exact("scv.feed.source.path", src_path),
        check_exact("scv.feed.source.exists", "true"),
        check_exact("scv.feed.source.size_bytes", "3"),
        check_exact("scv.feed.source.sha256", sha256_u8_hex(src_bytes))
    ]
)
expect(compare_evidence(file_ev, file_oracle).status).to_equal(EvidenceStatus.passed)

val digest = sha256_text("system-feed-producer")
val universe = BuildInputUniverseV1("managed-build-inputs-v1", scv_build_path_policy_digest_v1(),
    ["src"], digest, digest, digest, digest, digest, [])
val initial = scv_build_snapshot_freeze_v1(universe, [], ScvBuildCursorV1("system-feed", 0)).unwrap()
var feed = scv_build_feed_subscribe_v1(scv_build_feed_new_v1(initial, 1).unwrap(), "build", initial.cursor).unwrap()

step("Publish a newly created file through a validated expected-root transition")
val entry = BuildInputEntryV1("src/new.spl", "regular", 420, src_bytes, "worktree", digest)
val added = scv_build_snapshot_freeze_v1(universe, [entry], ScvBuildCursorV1("system-feed", 1)).unwrap()
feed = scv_build_feed_publish_v1(feed, initial.snapshot_id, scv_build_feed_event_id_v1(initial, added), added).unwrap()

step("Verify the subscriber receives CompleteDelta and negative membership invalidation via closed oracle")
val delta = scv_build_feed_poll_subscription_v1(feed, "build")
expect(delta.status).to_equal("CompleteDelta")
expect(delta.from_snapshot_id).to_equal(initial.snapshot_id)
expect(delta.to_snapshot_id).to_equal(added.snapshot_id)
expect(delta.membership_changed).to_equal(true)
expect(delta.changes[0].path).to_equal("src/new.spl")
expect(delta.changes[0].after!.bytes).to_equal([1, 2, 3])
val delta_raw = "FEED-DELTA SCV/1.0\r\n" +
    "Status: {delta.status}\r\n" +
    "Membership-Changed: {delta.membership_changed}\r\n" +
    "From-Seq: {delta.from_cursor.sequence}\r\n" +
    "To-Seq: {delta.to_cursor.sequence}\r\n" +
    "\r\n" +
    "path={delta.changes[0].path}\r\n"
val delta_trace = protocol_trace("scv-feed", "feed-1",
    [protocol_frame(0, ProtocolDirection.server_to_client, "feed-1", "d-1", delta_raw, "scv.feed.delta/1")])
val delta_ev = trace_to_evidence(delta_trace, "scv.feed.delta/1")
val delta_oracle = oracle_spec(
    "scv.feed.delta/1",
    [
        check_exact("response.start_line", "FEED-DELTA SCV/1.0"),
        check_exact("response.headers.status", "CompleteDelta"),
        check_exact("response.headers.membership-changed", "true"),
        check_exact("response.headers.from-seq", "0"),
        check_exact("response.headers.to-seq", "1"),
        check_exact("response.body.lines", "path=src/new.spl")
    ]
)
expect(compare_evidence(delta_ev, delta_oracle).status).to_equal(EvidenceStatus.passed)

step("Publish a removal past the retention bound and verify StaleCursor and explicit resync")
val removed = scv_build_snapshot_freeze_v1(universe, [], ScvBuildCursorV1("system-feed", 2)).unwrap()
feed = scv_build_feed_publish_v1(feed, added.snapshot_id, scv_build_feed_event_id_v1(added, removed), removed).unwrap()
val stale_poll = scv_build_feed_poll_subscription_v1(feed, "build")
expect(stale_poll.status).to_equal("StaleCursor")
feed = scv_build_feed_acknowledge_v1(feed, "build", removed.cursor).unwrap()
val current = scv_build_feed_poll_subscription_v1(feed, "build")
expect(current.status).to_equal("CompleteDelta")
expect(current.from_snapshot_id).to_equal(removed.snapshot_id)
expect(current.changes.len()).to_equal(0)
val foreign_poll = scv_build_feed_poll_v1(feed, ScvBuildCursorV1("foreign", 2))
expect(foreign_poll.status).to_equal("UnknownCursor")

val expiry_raw = "FEED-EXPIRY SCV/1.0\r\n" +
    "Stale-Status: {stale_poll.status}\r\n" +
    "Resync-Status: {current.status}\r\n" +
    "Foreign-Status: {foreign_poll.status}\r\n" +
    "\r\n" +
    "resync_seq={current.to_cursor.sequence}\r\n"
val expiry_trace = protocol_trace("scv-feed", "feed-2",
    [protocol_frame(0, ProtocolDirection.server_to_client, "feed-2", "d-2", expiry_raw, "scv.feed.expiry/1")])
val expiry_ev = trace_to_evidence(expiry_trace, "scv.feed.expiry/1")
val expiry_oracle = oracle_spec(
    "scv.feed.expiry/1",
    [
        check_exact("response.start_line", "FEED-EXPIRY SCV/1.0"),
        check_exact("response.headers.stale-status", "StaleCursor"),
        check_exact("response.headers.resync-status", "CompleteDelta"),
        check_exact("response.headers.foreign-status", "UnknownCursor"),
        check_exact("response.body.lines", "resync_seq=2")
    ]
)
expect(compare_evidence(expiry_ev, expiry_oracle).status).to_equal(EvidenceStatus.passed)
expect(dir_remove_all(root)).to_equal(true)
```

</details>

#### rejects stale expected roots, duplicate event IDs, and out-of-order cursor sequences

- Create an initial change feed at sequence 0
   - Text capture: after_step
- Reject wrong expected root, forged event ID, and skipped cursor sequence
   - Text capture: after_step
- Verify all three refusals fail closed via closed typed-evidence oracle
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: compare_evidence(ev, spec).status equals `EvidenceStatus.passed`


<details>
<summary>Executable SSpec</summary>

Runnable source: 37 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req SCV-CACHE-06
step("Create an initial change feed at sequence 0")
val digest = sha256_text("system-feed-producer")
val universe = BuildInputUniverseV1("managed-build-inputs-v1", scv_build_path_policy_digest_v1(),
    ["src"], digest, digest, digest, digest, digest, [])
val initial = scv_build_snapshot_freeze_v1(universe, [], ScvBuildCursorV1("system-feed", 0)).unwrap()
val feed = scv_build_feed_new_v1(initial, 2).unwrap()

step("Reject wrong expected root, forged event ID, and skipped cursor sequence")
val next = scv_build_snapshot_freeze_v1(universe, [BuildInputEntryV1("src/a.spl", "regular", 420, [97u8], "worktree", digest)], ScvBuildCursorV1("system-feed", 1)).unwrap()
val valid_event_id = scv_build_feed_event_id_v1(initial, next)
val wrong_root = scv_build_feed_publish_v1(feed, sha256_text("wrong-root"), valid_event_id, next)
val wrong_event = scv_build_feed_publish_v1(feed, initial.snapshot_id, "sha256_" + sha256_text("forged"), next)
val gap_snap = scv_build_snapshot_freeze_v1(universe, [], ScvBuildCursorV1("system-feed", 3)).unwrap()
val gap_res = scv_build_feed_publish_v1(feed, initial.snapshot_id, scv_build_feed_event_id_v1(initial, gap_snap), gap_snap)

step("Verify all three refusals fail closed via closed typed-evidence oracle")
val refusal_raw = "FEED-REFUSE SCV/1.0\r\n" +
    "Wrong-Root-Err: {wrong_root.is_err()}\r\n" +
    "Wrong-Event-Err: {wrong_event.is_err()}\r\n" +
    "Gap-Seq-Err: {gap_res.is_err()}\r\n" +
    "\r\n" +
    "current_seq={feed.current.cursor.sequence}\r\n"
val trace = protocol_trace("scv-feed", "feed-refuse",
    [protocol_frame(0, ProtocolDirection.server_to_client, "feed-refuse", "r-1", refusal_raw, "scv.feed.refuse/1")])
val ev = trace_to_evidence(trace, "scv.feed.refuse/1")
val spec = oracle_spec(
    "scv.feed.refuse/1",
    [
        check_exact("response.start_line", "FEED-REFUSE SCV/1.0"),
        check_exact("response.headers.wrong-root-err", "true"),
        check_exact("response.headers.wrong-event-err", "true"),
        check_exact("response.headers.gap-seq-err", "true"),
        check_exact("response.body.lines", "current_seq=0")
    ]
)
expect(compare_evidence(ev, spec).status).to_equal(EvidenceStatus.passed)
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


## Related Documentation

- **Requirements:** `doc/02_requirements/feature/scv_full_phase2_2026-10-27.md`
- **Plan:** `doc/03_plan/app/tools/simple_scv_compiler_tldr_build_cache_implementation_plan_2026-10-27.md`
- **Design:** `doc/05_design/scv_full_phase2_2026-10-27.md`
- **Research:** `doc/01_research/local/scv_full_phase2_2026-10-27.md`


</details>
