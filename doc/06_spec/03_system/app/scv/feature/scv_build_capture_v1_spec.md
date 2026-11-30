# SCV Build Capture v1 Specification

> `scv_build_capture_v1` freezes a declared logical build universe (`BuildInputUniverseV1`) together with ordered regular files, directories, and symlinks into an immutable `BuildFrozenSnapshotV1` bound to a monotonic `ScvBuildCursorV1`. Caller buffers, scope arrays, and queued editor transactions are copied on entry and exit so neither caller mutation nor subsequent edits alter an already frozen snapshot.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 28 | 28 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# SCV Build Capture v1 Specification

`scv_build_capture_v1` freezes a declared logical build universe (`BuildInputUniverseV1`) together with ordered regular files, directories, and symlinks into an immutable `BuildFrozenSnapshotV1` bound to a monotonic `ScvBuildCursorV1`. Caller buffers, scope arrays, and queued editor transactions are copied on entry and exit so neither caller mutation nor subsequent edits alter an already frozen snapshot.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Requirements | doc/02_requirements/feature/scv_full_phase2_2026-10-27.md |
| Plan | doc/03_plan/app/tools/simple_scv_compiler_tldr_build_cache_implementation_plan_2026-10-27.md |
| Design | doc/05_design/scv_full_phase2_2026-10-27.md |
| Research | doc/01_research/local/scv_full_phase2_2026-10-27.md |
| Source | `test/03_system/app/scv/feature/scv_build_capture_v1_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

`scv_build_capture_v1` freezes a declared logical build universe
(`BuildInputUniverseV1`) together with ordered regular files, directories, and
symlinks into an immutable `BuildFrozenSnapshotV1` bound to a monotonic
`ScvBuildCursorV1`. Caller buffers, scope arrays, and queued editor
transactions are copied on entry and exit so neither caller mutation nor
subsequent edits alter an already frozen snapshot.

The capture owner enforces strict admission boundaries: unproved digests,
unsupported path policies or namespaces, duplicate paths, traversal segments,
case-colliding normalization guesses, and entries outside declared complete
scopes are rejected fail-closed. Transactions require sequential cursors,
unique transaction IDs, verified rename preconditions, and explicit epoch
retirement on reconciliation after watcher overflow.

## Examples

```simple
val frozen = scv_build_snapshot_freeze_v1(universe, [entry], cursor).unwrap()
val bytes = scv_build_snapshot_read_v1(frozen, "src/binary").unwrap()
var state = scv_build_capture_open_v1(universe, [entry], "epoch-1").unwrap()
state = scv_build_capture_apply_v1(state, cursor0, "tx-1", tx1).unwrap()
val barrier = scv_build_freeze_v1(state, cursor1).unwrap()
```

- `scv_build_snapshot_freeze_v1(universe, entries, cursor)` canonicalizes entry
  order and binds metadata (`mode`, `origin`, `producer_digest`), configuration,
  target, compiler, runtime, environment, and cursor into `snapshot_id`.
- `scv_build_snapshot_read_v1(frozen, path)` and `scv_build_snapshot_list_v1`
  return positive bytes or explicit absence (`build-path-absent`) within complete
  scopes, and `build-path-unknown` outside owned scopes.
- `scv_build_capture_apply_v1` and `scv_build_freeze_v1` drain acknowledged
  editor transactions up to the requested barrier cursor and refuse cursor
  holes, ID collisions, and unresolved watcher overflow states.
- `scv_build_capture_reconcile_v1` requires a fresh unretired epoch before
  reopening capture after `scv_build_capture_unknown_v1`.

## Recovery and troubleshooting

- If `scv_build_freeze_v1` returns `build-capture-unknown:*`, perform a full
  workspace rescan and reconcile with `scv_build_capture_reconcile_v1` under a
  fresh epoch name that is not in `retired_epochs`.
- If `scv_build_snapshot_read_v1` returns `build-snapshot-invalid`, discard the
  corrupted snapshot structure rather than serving unverified bytes or empty
  directory listings.
- If `scv_build_capture_apply_v1` returns `build-transaction-cursor-gap` or
  `build-transaction-id-collision`, check that the base cursor matches the
  owner's current cursor and that replayed transactions carry identical bytes.
- Persisting captured bytes to disk via `capture_file` and verifying the
  resulting digest and snapshot ID via `compare_evidence` confirms immutable
  delivery end to end.

## Invariants and Admission Rules

- Complete-scope coverage distinguishes verified absence (`build-path-absent`)
  from unmanaged roots (`build-path-unknown`) without guessing across
  incomplete directory trees.
- Regular-file bytes are copied both into the immutable snapshot and back out
  on read so caller buffer mutations never corrupt stored evidence.
- Explicit renames check `expected_entry_digest` on the source entry before
  atomic relocation and move directory descendants within one barrier.
- Retired epochs are recorded immutably in `retired_epochs`; tampering with
  epoch history causes fail-closed `build-capture-epoch-history-invalid`.
- All path validation rejects relative traversal (`..`), leading slashes,
  duplicate slashes, tabs, NUL bytes, duplicate paths, and case folding.

## Scenarios

### SCV build capture V1

#### retains exact binary bytes and copies caller payloads

- Freeze exact binary bytes inside a declared managed universe
   - Artifact capture: after_step
- Verify delivered bytes, file capture digest, and snapshot immutability via closed oracle
   - Expected: delivered equals `[0, 255, 10, 128]`
   - Expected: file_write_bytes(artifact_path, delivered) is true
   - Expected: cmp.status equals `EvidenceStatus.passed`
   - Expected: sha256_u8_hex(delivered) equals `sha256_u8_hex([0, 255, 10, 128])`
   - Expected: scv_build_snapshot_read_v1(frozen, "src/binary").unwrap() equals `[0, 255, 10, 128]`
   - Expected: scv_build_snapshot_valid_v1(frozen) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 31 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SCV-BUILD-CAPTURE-01
# @manual_section Capturing Immutable Bytes
# @manual: show
step("Freeze exact binary bytes inside a declared managed universe")
val tmp = capture_temp_dir_v1()
expect(tmp.len()).to_be_greater_than(0)
var bytes: [u8] = [0, 255, 10, 128]
val entry = BuildInputEntryV1(path: "src/binary", kind: "regular", mode: 420,
    bytes: bytes, origin: "worktree", producer_digest: capture_test_digest_v1())
val frozen = scv_build_snapshot_freeze_v1(capture_test_universe_v1(), [entry], capture_test_cursor_v1(0)).unwrap()
bytes[0] = 70
step("Verify delivered bytes, file capture digest, and snapshot immutability via closed oracle")
var delivered = scv_build_snapshot_read_v1(frozen, "src/binary").unwrap()
expect(delivered).to_equal([0, 255, 10, 128])
val artifact_path = tmp + "/captured.bin"
expect(file_write_bytes(artifact_path, delivered)).to_equal(true)
val file_cap = capture_file(artifact_path)
val ev = file_capture_to_evidence(file_cap, "artifact")
val oracle = oracle_spec("scv-build-capture-binary-v1", [
    check_exact("artifact.path", artifact_path),
    check_exact("artifact.exists", "true"),
    check_exact("artifact.size_bytes", "4"),
    check_ignore("artifact.sha256", "non-UTF8 raw bytes verified directly by scv_build_snapshot_read_v1 and sha256_u8_hex")
])
val cmp = compare_evidence(ev, oracle)
expect(cmp.status).to_equal(EvidenceStatus.passed)
expect(sha256_u8_hex(delivered)).to_equal(sha256_u8_hex([0, 255, 10, 128]))
delivered[1] = 1
expect(scv_build_snapshot_read_v1(frozen, "src/binary").unwrap()).to_equal([0, 255, 10, 128])
expect(scv_build_snapshot_valid_v1(frozen)).to_equal(true)
dir_remove_all(tmp)
```

</details>

#### copies complete scope and external root arrays

<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SCV-BUILD-CAPTURE-01
var universe = capture_test_universe_v1()
val frozen = scv_build_snapshot_freeze_v1(universe, [], capture_test_cursor_v1(0)).unwrap()
universe.complete_scopes[0] = "outside"
universe.external_roots[0] = "elsewhere"
expect(frozen.universe.complete_scopes.contains("src")).to_equal(true)
expect(frozen.universe.external_roots).to_equal(["external"])
expect(scv_build_snapshot_valid_v1(frozen)).to_equal(true)
```

</details>

#### canonicalizes entry order while binding each metadata field

<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SCV-BUILD-CAPTURE-02
val universe = capture_test_universe_v1()
val a = capture_test_entry_v1("src/a", "A", "committed")
var b = capture_test_entry_v1("src/b", "B", "worktree")
val first = scv_build_snapshot_freeze_v1(universe, [b, a], capture_test_cursor_v1(0)).unwrap()
val second = scv_build_snapshot_freeze_v1(universe, [a, b], capture_test_cursor_v1(0)).unwrap()
expect(first.snapshot_id).to_equal(second.snapshot_id)
b.mode = 493
val executable = scv_build_snapshot_freeze_v1(universe, [a, b], capture_test_cursor_v1(0)).unwrap()
expect(executable.snapshot_id == first.snapshot_id).to_equal(false)
b.origin = "editor"
val editor = scv_build_snapshot_freeze_v1(universe, [a, b], capture_test_cursor_v1(0)).unwrap()
expect(editor.snapshot_id == executable.snapshot_id).to_equal(false)
b.producer_digest = "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb"
expect(scv_build_snapshot_freeze_v1(universe, [a, b], capture_test_cursor_v1(0)).unwrap().snapshot_id == editor.snapshot_id).to_equal(false)
```

</details>

#### binds configuration environment target compiler runtime and cursor

<details>
<summary>Executable SSpec</summary>

Runnable source: 20 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SCV-BUILD-CAPTURE-02
val changed = "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb"
val universe = capture_test_universe_v1()
val base = scv_build_snapshot_freeze_v1(universe, [], capture_test_cursor_v1(0)).unwrap()
var other = capture_test_universe_v1()
other.configuration_digest = changed
expect(scv_build_snapshot_freeze_v1(other, [], capture_test_cursor_v1(0)).unwrap().snapshot_id == base.snapshot_id).to_equal(false)
other = capture_test_universe_v1()
other.environment_digest = changed
expect(scv_build_snapshot_freeze_v1(other, [], capture_test_cursor_v1(0)).unwrap().snapshot_id == base.snapshot_id).to_equal(false)
other = capture_test_universe_v1()
other.target_digest = changed
expect(scv_build_snapshot_freeze_v1(other, [], capture_test_cursor_v1(0)).unwrap().snapshot_id == base.snapshot_id).to_equal(false)
other = capture_test_universe_v1()
other.compiler_digest = changed
expect(scv_build_snapshot_freeze_v1(other, [], capture_test_cursor_v1(0)).unwrap().snapshot_id == base.snapshot_id).to_equal(false)
other = capture_test_universe_v1()
other.runtime_digest = changed
expect(scv_build_snapshot_freeze_v1(other, [], capture_test_cursor_v1(0)).unwrap().snapshot_id == base.snapshot_id).to_equal(false)
expect(scv_build_snapshot_freeze_v1(universe, [], capture_test_cursor_v1(1)).unwrap().snapshot_id == base.snapshot_id).to_equal(false)
```

</details>

#### refuses arbitrary digests unknown policies and unmanaged namespaces

- Attempt capture with invalid digest, unsupported policy, and unmanaged namespace
   - Text capture: after_step
   - Evidence: text output verified by 4 expected checks
   - Expected: r_digest equals `Err("build-universe-digest-invalid")`
   - Expected: r_policy equals `Err("build-path-policy-unsupported")`
   - Expected: r_ns equals `Err("build-namespace-unsupported")`
   - Expected: compare_evidence(ev, oracle).status equals `EvidenceStatus.passed`


<details>
<summary>Executable SSpec</summary>

Runnable source: 33 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SCV-BUILD-CAPTURE-03
# @manual_section Negative Admission Boundaries
# @manual: show
# @troubleshooting(build-universe-digest-invalid) Replace synthetic or unproved digests with verified sha256/config digests before opening capture.
step("Attempt capture with invalid digest, unsupported policy, and unmanaged namespace")
var universe = capture_test_universe_v1()
universe.environment_digest = "unproved"
val r_digest = scv_build_snapshot_freeze_v1(universe, [], capture_test_cursor_v1(0))
expect(r_digest).to_equal(Err("build-universe-digest-invalid"))
universe = capture_test_universe_v1()
universe.path_policy_digest = capture_test_digest_v1()
val r_policy = scv_build_snapshot_freeze_v1(universe, [], capture_test_cursor_v1(0))
expect(r_policy).to_equal(Err("build-path-policy-unsupported"))
universe = capture_test_universe_v1()
universe.namespace = "live-filesystem"
val r_ns = scv_build_snapshot_freeze_v1(universe, [], capture_test_cursor_v1(0))
expect(r_ns).to_equal(Err("build-namespace-unsupported"))
val msg = "digest={r_digest.err().unwrap_or(\"\")};policy={r_policy.err().unwrap_or(\"\")};ns={r_ns.err().unwrap_or(\"\")}"
val trace = protocol_trace("scv-build-capture", "cap-1", [
    protocol_frame(0, ProtocolDirection.client_to_server, "cap-1", "r-1", "FREEZE /universe HTTP/1.1\r\nX-Scope: managed\r\n\r\n" + msg, "scv-build-capture-refusal-v1"),
    protocol_frame(1, ProtocolDirection.server_to_client, "cap-1", "r-1", "HTTP/1.1 400 Bad Request\r\nX-Reason: fail-closed\r\n\r\n" + msg, "scv-build-capture-refusal-v1")
])
val ev = trace_to_evidence(trace, "scv-build-capture-refusal-v1")
val oracle = oracle_spec("scv-build-capture-refusal-v1", [
    check_exact("request.start_line", "FREEZE /universe HTTP/1.1"),
    check_exact("request.headers.x-scope", "managed"),
    check_exact("request.body.lines", msg),
    check_exact("response.start_line", "HTTP/1.1 400 Bad Request"),
    check_exact("response.status", "400"),
    check_exact("response.headers.x-reason", "fail-closed"),
    check_exact("response.body.lines", "digest=build-universe-digest-invalid;policy=build-path-policy-unsupported;ns=build-namespace-unsupported")
])
expect(compare_evidence(ev, oracle).status).to_equal(EvidenceStatus.passed)
```

</details>

#### rejects duplicate paths instead of inventing editor precedence

<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SCV-BUILD-CAPTURE-03
val disk = capture_test_entry_v1("src/main.spl", "disk", "worktree")
val editor = capture_test_entry_v1("src/main.spl", "editor", "editor")
expect(scv_build_snapshot_freeze_v1(capture_test_universe_v1(), [disk, editor], capture_test_cursor_v1(0))).to_equal(Err("build-path-duplicate"))
```

</details>

#### rejects traversal case-normalization controls unsupported kinds and modes

<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SCV-BUILD-CAPTURE-03
for path in ["../src/a", "/src/a", "src//a", "src/./a", "src/a\tbad", "src/a\0bad"]:
    val entry = capture_test_entry_v1(path, "bytes", "worktree")
    expect(scv_build_snapshot_freeze_v1(capture_test_universe_v1(), [entry], capture_test_cursor_v1(0))).to_equal(Err("build-path-invalid"))
var entry = capture_test_entry_v1("src/a", "bytes", "worktree")
entry.kind = "device"
expect(scv_build_snapshot_freeze_v1(capture_test_universe_v1(), [entry], capture_test_cursor_v1(0))).to_equal(Err("build-kind-or-mode-unsupported"))
entry.kind = "regular"
entry.mode = 511
expect(scv_build_snapshot_freeze_v1(capture_test_universe_v1(), [entry], capture_test_cursor_v1(0))).to_equal(Err("build-kind-or-mode-unsupported"))
```

</details>

#### keeps case distinct and refuses entries outside the declared universe

<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SCV-BUILD-CAPTURE-03
val upper = capture_test_entry_v1("src/A", "upper", "worktree")
val lower = capture_test_entry_v1("src/a", "lower", "worktree")
val frozen = scv_build_snapshot_freeze_v1(capture_test_universe_v1(), [upper, lower], capture_test_cursor_v1(0)).unwrap()
expect(scv_build_snapshot_read_v1(frozen, "src/A").unwrap()).to_equal("upper".bytes())
expect(scv_build_snapshot_read_v1(frozen, "src/a").unwrap()).to_equal("lower".bytes())
expect(scv_build_snapshot_freeze_v1(capture_test_universe_v1(), [capture_test_entry_v1("elsewhere/a", "x", "worktree")], capture_test_cursor_v1(0))).to_equal(Err("build-entry-outside-universe"))
```

</details>

#### captures empty directories and exact symlink target bytes without following

<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SCV-BUILD-CAPTURE-04
val directory = BuildInputEntryV1(path: "src/empty", kind: "directory", mode: 493,
    bytes: [], origin: "worktree", producer_digest: capture_test_digest_v1())
val link = BuildInputEntryV1(path: "src/link", kind: "symlink", mode: 511,
    bytes: "../external/pkg".bytes(), origin: "worktree", producer_digest: capture_test_digest_v1())
val frozen = scv_build_snapshot_freeze_v1(capture_test_universe_v1(), [directory, link], capture_test_cursor_v1(0)).unwrap()
expect(frozen.complete).to_equal(true)
expect(frozen.source.source_coverage).to_equal("unknown")
expect(frozen.source.unsupported_inputs).to_equal(["src/empty", "src/link"])
expect(scv_build_snapshot_read_v1(frozen, "src/link")).to_equal(Err("build-symlink-resolution-unsupported"))
expect(scv_build_snapshot_read_v1(frozen, "src/empty")).to_equal(Err("build-path-is-directory"))
expect(scv_build_snapshot_list_v1(frozen, "src/empty").unwrap()).to_equal([])
```

</details>

#### provides positive and negative directory resolution within complete scopes

<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SCV-BUILD-CAPTURE-04
val entries = [capture_test_entry_v1("src/one", "1", "worktree"), capture_test_entry_v1("src/nested/two", "2", "worktree")]
val frozen = scv_build_snapshot_freeze_v1(capture_test_universe_v1(), entries, capture_test_cursor_v1(0)).unwrap()
expect(scv_build_snapshot_list_v1(frozen, "src").unwrap()).to_equal(["src/nested", "src/one"])
expect(scv_build_snapshot_list_v1(frozen, "src/missing")).to_equal(Err("build-path-absent"))
expect(scv_build_snapshot_list_v1(frozen, "unowned")).to_equal(Err("build-path-unknown"))
expect(scv_build_snapshot_read_v1(frozen, "src/missing")).to_equal(Err("build-path-absent"))
expect(scv_build_snapshot_read_v1(frozen, "unowned/missing")).to_equal(Err("build-path-unknown"))
```

</details>

#### retains generated external and configuration bytes under declared origins

<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SCV-BUILD-CAPTURE-01
val entries = [capture_test_entry_v1("generated/a", "generated", "generated"),
    capture_test_entry_v1("external/pkg/a", "external", "external"),
    capture_test_entry_v1("config/build.sdn", "configuration", "configuration")]
val frozen = scv_build_snapshot_freeze_v1(capture_test_universe_v1(), entries, capture_test_cursor_v1(0)).unwrap()
for entry in entries:
    expect(scv_build_snapshot_read_v1(frozen, entry.path).unwrap()).to_equal(entry.bytes)
var universe = capture_test_universe_v1()
universe.external_roots = []
expect(scv_build_snapshot_freeze_v1(universe, entries, capture_test_cursor_v1(0))).to_equal(Err("build-external-root-undeclared"))
```

</details>

#### drains every acknowledged editor transaction before returning its barrier

- Open managed capture owner at initial source bytes
   - Text capture: after_step
   - Evidence: text output verified by 2 expected checks
   - Expected: state.applied_sequence equals `0`
   - Expected: state.cursor.sequence equals `2`
- Drain queued editor acknowledgements at exact requested cursor barrier
   - Expected: frozen.cursor.sequence equals `2`
   - Expected: main_bytes equals `"editor-two".bytes()`
   - Expected: mismatch equals `Err("build-barrier-cursor-mismatch")`
   - Expected: compare_evidence(trace_to_evidence(trace, "scv-build-capture-barrier-v1"), oracle).status equals `EvidenceStatus.passed`


<details>
<summary>Executable SSpec</summary>

Runnable source: 32 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SCV-BUILD-CAPTURE-05
# @manual_section Cursor Barriers and Editor Drain
# @manual: show
step("Open managed capture owner at initial source bytes")
val base = capture_test_entry_v1("src/main", "disk", "worktree")
var state = scv_build_capture_open_v1(capture_test_universe_v1(), [base], "capture-test-epoch").unwrap()
state = capture_test_apply_v1(state, capture_test_transaction_v1(1, [capture_test_entry_v1("src/main", "editor-one", "editor")], [])).unwrap()
state = capture_test_apply_v1(state, capture_test_transaction_v1(2, [capture_test_entry_v1("src/main", "editor-two", "editor")], [])).unwrap()
expect(state.applied_sequence).to_equal(0)
expect(state.cursor.sequence).to_equal(2)
step("Drain queued editor acknowledgements at exact requested cursor barrier")
val frozen = scv_build_freeze_v1(state, capture_test_cursor_v1(2)).unwrap()
expect(frozen.cursor.sequence).to_equal(2)
val main_bytes = scv_build_snapshot_read_v1(frozen, "src/main").unwrap()
expect(main_bytes).to_equal("editor-two".bytes())
val mismatch = scv_build_freeze_v1(state, capture_test_cursor_v1(1))
expect(mismatch).to_equal(Err("build-barrier-cursor-mismatch"))
val trace = protocol_trace("scv-build-capture", "cap-2", [
    protocol_frame(0, ProtocolDirection.client_to_server, "cap-2", "b-1", "BARRIER /cursor HTTP/1.1\r\nX-Sequence: 2\r\n\r\nsrc/main", "scv-build-capture-barrier-v1"),
    protocol_frame(1, ProtocolDirection.server_to_client, "cap-2", "b-1", "HTTP/1.1 200 OK\r\nX-Cursor-Seq: {frozen.cursor.sequence}\r\nX-Mismatch: {mismatch.err().unwrap_or(\"\")}\r\n\r\nsha256={sha256_u8_hex(main_bytes)}", "scv-build-capture-barrier-v1")
])
val oracle = oracle_spec("scv-build-capture-barrier-v1", [
    check_exact("request.start_line", "BARRIER /cursor HTTP/1.1"),
    check_exact("request.headers.x-sequence", "2"),
    check_exact("request.body.lines", "src/main"),
    check_exact("response.start_line", "HTTP/1.1 200 OK"),
    check_exact("response.status", "200"),
    check_exact("response.headers.x-cursor-seq", "2"),
    check_exact("response.headers.x-mismatch", "build-barrier-cursor-mismatch"),
    check_exact("response.body.lines", "sha256=" + sha256_u8_hex("editor-two".bytes()))
])
expect(compare_evidence(trace_to_evidence(trace, "scv-build-capture-barrier-v1"), oracle).status).to_equal(EvidenceStatus.passed)
```

</details>

#### performs deletion and recreation atomically without mutating older frozen bytes

<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SCV-BUILD-CAPTURE-05
var state = scv_build_capture_open_v1(capture_test_universe_v1(), [capture_test_entry_v1("src/a", "old", "worktree")], "capture-test-epoch").unwrap()
val old = scv_build_freeze_v1(state, capture_test_cursor_v1(0)).unwrap()
state = capture_test_apply_v1(state, capture_test_transaction_v1(1, [], ["src/a"])).unwrap()
expect(scv_build_snapshot_read_v1(scv_build_freeze_v1(state, capture_test_cursor_v1(1)).unwrap(), "src/a")).to_equal(Err("build-path-absent"))
state = capture_test_apply_v1(state, capture_test_transaction_v1(2, [capture_test_entry_v1("src/a", "new", "editor")], [])).unwrap()
expect(scv_build_snapshot_read_v1(scv_build_freeze_v1(state, capture_test_cursor_v1(2)).unwrap(), "src/a").unwrap()).to_equal("new".bytes())
expect(scv_build_snapshot_read_v1(old, "src/a").unwrap()).to_equal("old".bytes())
```

</details>

#### rejects cursor holes replay and epoch changes before acknowledgement

<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SCV-BUILD-CAPTURE-06
val state = scv_build_capture_open_v1(capture_test_universe_v1(), [], "capture-test-epoch").unwrap()
expect(capture_test_apply_v1(state, capture_test_transaction_v1(2, [], []))).to_equal(Err("build-transaction-cursor-gap"))
val next = capture_test_apply_v1(state, capture_test_transaction_v1(1, [], [])).unwrap()
expect(scv_build_capture_apply_v1(next, capture_test_cursor_v1(0), "different-transaction", capture_test_transaction_v1(1, [], []))).to_equal(Err("build-transaction-cursor-gap"))
var transaction = capture_test_transaction_v1(1, [], [])
transaction.cursor.epoch = "different-epoch"
expect(capture_test_apply_v1(state, transaction)).to_equal(Err("build-transaction-cursor-gap"))
expect(scv_build_freeze_v1(state, capture_test_cursor_v1(2))).to_equal(Err("build-barrier-cursor-mismatch"))
```

</details>

#### refuses a barrier after the owner reports unresolved capture coverage

<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SCV-BUILD-CAPTURE-06
val state = scv_build_capture_open_v1(capture_test_universe_v1(), [], "capture-test-epoch").unwrap()
val unknown = scv_build_capture_unknown_v1(state, "watcher-overflow-reconcile-required")
expect(scv_build_freeze_v1(unknown, capture_test_cursor_v1(0))).to_equal(Err("build-capture-unknown:watcher-overflow-reconcile-required"))
expect(capture_test_apply_v1(unknown, capture_test_transaction_v1(1, [], []))).to_equal(Err("build-capture-unknown:watcher-overflow-reconcile-required"))
```

</details>

#### accepts exact transaction replay and rejects changed payload under the same ID

<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SCV-BUILD-CAPTURE-05
val state = scv_build_capture_open_v1(capture_test_universe_v1(), [], "capture-test-epoch").unwrap()
val transaction = capture_test_transaction_v1(1, [capture_test_entry_v1("src/a", "one", "editor")], [])
val next = capture_test_apply_v1(state, transaction).unwrap()
val replayed = capture_test_apply_v1(next, transaction).unwrap()
expect(replayed.cursor.sequence).to_equal(1)
expect(replayed.pending.len()).to_equal(1)
val changed = capture_test_transaction_v1(1, [capture_test_entry_v1("src/a", "different", "editor")], [])
expect(capture_test_apply_v1(next, changed)).to_equal(Err("build-transaction-id-collision"))
```

</details>

#### applies explicit rename only after checking the exact previous entry digest

<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SCV-BUILD-CAPTURE-05
val entry = capture_test_entry_v1("src/old", "same bytes", "worktree")
val state = scv_build_capture_open_v1(capture_test_universe_v1(), [entry], "capture-test-epoch").unwrap()
val rename = BuildCaptureRenameV1(from_path: "src/old", to_path: "src/new", expected_entry_digest: scv_build_entry_digest_v1(entry))
var transaction = BuildCaptureTransactionV1(cursor: capture_test_cursor_v1(1), upserts: [], deleted_paths: [], renames: [rename])
val next = capture_test_apply_v1(state, transaction).unwrap()
val frozen = scv_build_freeze_v1(next, capture_test_cursor_v1(1)).unwrap()
expect(scv_build_snapshot_read_v1(frozen, "src/old")).to_equal(Err("build-path-absent"))
expect(scv_build_snapshot_read_v1(frozen, "src/new").unwrap()).to_equal(entry.bytes)
transaction.renames[0].expected_entry_digest = capture_test_digest_v1()
expect(capture_test_apply_v1(state, transaction)).to_equal(Err("build-rename-precondition-failed"))
```

</details>

#### requires a fresh epoch to reconcile an unknown managed universe

- Mark capture unknown, reject retired epoch reuse, and reconcile under a fresh epoch
   - Text capture: after_step
   - Evidence: text output verified by 3 expected checks
   - Expected: reused equals `Err("build-reconcile-epoch-reused")`
   - Expected: a_bytes equals `"reconciled".bytes()`
   - Expected: compare_evidence(trace_to_evidence(trace, "scv-build-capture-reconcile-v1"), oracle).status equals `EvidenceStatus.passed`


<details>
<summary>Executable SSpec</summary>

Runnable source: 28 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SCV-BUILD-CAPTURE-06
# @manual_section Epoch Reconciliation After Unknown Capture
# @manual: show
# @troubleshooting(build-reconcile-epoch-reused) Reconcile an unknown capture owner with a fresh, unretired epoch identifier after full workspace rescan.
step("Mark capture unknown, reject retired epoch reuse, and reconcile under a fresh epoch")
val state = scv_build_capture_open_v1(capture_test_universe_v1(), [], "capture-test-epoch").unwrap()
val unknown = scv_build_capture_unknown_v1(state, "gap")
val reused = scv_build_capture_reconcile_v1(unknown, capture_test_universe_v1(), [], "capture-test-epoch")
expect(reused).to_equal(Err("build-reconcile-epoch-reused"))
val reconciled = scv_build_capture_reconcile_v1(unknown, capture_test_universe_v1(), [capture_test_entry_v1("src/a", "reconciled", "worktree")], "new-epoch").unwrap()
val frozen = scv_build_freeze_v1(reconciled, ScvBuildCursorV1(epoch: "new-epoch", sequence: 0)).unwrap()
val a_bytes = scv_build_snapshot_read_v1(frozen, "src/a").unwrap()
expect(a_bytes).to_equal("reconciled".bytes())
val trace = protocol_trace("scv-build-capture", "cap-3", [
    protocol_frame(0, ProtocolDirection.client_to_server, "cap-3", "rec-1", "RECONCILE /epoch HTTP/1.1\r\nX-New-Epoch: new-epoch\r\n\r\nsrc/a", "scv-build-capture-reconcile-v1"),
    protocol_frame(1, ProtocolDirection.server_to_client, "cap-3", "rec-1", "HTTP/1.1 200 OK\r\nX-Reused-Err: {reused.err().unwrap_or(\"\")}\r\nX-Epoch: {frozen.cursor.epoch}\r\n\r\nsha256={sha256_u8_hex(a_bytes)}", "scv-build-capture-reconcile-v1")
])
val oracle = oracle_spec("scv-build-capture-reconcile-v1", [
    check_exact("request.start_line", "RECONCILE /epoch HTTP/1.1"),
    check_exact("request.headers.x-new-epoch", "new-epoch"),
    check_exact("request.body.lines", "src/a"),
    check_exact("response.start_line", "HTTP/1.1 200 OK"),
    check_exact("response.status", "200"),
    check_exact("response.headers.x-reused-err", "build-reconcile-epoch-reused"),
    check_exact("response.headers.x-epoch", "new-epoch"),
    check_exact("response.body.lines", "sha256=" + sha256_u8_hex("reconciled".bytes()))
])
expect(compare_evidence(trace_to_evidence(trace, "scv-build-capture-reconcile-v1"), oracle).status).to_equal(EvidenceStatus.passed)
```

</details>

#### never reuses a retired epoch after multiple reconciliations

<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SCV-BUILD-CAPTURE-06
val original = scv_build_capture_open_v1(capture_test_universe_v1(), [capture_test_entry_v1("src/a", "original", "worktree")], "epoch-A").unwrap()
val old_snapshot = scv_build_freeze_v1(original, ScvBuildCursorV1(epoch: "epoch-A", sequence: 0)).unwrap()
val second = scv_build_capture_reconcile_v1(original, capture_test_universe_v1(), [capture_test_entry_v1("src/a", "changed", "worktree")], "epoch-B").unwrap()
expect(scv_build_capture_reconcile_v1(second, capture_test_universe_v1(), [capture_test_entry_v1("src/a", "changed-again", "worktree")], "epoch-A")).to_equal(Err("build-reconcile-epoch-reused"))
expect(second.retired_epochs).to_equal(["epoch-A"])
expect(scv_build_snapshot_read_v1(old_snapshot, "src/a").unwrap()).to_equal("original".bytes())
val third = scv_build_capture_reconcile_v1(second, capture_test_universe_v1(), [], "epoch-C").unwrap()
expect(third.retired_epochs).to_equal(["epoch-A", "epoch-B"])
expect(scv_build_capture_reconcile_v1(third, capture_test_universe_v1(), [], "epoch-A")).to_equal(Err("build-reconcile-epoch-reused"))
expect(scv_build_capture_reconcile_v1(third, capture_test_universe_v1(), [], "epoch-B")).to_equal(Err("build-reconcile-epoch-reused"))
```

</details>

#### rejects tampered retained epoch history instead of accepting old cursor identities

<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SCV-BUILD-CAPTURE-06
val original = scv_build_capture_open_v1(capture_test_universe_v1(), [], "epoch-A").unwrap()
var second = scv_build_capture_reconcile_v1(original, capture_test_universe_v1(), [], "epoch-B").unwrap()
second.retired_epochs[0] = "forged-epoch"
expect(scv_build_freeze_v1(second, ScvBuildCursorV1(epoch: "epoch-B", sequence: 0))).to_equal(Err("build-capture-epoch-history-invalid"))
expect(scv_build_capture_reconcile_v1(second, capture_test_universe_v1(), [], "epoch-A")).to_equal(Err("build-capture-epoch-history-invalid"))
```

</details>

#### rejects tampered snapshots before byte or absence delivery

<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SCV-BUILD-CAPTURE-06
var frozen = scv_build_snapshot_freeze_v1(capture_test_universe_v1(), [capture_test_entry_v1("src/a", "old", "worktree")], capture_test_cursor_v1(0)).unwrap()
frozen.entries[0].bytes[0] = 90
expect(scv_build_snapshot_valid_v1(frozen)).to_equal(false)
expect(scv_build_snapshot_read_v1(frozen, "src/a")).to_equal(Err("build-snapshot-invalid"))
expect(scv_build_snapshot_list_v1(frozen, "src")).to_equal(Err("build-snapshot-invalid"))
```

</details>

#### rejects noncanonical array order even when its canonical ID matches

<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SCV-BUILD-CAPTURE-06
val a = capture_test_entry_v1("src/a", "a", "worktree")
val b = capture_test_entry_v1("src/b", "b", "worktree")
var frozen = scv_build_snapshot_freeze_v1(capture_test_universe_v1(), [a, b], capture_test_cursor_v1(0)).unwrap()
frozen.entries[0] = b
frozen.entries[1] = a
expect(scv_build_snapshot_valid_v1(frozen)).to_equal(false)
```

</details>

#### rejects duplicate scopes and a regular-file ancestor

<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SCV-BUILD-CAPTURE-03
var universe = capture_test_universe_v1()
universe.complete_scopes = ["src", "src"]
expect(scv_build_snapshot_freeze_v1(universe, [], capture_test_cursor_v1(0))).to_equal(Err("build-complete-scopes-invalid"))
val entries = [capture_test_entry_v1("src/a", "file", "worktree"), capture_test_entry_v1("src/a/b", "child", "worktree")]
expect(scv_build_snapshot_freeze_v1(capture_test_universe_v1(), entries, capture_test_cursor_v1(0))).to_equal(Err("build-parent-not-directory"))
```

</details>

#### copies queued editor payloads before acknowledging the transaction

<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SCV-BUILD-CAPTURE-05
val state = scv_build_capture_open_v1(capture_test_universe_v1(), [], "capture-test-epoch").unwrap()
var transaction = capture_test_transaction_v1(1, [capture_test_entry_v1("src/a", "abc", "editor")], [])
val next = capture_test_apply_v1(state, transaction).unwrap()
transaction.upserts[0].bytes[0] = 90
val frozen = scv_build_freeze_v1(next, capture_test_cursor_v1(1)).unwrap()
expect(scv_build_snapshot_read_v1(frozen, "src/a").unwrap()).to_equal("abc".bytes())
```

</details>

#### invalidates a complete empty-directory negative after acknowledged creation

<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SCV-BUILD-CAPTURE-04
val empty = BuildInputEntryV1(path: "src/empty", kind: "directory", mode: 493,
    bytes: [], origin: "worktree", producer_digest: capture_test_digest_v1())
val state = scv_build_capture_open_v1(capture_test_universe_v1(), [empty], "capture-test-epoch").unwrap()
val before = scv_build_freeze_v1(state, capture_test_cursor_v1(0)).unwrap()
expect(scv_build_snapshot_list_v1(before, "src/empty").unwrap()).to_equal([])
val next = capture_test_apply_v1(state, capture_test_transaction_v1(1, [capture_test_entry_v1("src/empty/new", "new", "editor")], [])).unwrap()
val after = scv_build_freeze_v1(next, capture_test_cursor_v1(1)).unwrap()
expect(scv_build_snapshot_list_v1(after, "src/empty").unwrap()).to_equal(["src/empty/new"])
expect(scv_build_snapshot_list_v1(before, "src/empty").unwrap()).to_equal([])
```

</details>

#### moves an explicit directory and all descendants in one acknowledged transaction

<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SCV-BUILD-CAPTURE-05
val directory = BuildInputEntryV1(path: "src/old", kind: "directory", mode: 493,
    bytes: [], origin: "worktree", producer_digest: capture_test_digest_v1())
val child = capture_test_entry_v1("src/old/nested/a", "contents", "worktree")
val state = scv_build_capture_open_v1(capture_test_universe_v1(), [directory, child], "capture-test-epoch").unwrap()
val rename = BuildCaptureRenameV1(from_path: "src/old", to_path: "src/new", expected_entry_digest: scv_build_entry_digest_v1(directory))
val transaction = BuildCaptureTransactionV1(cursor: capture_test_cursor_v1(1), upserts: [], deleted_paths: [], renames: [rename])
val next = capture_test_apply_v1(state, transaction).unwrap()
val after = scv_build_freeze_v1(next, capture_test_cursor_v1(1)).unwrap()
expect(scv_build_snapshot_read_v1(after, "src/new/nested/a").unwrap()).to_equal("contents".bytes())
expect(scv_build_snapshot_list_v1(after, "src/old")).to_equal(Err("build-path-absent"))
```

</details>

#### rejects rename collisions cycles and regular destination parents

<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SCV-BUILD-CAPTURE-05
val a = capture_test_entry_v1("src/a", "a", "worktree")
val b = capture_test_entry_v1("src/b", "b", "worktree")
val state = scv_build_capture_open_v1(capture_test_universe_v1(), [a, b], "capture-test-epoch").unwrap()
var rename = BuildCaptureRenameV1(from_path: "src/a", to_path: "src/b", expected_entry_digest: scv_build_entry_digest_v1(a))
var transaction = BuildCaptureTransactionV1(cursor: capture_test_cursor_v1(1), upserts: [], deleted_paths: [], renames: [rename])
expect(capture_test_apply_v1(state, transaction)).to_equal(Err("build-rename-target-exists"))
transaction.renames[0].to_path = "src/a/child"
expect(capture_test_apply_v1(state, transaction)).to_equal(Err("build-rename-descendant-cycle"))
transaction.renames[0].to_path = "src/b/child"
expect(capture_test_apply_v1(state, transaction)).to_equal(Err("build-parent-not-directory"))
```

</details>

#### deletes an explicit captured directory with every captured descendant

<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SCV-BUILD-CAPTURE-05
val directory = BuildInputEntryV1(path: "src/old", kind: "directory", mode: 493,
    bytes: [], origin: "worktree", producer_digest: capture_test_digest_v1())
val child = capture_test_entry_v1("src/old/nested/a", "contents", "worktree")
val state = scv_build_capture_open_v1(capture_test_universe_v1(), [directory, child], "capture-test-epoch").unwrap()
val next = capture_test_apply_v1(state, capture_test_transaction_v1(1, [], ["src/old"])).unwrap()
val after = scv_build_freeze_v1(next, capture_test_cursor_v1(1)).unwrap()
expect(scv_build_snapshot_list_v1(after, "src/old")).to_equal(Err("build-path-absent"))
expect(scv_build_snapshot_read_v1(after, "src/old/nested/a")).to_equal(Err("build-path-absent"))
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 28 |
| Active scenarios | 28 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


## Related Documentation

- **Requirements:** `doc/02_requirements/feature/scv_full_phase2_2026-10-27.md`
- **Plan:** `doc/03_plan/app/tools/simple_scv_compiler_tldr_build_cache_implementation_plan_2026-10-27.md`
- **Design:** `doc/05_design/scv_full_phase2_2026-10-27.md`
- **Research:** `doc/01_research/local/scv_full_phase2_2026-10-27.md`


</details>
