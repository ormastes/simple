# SCV Editor Transaction Capture V1 Specification

> SCV editor capture V1 (`editor_transaction_capture_v1.spl`) validates editor IPC spool records before exporting proposals. Returned editor events are proposals and hints (`proposed_only = true`); they never claim that a save, rename, refactor, or journal mutation happened, and malformed suffixes, invalid UTF-8, rename collisions, or prefix truncations fail closed into `needs_reconciliation`.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 14 | 14 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# SCV Editor Transaction Capture V1 Specification

SCV editor capture V1 (`editor_transaction_capture_v1.spl`) validates editor IPC spool records before exporting proposals. Returned editor events are proposals and hints (`proposed_only = true`); they never claim that a save, rename, refactor, or journal mutation happened, and malformed suffixes, invalid UTF-8, rename collisions, or prefix truncations fail closed into `needs_reconciliation`.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Requirements | doc/02_requirements/feature/scv_full_phase2_2026-10-27.md |
| Plan | doc/03_plan/app/tools/scv_complete_impl_plan.md |
| Design | doc/05_design/scv_editor_transaction_capture_v1.md |
| Research | doc/01_research/app/tools/scv.md |
| Source | `test/03_system/app/scv/feature/scv_editor_transaction_capture_v1_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

SCV editor capture V1 (`editor_transaction_capture_v1.spl`) validates editor
IPC spool records before exporting proposals. Returned editor events are
proposals and hints (`proposed_only = true`); they never claim that a save,
rename, refactor, or journal mutation happened, and malformed suffixes, invalid
UTF-8, rename collisions, or prefix truncations fail closed into
`needs_reconciliation`.

**Requirements:** doc/02_requirements/feature/scv_full_phase2_2026-10-27.md
**Plan:** doc/03_plan/app/tools/scv_complete_impl_plan.md
**Design:** doc/05_design/scv_editor_transaction_capture_v1.md
**Research:** doc/01_research/app/tools/scv.md

## Examples

```simple
val opened = scv_editor_capture_open_v1(spool)
val polled = scv_editor_capture_poll_v1(opened)
```

## Verification and Troubleshooting

- All fixtures create isolated spools under `get_temp_dir()` via
  `secure_temp_dir` and validate proposal/diagnostic outputs with closed
  `oracle_spec` assertions.
- If a split final line emits early, ensure `scv_editor_capture_poll_v1` checks
  for terminating `\n` before admitting the trailing record.

## Scenarios

### SCV editor transaction capture V1 system contract

#### accepts a complete append and ignores a later repeated poll

_Requirements: `REQ-SCV-EDITOR-CAPTURE-01`_

- Write one complete editor record to a real spool file and poll once
   - Text capture: after_step
- Verify first poll emits exact proposal and second poll emits zero duplicates
   - Text capture: after_step


<details>
<summary>Executable SSpec</summary>

Runnable source: 27 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Write one complete editor record to a real spool file and poll once")
val (root, spool) = _ide_capture_fixture("append")
file_write(spool, "edit\tsrc/main.spl\t\tlet answer = 42\n")
val opened = scv_editor_capture_open_v1(spool)
val first = scv_editor_capture_poll_v1(opened)
val repeated = scv_editor_capture_poll_v1(first.state)

step("Verify first poll emits exact proposal and second poll emits zero duplicates")
val ev = canonical_evidence("scv_editor_cap", "scv.editor.append", [
    evidence_node_at("scv.editor.append.origin", first.origin, 0),
    evidence_node_at("scv.editor.append.completeness", first.completeness, 1),
    evidence_node_at("scv.editor.append.count", "{first.events.len()}", 2),
    evidence_node_at("scv.editor.append.path", first.events[0].path, 3),
    evidence_node_at("scv.editor.append.payload", first.events[0].payload, 4),
    evidence_node_at("scv.editor.append.proposed_only", if first.proposed_only: "true" else: "false", 5),
    evidence_node_at("scv.editor.append.repeat_count", "{repeated.events.len()}", 6)
])
expect(compare_evidence(ev, oracle_spec("scv.editor.append", [
    check_exact("scv.editor.append.origin", "ide"),
    check_exact("scv.editor.append.completeness", "complete"),
    check_exact("scv.editor.append.count", "1"),
    check_exact("scv.editor.append.path", "src/main.spl"),
    check_exact("scv.editor.append.payload", "let answer = 42"),
    check_exact("scv.editor.append.proposed_only", "true"),
    check_exact("scv.editor.append.repeat_count", "0")
])).status).to_equal(EvidenceStatus.passed)
dir_remove_all(root)
```

</details>

#### carries save and refactor transactions across poll boundaries

_Requirements: `REQ-SCV-EDITOR-CAPTURE-01`_

- Poll a save_begin record and retain its open transaction until save_end arrives
   - Text capture: after_step
   - Evidence: text output verified by 6 expected checks
   - Expected: first.events.len() equals `1`
   - Expected: first.completeness equals `incomplete`
   - Expected: first.diagnostics contains `editor-transaction-open`
   - Expected: saved.events.len() equals `1`
   - Expected: saved.events[0].kind equals `save_end`
   - Expected: saved.completeness equals `complete`
- Verify refactor entity group stays open until refactor_end closes it
   - Text capture: after_step
   - Evidence: text output verified by 6 expected checks
   - Expected: refactor_open.events.len() equals `0`
   - Expected: refactor_open.completeness equals `incomplete`
   - Expected: refactor_closed.events.len() equals `1`
   - Expected: refactor_closed.events[0].kind equals `refactor_txn`
   - Expected: refactor_closed.events[0].entities[0] equals `entity-9\tmove`
   - Expected: refactor_closed.completeness equals `complete`


<details>
<summary>Executable SSpec</summary>

Runnable source: 27 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Poll a save_begin record and retain its open transaction until save_end arrives")
val (root, spool) = _ide_capture_fixture("cross-poll")
file_write(spool, "save_begin\tsrc/a\t\t\n")
val first = scv_editor_capture_poll_v1(scv_editor_capture_open_v1(spool))
expect(first.events.len()).to_equal(1)
expect(first.completeness).to_equal("incomplete")
expect(first.diagnostics.contains("editor-transaction-open")).to_equal(true)
file_write(spool, "save_begin\tsrc/a\t\t\nsave_end\tsrc/a\t\t\n")
val saved = scv_editor_capture_poll_v1(first.state)
expect(saved.events.len()).to_equal(1)
expect(saved.events[0].kind).to_equal("save_end")
expect(saved.completeness).to_equal("complete")
dir_remove_all(root)

step("Verify refactor entity group stays open until refactor_end closes it")
val (root2, spool2) = _ide_capture_fixture("refactor-cross-poll")
file_write(spool2, "refactor_begin\tmove-3\t\t\nrefactor_entity\tentity-9\t\tmove\n")
val refactor_open = scv_editor_capture_poll_v1(scv_editor_capture_open_v1(spool2))
expect(refactor_open.events.len()).to_equal(0)
expect(refactor_open.completeness).to_equal("incomplete")
file_write(spool2, "refactor_begin\tmove-3\t\t\nrefactor_entity\tentity-9\t\tmove\nrefactor_end\t\t\t\n")
val refactor_closed = scv_editor_capture_poll_v1(refactor_open.state)
expect(refactor_closed.events.len()).to_equal(1)
expect(refactor_closed.events[0].kind).to_equal("refactor_txn")
expect(refactor_closed.events[0].entities[0]).to_equal("entity-9\tmove")
expect(refactor_closed.completeness).to_equal("complete")
dir_remove_all(root2)
```

</details>

#### does not emit an earlier valid record from a batch with a malformed suffix

_Requirements: `REQ-SCV-EDITOR-CAPTURE-02`_

- Accept initial buffer_open then append a valid edit plus malformed suffix
   - Text capture: after_step
   - Evidence: text output verified by 6 expected checks
   - Expected: initial.events.len() equals `1`
   - Expected: result.events.len() equals `0`
   - Expected: result.completeness equals `needs_reconciliation`
   - Expected: result.diagnostics contains `editor-record-field-count`
   - Expected: result.state.ipc.buffers.len() equals `1`
   - Expected: result.state.ipc.buffers[0].bytes equals `old bytes`


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Accept initial buffer_open then append a valid edit plus malformed suffix")
val (root, spool) = _ide_capture_fixture("atomic")
file_write(spool, "buffer_open\tsrc/a\t\told bytes\n")
val initial = scv_editor_capture_poll_v1(scv_editor_capture_open_v1(spool))
expect(initial.events.len()).to_equal(1)
file_write(spool, "buffer_open\tsrc/a\t\told bytes\nedit\tsrc/a\t\tnew bytes\nedit\tsrc/b\textra\n")
val result = scv_editor_capture_poll_v1(initial.state)
expect(result.events.len()).to_equal(0)
expect(result.completeness).to_equal("needs_reconciliation")
expect(result.diagnostics.contains("editor-record-field-count")).to_equal(true)
expect(result.state.ipc.buffers.len()).to_equal(1)
expect(result.state.ipc.buffers[0].bytes).to_equal("old bytes")
dir_remove_all(root)
```

</details>

#### refuses a rename that would shadow another open editor buffer

_Requirements: `REQ-SCV-EDITOR-CAPTURE-02`_

- Open two buffers and propose renaming the first onto the second
   - Text capture: after_step
   - Evidence: text output verified by 3 expected checks
   - Expected: result.events.len() equals `0`
   - Expected: result.completeness equals `needs_reconciliation`
   - Expected: result.diagnostics contains `editor-rename-target-open`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Open two buffers and propose renaming the first onto the second")
val (root, spool) = _ide_capture_fixture("rename-collision")
file_write(spool, "buffer_open\tsrc/a\t\tbytes A\nbuffer_open\tsrc/b\t\tbytes B\npath_rename\tsrc/a\tsrc/b\t\n")
val result = scv_editor_capture_poll_v1(scv_editor_capture_open_v1(spool))
expect(result.events.len()).to_equal(0)
expect(result.completeness).to_equal("needs_reconciliation")
expect(result.diagnostics.contains("editor-rename-target-open")).to_equal(true)
dir_remove_all(root)
```

</details>

#### refuses a rename onto an open target when the source buffer is closed

_Requirements: `REQ-SCV-EDITOR-CAPTURE-02`_

- Open target buffer and propose rename from unopened source onto it
   - Text capture: after_step
   - Evidence: text output verified by 3 expected checks
   - Expected: same_poll.events.len() equals `0`
   - Expected: same_poll.completeness equals `needs_reconciliation`
   - Expected: same_poll.diagnostics contains `editor-rename-target-open`
- Verify previously accepted target buffer stays intact across poll boundary
   - Text capture: after_step
   - Evidence: text output verified by 4 expected checks
   - Expected: later.events.len() equals `0`
   - Expected: later.completeness equals `needs_reconciliation`
   - Expected: later.state.ipc.buffers[0].bytes equals `target bytes`
   - Expected: later.state.verified_prefix equals `accepted_prefix`


<details>
<summary>Executable SSpec</summary>

Runnable source: 21 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Open target buffer and propose rename from unopened source onto it")
val (root, spool) = _ide_capture_fixture("closed-source-rename-collision")
file_write(spool, "buffer_open\tsrc/b\t\ttarget bytes\npath_rename\tsrc/a\tsrc/b\t\n")
val same_poll = scv_editor_capture_poll_v1(scv_editor_capture_open_v1(spool))
expect(same_poll.events.len()).to_equal(0)
expect(same_poll.completeness).to_equal("needs_reconciliation")
expect(same_poll.diagnostics.contains("editor-rename-target-open")).to_equal(true)
dir_remove_all(root)

step("Verify previously accepted target buffer stays intact across poll boundary")
val (root2, spool2) = _ide_capture_fixture("closed-source-rename-cross-poll")
file_write(spool2, "buffer_open\tsrc/b\t\ttarget bytes\n")
val opened = scv_editor_capture_poll_v1(scv_editor_capture_open_v1(spool2))
val accepted_prefix = opened.state.verified_prefix
file_write(spool2, "buffer_open\tsrc/b\t\ttarget bytes\npath_rename\tsrc/a\tsrc/b\t\n")
val later = scv_editor_capture_poll_v1(opened.state)
expect(later.events.len()).to_equal(0)
expect(later.completeness).to_equal("needs_reconciliation")
expect(later.state.ipc.buffers[0].bytes).to_equal("target bytes")
expect(later.state.verified_prefix).to_equal(accepted_prefix)
dir_remove_all(root2)
```

</details>

#### preserves a self-rename within the same open editor buffer

_Requirements: `REQ-SCV-EDITOR-CAPTURE-02`_

- Open buffer src/a and emit a self-rename src/a -> src/a
   - Text capture: after_step
   - Evidence: text output verified by 5 expected checks
   - Expected: result.events.len() equals `2`
   - Expected: result.events[1].kind equals `path_rename`
   - Expected: result.completeness equals `complete`
   - Expected: result.state.ipc.buffers[0].path equals `src/a`
   - Expected: result.state.ipc.buffers[0].bytes equals `bytes`


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Open buffer src/a and emit a self-rename src/a -> src/a")
val (root, spool) = _ide_capture_fixture("self-rename")
file_write(spool, "buffer_open\tsrc/a\t\tbytes\npath_rename\tsrc/a\tsrc/a\t\n")
val result = scv_editor_capture_poll_v1(scv_editor_capture_open_v1(spool))
expect(result.events.len()).to_equal(2)
expect(result.events[1].kind).to_equal("path_rename")
expect(result.completeness).to_equal("complete")
expect(result.state.ipc.buffers[0].path).to_equal("src/a")
expect(result.state.ipc.buffers[0].bytes).to_equal("bytes")
dir_remove_all(root)
```

</details>

#### waits for a split final line and emits it after the terminating newline

_Requirements: `REQ-SCV-EDITOR-CAPTURE-01`_

- Write one complete record and an unterminated suffix, then complete it
   - Text capture: after_step
   - Evidence: text output verified by 7 expected checks
   - Expected: first.events.len() equals `1`
   - Expected: first.completeness equals `incomplete`
   - Expected: first.diagnostics contains `editor-spool-record-pending`
   - Expected: second.events.len() equals `1`
   - Expected: second.events[0].kind equals `edit`
   - Expected: second.events[0].payload equals `new`
   - Expected: second.completeness equals `complete`


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Write one complete record and an unterminated suffix, then complete it")
val (root, spool) = _ide_capture_fixture("split")
file_write(spool, "buffer_open\tsrc/a.spl\t\told\nedit\tsrc/a.spl\t\tnew")
val first = scv_editor_capture_poll_v1(scv_editor_capture_open_v1(spool))
expect(first.events.len()).to_equal(1)
expect(first.completeness).to_equal("incomplete")
expect(first.diagnostics.contains("editor-spool-record-pending")).to_equal(true)
file_write(spool, "buffer_open\tsrc/a.spl\t\told\nedit\tsrc/a.spl\t\tnew\n")
val second = scv_editor_capture_poll_v1(first.state)
expect(second.events.len()).to_equal(1)
expect(second.events[0].kind).to_equal("edit")
expect(second.events[0].payload).to_equal("new")
expect(second.completeness).to_equal("complete")
dir_remove_all(root)
```

</details>

#### fails closed after a complete-prefix truncation or rewrite

_Requirements: `REQ-SCV-EDITOR-CAPTURE-02`_

- Accept prefix then rewrite or truncate spool and verify poisoned reconciliation state
   - Text capture: after_step
   - Evidence: text output verified by 4 expected checks
   - Expected: first.events.len() equals `1`
   - Expected: changed.events.len() equals `0`
   - Expected: changed.completeness equals `needs_reconciliation`
   - Expected: changed.diagnostics contains `editor-spool-prefix-changed`


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Accept prefix then rewrite or truncate spool and verify poisoned reconciliation state")
val (root, spool) = _ide_capture_fixture("rewrite")
file_write(spool, "edit\tsrc/a.spl\t\tone\n")
val first = scv_editor_capture_poll_v1(scv_editor_capture_open_v1(spool))
expect(first.events.len()).to_equal(1)
file_write(spool, "edit\tsrc/a.spl\t\ttwo\n")
val changed = scv_editor_capture_poll_v1(first.state)
expect(changed.events.len()).to_equal(0)
expect(changed.completeness).to_equal("needs_reconciliation")
expect(changed.diagnostics.contains("editor-spool-prefix-changed")).to_equal(true)
dir_remove_all(root)
```

</details>

#### refuses malformed escapes, wrong field counts, and unknown record kinds

_Requirements: `REQ-SCV-EDITOR-CAPTURE-02`_

- Poll each malformed record form and verify needs_reconciliation
   - Text capture: after_step
   - Evidence: text output verified by 2 expected checks
   - Expected: result.events.len() equals `0`
   - Expected: result.completeness equals `needs_reconciliation`


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Poll each malformed record form and verify needs_reconciliation")
for (tag, record) in [("escape", "edit\tsrc/a\t\tbad\\q\n"),
        ("fields", "edit\tsrc/a\textra\n"),
        ("kind", "pretend_saved\tsrc/a\t\tbytes\n")]:
    val (root, spool) = _ide_capture_fixture(tag)
    file_write(spool, record)
    val result = scv_editor_capture_poll_v1(scv_editor_capture_open_v1(spool))
    expect(result.events.len()).to_equal(0)
    expect(result.completeness).to_equal("needs_reconciliation")
    dir_remove_all(root)
```

</details>

#### refuses invalid UTF-8 and over-limit record counts before decoding

_Requirements: `REQ-SCV-EDITOR-CAPTURE-02`_

- Write invalid UTF-8 byte 0xFF and confirm rejection
   - Binary capture: after_step
   - Evidence: binary artifact verified by 3 expected checks
   - Expected: invalid.events.len() equals `0`
   - Expected: invalid.completeness equals `needs_reconciliation`
   - Expected: invalid.diagnostics contains `editor-spool-utf8-invalid`
- Write 32769 empty newline records and confirm record limit rejection
   - Binary capture: after_step
   - Evidence: binary artifact verified by 3 expected checks
   - Expected: too_many.events.len() equals `0`
   - Expected: too_many.completeness equals `needs_reconciliation`
   - Expected: too_many.diagnostics contains `editor-spool-record-limit`


<details>
<summary>Executable SSpec</summary>

Runnable source: 22 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Write invalid UTF-8 byte 0xFF and confirm rejection")
val (root, spool) = _ide_capture_fixture("utf8-invalid")
file_write_bytes(spool, [255u8])
val invalid = scv_editor_capture_poll_v1(scv_editor_capture_open_v1(spool))
expect(invalid.events.len()).to_equal(0)
expect(invalid.completeness).to_equal("needs_reconciliation")
expect(invalid.diagnostics.contains("editor-spool-utf8-invalid")).to_equal(true)
dir_remove_all(root)

step("Write 32769 empty newline records and confirm record limit rejection")
val (root2, spool2) = _ide_capture_fixture("record-limit")
var many_records: [u8] = []
var index = 0
while index < 32769:
    many_records = many_records.push(10u8)
    index = index + 1
file_write_bytes(spool2, many_records)
val too_many = scv_editor_capture_poll_v1(scv_editor_capture_open_v1(spool2))
expect(too_many.events.len()).to_equal(0)
expect(too_many.completeness).to_equal("needs_reconciliation")
expect(too_many.diagnostics.contains("editor-spool-record-limit")).to_equal(true)
dir_remove_all(root2)
```

</details>

#### rejects unmatched and nested save or refactor transaction markers

_Requirements: `REQ-SCV-EDITOR-CAPTURE-02`_

- Reject unmatched save_end and nested refactor_begin markers
   - Text capture: after_step
   - Evidence: text output verified by 4 expected checks
   - Expected: unmatched.events.len() equals `0`
   - Expected: unmatched.completeness equals `needs_reconciliation`
   - Expected: nested.events.len() equals `0`
   - Expected: nested.completeness equals `needs_reconciliation`


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Reject unmatched save_end and nested refactor_begin markers")
val (root, spool) = _ide_capture_fixture("unmatched")
file_write(spool, "save_end\tsrc/a\t\t\n")
val unmatched = scv_editor_capture_poll_v1(scv_editor_capture_open_v1(spool))
expect(unmatched.events.len()).to_equal(0)
expect(unmatched.completeness).to_equal("needs_reconciliation")
dir_remove_all(root)

val (root2, spool2) = _ide_capture_fixture("nested")
file_write(spool2, "refactor_begin\tmove-1\t\t\nrefactor_begin\tmove-2\t\t\n")
val nested = scv_editor_capture_poll_v1(scv_editor_capture_open_v1(spool2))
expect(nested.events.len()).to_equal(0)
expect(nested.completeness).to_equal("needs_reconciliation")
dir_remove_all(root2)
```

</details>

#### groups refactor hints and marks a disconnected half transaction incomplete

_Requirements: `REQ-SCV-EDITOR-CAPTURE-02`_

- Emit grouped refactor hint and reject disconnected half transaction
   - Text capture: after_step
   - Evidence: text output verified by 7 expected checks
   - Expected: grouped.events.len() equals `1`
   - Expected: grouped.events[0].kind equals `refactor_txn`
   - Expected: grouped.events[0].entities[0] equals `entity-7\tmove-to-new`
   - Expected: grouped.proposed_only is true
   - Expected: disconnected.events.len() equals `0`
   - Expected: disconnected.completeness equals `needs_reconciliation`
   - Expected: disconnected.diagnostics contains `editor-disconnected-during-transaction`


<details>
<summary>Executable SSpec</summary>

Runnable source: 17 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Emit grouped refactor hint and reject disconnected half transaction")
val (root, spool) = _ide_capture_fixture("refactor")
file_write(spool, "refactor_begin\tmove-1\t\t\nrefactor_entity\tentity-7\t\tmove-to-new\nrefactor_end\t\t\t\n")
val grouped = scv_editor_capture_poll_v1(scv_editor_capture_open_v1(spool))
expect(grouped.events.len()).to_equal(1)
expect(grouped.events[0].kind).to_equal("refactor_txn")
expect(grouped.events[0].entities[0]).to_equal("entity-7\tmove-to-new")
expect(grouped.proposed_only).to_equal(true)
dir_remove_all(root)

val (root2, spool2) = _ide_capture_fixture("disconnect")
file_write(spool2, "refactor_begin\tmove-2\t\t\nflush\t\t\t\n")
val disconnected = scv_editor_capture_poll_v1(scv_editor_capture_open_v1(spool2))
expect(disconnected.events.len()).to_equal(0)
expect(disconnected.completeness).to_equal("needs_reconciliation")
expect(disconnected.diagnostics.contains("editor-disconnected-during-transaction")).to_equal(true)
dir_remove_all(root2)
```

</details>

#### retains unsaved editor bytes as proposals while rename remains a hint

_Requirements: `REQ-SCV-EDITOR-CAPTURE-03`_

- Poll buffer_open and path_rename proposals and verify disk bytes remain unchanged
   - Text capture: after_step
   - Evidence: text output verified by 6 expected checks
   - Expected: result.events.len() equals `2`
   - Expected: result.events[0].payload equals `unsaved bytes`
   - Expected: result.events[1].kind equals `path_rename`
   - Expected: result.proposed_only is true
   - Expected: file_read("{root}/old.spl") equals `disk bytes`
   - Expected: file_exists("{root}/new.spl") is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Poll buffer_open and path_rename proposals and verify disk bytes remain unchanged")
val (root, spool) = _ide_capture_fixture("hint")
file_write("{root}/old.spl", "disk bytes")
file_write(spool, "buffer_open\t{root}/old.spl\t\tunsaved bytes\npath_rename\t{root}/old.spl\t{root}/new.spl\t\n")
val result = scv_editor_capture_poll_v1(scv_editor_capture_open_v1(spool))
expect(result.events.len()).to_equal(2)
expect(result.events[0].payload).to_equal("unsaved bytes")
expect(result.events[1].kind).to_equal("path_rename")
expect(result.proposed_only).to_equal(true)
expect(file_read("{root}/old.spl")).to_equal("disk bytes")
expect(file_exists("{root}/new.spl")).to_equal(false)
dir_remove_all(root)
```

</details>

#### does not mutate the event journal or claim save effects

_Requirements: `REQ-SCV-EDITOR-CAPTURE-03`_

- Poll save_begin and save_end beside sentinel events.log and confirm journal bytes stay unchanged
   - Text capture: after_step
   - Evidence: text output verified by 3 expected checks
   - Expected: result.events.len() equals `2`
   - Expected: result.proposed_only is true
   - Expected: file_read(journal) equals `sentinel=unchanged\n`


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Poll save_begin and save_end beside sentinel events.log and confirm journal bytes stay unchanged")
val (root, spool) = _ide_capture_fixture("journal")
val journal = "{root}/.scv/journal/events.log"
file_write(journal, "sentinel=unchanged\n")
file_write(spool, "save_begin\tsrc/a\t\t\nsave_end\tsrc/a\t\t\n")
val result = scv_editor_capture_poll_v1(scv_editor_capture_open_v1(spool))
expect(result.events.len()).to_equal(2)
expect(result.proposed_only).to_equal(true)
expect(file_read(journal)).to_equal("sentinel=unchanged\n")
dir_remove_all(root)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 14 |
| Active scenarios | 14 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


## Related Documentation

- **Requirements:** `doc/02_requirements/feature/scv_full_phase2_2026-10-27.md`
- **Plan:** `doc/03_plan/app/tools/scv_complete_impl_plan.md`
- **Design:** `doc/05_design/scv_editor_transaction_capture_v1.md`
- **Research:** `doc/01_research/app/tools/scv.md`


</details>
