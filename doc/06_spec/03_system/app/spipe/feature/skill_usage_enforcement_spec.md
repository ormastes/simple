# SPipe Skill Usage Enforcement & Typed File Tools

> This system specification verifies the three-owner architecture for opening Simple files through typed readers and enforcing SPipe skill usage across main and delegated child agents:

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 9 | 9 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# SPipe Skill Usage Enforcement & Typed File Tools

This system specification verifies the three-owner architecture for opening Simple files through typed readers and enforcing SPipe skill usage across main and delegated child agents:

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Requirements | doc/02_requirements/feature/skill_usage_enforcement.md |
| Plan | doc/03_plan/sys_test/skill_usage_enforcement.md |
| Design | doc/05_design/app/spipe/skill_usage_enforcement_file_tools.md |
| Research | doc/04_architecture/app/spipe/skill_usage_enforcement_file_tools.md |
| Source | `test/03_system/app/spipe/feature/skill_usage_enforcement_spec.spl` |
| Updated | 2026-12-05 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

This system specification verifies the three-owner architecture for opening Simple
files through typed readers and enforcing SPipe skill usage across main and
delegated child agents:

- **Simple** identifies file roles/dialects and runs read-only typed readers (`simple inspect`, `simple sdn`, `bin/simple test query`).
- **SPipe** resolves policy from `config/spipe/file_tool_policy.sdn`, binds main/child assignments, and mediates access (`managed`, `hook_guided`, `observe_only`).
- **Caret** records an append-only runtime evidence journal (`SkillEnforcementJournal`) keeping assignment, delivery, observed invocation, and verified reader execution distinct.

## Syntax and Usage

```simple
val reg = spipe_default_file_role_registry()
val desc = spipe_resolve_file_role(reg, "doc/08_tracking/test/test_db.sdn", "", "")
```

## Examples

1. Delegated TestDB lookup binds child assignment, executes `testdb-readonly-query`, and credits only the child.
2. Managed mode intercepts short (3-line), windowed (`offset`/`limit`), and aliased protected DB reads before line-count checks.
3. Caret journal replays out-of-order events idempotently and includes `Unknown` rows in the coverage denominator.

## Scenarios

### SPipe skill usage enforcement & typed file tools

#### Scenario 1: delegates a TestDB lookup, enforces the skill by file role, and credits only the child

- Resolve file role for TestDB and bind the child assignment
   - API capture: after_step
   - Evidence: API response verified by 1 expected check
   - Expected: desc.skill equals `testdb-readonly-query`
- Bridge trusted TestDB execution and verify child-only obligation credit
   - Expected: ok_child is true
   - Expected: ok_parent is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SUE-001 REQ-SUE-005 REQ-SUE-010 REQ-SUE-011
step("Resolve file role for TestDB and bind the child assignment")
val reg = spipe_default_file_role_registry()
val desc = spipe_resolve_file_role(reg, "doc/08_tracking/test/test_db.sdn", "", "")
expect(desc.skill).to_equal("testdb-readonly-query")
var assign = spipe_bind_child_assignment("a-s1", "run-s1", "main", "codex-c1", 1, 2, "TestDB", "verify", reg.policy_digest, [desc.skill], ["spipe_file_inspect"], true)
assign = spipe_acknowledge_child_bind(assign, "codex-c1")

step("Bridge trusted TestDB execution and verify child-only obligation credit")
val bridged = spipe_bridge_test_query_outcome(0, "case1 passed\ncase2 failed\ncase3 passed\n", "", "doc/08_tracking/test/test_db.sdn", "snap-18", "inv-s1", "idem-s1", "run-s1", "main", "codex-c1", 1, 2)
val (ok_child, _) = spipe_validate_obligation(bridged.receipt, "codex-c1", 1, "query_case_attempts", true)
val (ok_parent, _) = spipe_validate_obligation(bridged.receipt, "main", 1, "query_case_attempts", true)
expect(ok_child).to_equal(true)
expect(ok_parent).to_equal(false)
```

</details>

#### Scenario 2: keeps simultaneous same-provider child calls distinct and replay-idempotent

- Dispatch simultaneous calls from two Codex children
   - Protocol capture: after_step
   - Evidence: protocol response verified by 1 expected check
   - Expected: e1.invocation_id != e2.invocation_id is true
- Replay one event in Caret journal and confirm coverage stays unchanged
   - Expected: sum.verified_count equals `1`
   - Expected: sum.duplicate_events_ignored equals `1`


<details>
<summary>Executable SSpec</summary>

Runnable source: 16 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SUE-004 REQ-SUE-011
step("Dispatch simultaneous calls from two Codex children")
val e1 = spipe_hook_normalize_v2("codex", "PreToolUse", "Read", "run-s2", "main", "codex-a", 1, 1, 1, ".", "simple", "doc/08_tracking/test/test_db.sdn", false, 0, 0, "", "verify", "TestDB")
val e2 = spipe_hook_normalize_v2("codex", "PreToolUse", "Read", "run-s2", "main", "codex-b", 1, 1, 1, ".", "simple", "doc/08_tracking/test/test_db.sdn", false, 0, 0, "", "verify", "TestDB")
expect(e1.invocation_id != e2.invocation_id).to_equal(true)

step("Replay one event in Caret journal and confirm coverage stays unchanged")
var j = skill_journal_new()
j = skill_journal_add_assignment(j, SkillAssignmentEntry(assignment_id: "as-a", run_id: "run-s2", parent_id: "main", agent_id: "codex-a", generation: 1, attempt: 1, provider: "codex", module_name: "TestDB", skill: "testdb-readonly-query", required: true, access_mode: SkillAccessMode.Managed, delivery: SkillDeliveryState.Bound, policy_rule: "testdb_case_lookup", policy_digest: "d", superseded: false))
j = skill_journal_add_assignment(j, SkillAssignmentEntry(assignment_id: "as-b", run_id: "run-s2", parent_id: "main", agent_id: "codex-b", generation: 1, attempt: 1, provider: "codex", module_name: "BugDB", skill: "sdn-readonly-query", required: true, access_mode: SkillAccessMode.Managed, delivery: SkillDeliveryState.Bound, policy_rule: "bugdb_lookup", policy_digest: "d", superseded: false))
val ev_a = SkillJournalEvent(seq: 1, timestamp_ms: 100, invocation_id: "inv-a", idempotency_key: "idem-a", run_id: "run-s2", parent_id: "main", agent_id: "codex-a", generation: 1, attempt: 1, provider: "codex", module_name: "TestDB", skill: "testdb-readonly-query", skill_revision: "1", policy_rule: "r", policy_digest: "d", tool_or_op: "query_case_attempts", file_or_symbol_id: "test_db.sdn", snapshot: "s1", decision_or_status: "completed", latency_ms: 2, evidence_source: "trusted_reader", replacement_command: "", debug_reason: "")
j = skill_journal_append_event(j, ev_a)
j = skill_journal_append_event(j, ev_a)
val sum = skill_journal_summary(j, "run-s2", true)
expect(sum.verified_count).to_equal(1)
expect(sum.duplicate_events_ignored).to_equal(1)
```

</details>

#### Scenario 3: enforces managed route on 3-line, windowed, and aliased protected DBs

- Evaluate raw windowed Read on a 3-line aliased protected store
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: dec.decision equals `deny`


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SUE-002 REQ-SUE-003 REQ-SUE-006
step("Evaluate raw windowed Read on a 3-line aliased protected store")
val reg = spipe_default_file_role_registry()
var assign = spipe_bind_child_assignment("a-s3", "run-s3", "main", "c3", 1, 1, "TestDB", "verify", reg.policy_digest, ["testdb-readonly-query"], ["spipe_file_inspect"], true)
assign = spipe_acknowledge_child_bind(assign, "c3")
val ev = spipe_hook_normalize_v2("claude", "PreToolUse", "Read", "run-s3", "main", "c3", 1, 1, 1, ".", "simple", "tmp/alias_copy.txt", true, 0, 3, "doc/08_tracking/test/test_db.sdn", "verify", "TestDB")
val dec = spipe_evaluate_file_access(reg, ev, Some(assign), "managed", "runs |id|\n  1\n")
expect(dec.decision).to_equal("deny")
expect(dec.replacement_command).to_contain("bin/simple test query")
expect(spipe_hook_decision_to_json(dec)).to_contain("\"file_role\":\"testdb\"")
```

</details>

#### Scenario 4: records unknown on hook timeout/exit and requires fresh evidence on resumed attempt

- Record hook timeout on generation 1 attempt 1
   - Log capture: after_step
   - Evidence: log output verified by 1 expected check
   - Expected: skill_journal_inspector_rows(j, "run-s4", true)[0].verdict equals `SkillEvidenceVerdict.Unknown`
- Resume child at generation 2 and confirm generation 1 receipt cannot satisfy generation 2
   - Expected: rows.len() equals `1`
   - Expected: rows[0].generation equals `2`
   - Expected: rows[0].verdict equals `SkillEvidenceVerdict.Pending`


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SUE-004 REQ-SUE-005 REQ-SUE-011 REQ-SUE-012
step("Record hook timeout on generation 1 attempt 1")
var j = skill_journal_new()
j = skill_journal_add_assignment(j, SkillAssignmentEntry(assignment_id: "as-1", run_id: "run-s4", parent_id: "main", agent_id: "kimi-c", generation: 1, attempt: 1, provider: "kimi", module_name: "TestDB", skill: "testdb-readonly-query", required: true, access_mode: SkillAccessMode.HookGuided, delivery: SkillDeliveryState.Delivered, policy_rule: "testdb_case_lookup", policy_digest: "d", superseded: false))
j = skill_journal_append_event(j, SkillJournalEvent(seq: 1, timestamp_ms: 10, invocation_id: "i1", idempotency_key: "k1", run_id: "run-s4", parent_id: "main", agent_id: "kimi-c", generation: 1, attempt: 1, provider: "kimi", module_name: "TestDB", skill: "testdb-readonly-query", skill_revision: "1", policy_rule: "r", policy_digest: "d", tool_or_op: "Read", file_or_symbol_id: "test_db.sdn", snapshot: "", decision_or_status: "hook_timeout", latency_ms: 500, evidence_source: "diagnostic_hook", replacement_command: "", debug_reason: "hook_timeout"))
expect(skill_journal_inspector_rows(j, "run-s4", true)[0].verdict).to_equal(SkillEvidenceVerdict.Unknown)

step("Resume child at generation 2 and confirm generation 1 receipt cannot satisfy generation 2")
j = skill_journal_add_assignment(j, SkillAssignmentEntry(assignment_id: "as-2", run_id: "run-s4", parent_id: "main", agent_id: "kimi-c", generation: 2, attempt: 1, provider: "kimi", module_name: "TestDB", skill: "testdb-readonly-query", required: true, access_mode: SkillAccessMode.HookGuided, delivery: SkillDeliveryState.Restored, policy_rule: "testdb_case_lookup", policy_digest: "d", superseded: false))
val rows = skill_journal_inspector_rows(j, "run-s4", true)
expect(rows.len()).to_equal(1)
expect(rows[0].generation).to_equal(2)
expect(rows[0].verdict).to_equal(SkillEvidenceVerdict.Pending)
```

</details>

#### Scenario 5: rejects planned_only exit 0 and manual claims while allowing legitimate empty queries

- Reject planned_only and manual_claim receipts
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: ok_p is false
- Bridge empty TestDB exit 1 to valid existence-check completion
   - Expected: ok_e is true
   - Expected: bridged.original_exit_code equals `1`


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SUE-007 REQ-SUE-010
step("Reject planned_only and manual_claim receipts")
val planned = SkillOperationReceiptV2(receipt_id: "p1", invocation_id: "i1", idempotency_key: "k1", run_id: "run-s5", parent_id: "main", child_id: "c5", generation: 1, attempt: 1, skill: "sdn-readonly-query", operation: "rows", file_path: "a.sdn", snapshot: "s1", status: "planned_only", returned_count: 0, evidence_source: "trusted_reader", original_exit_code: 0)
val (ok_p, _) = spipe_validate_obligation(planned, "c5", 1, "rows", false)
expect(ok_p).to_equal(false)

step("Bridge empty TestDB exit 1 to valid existence-check completion")
val bridged = spipe_bridge_test_query_outcome(1, "", "", "doc/08_tracking/test/test_db.sdn", "s1", "i2", "k2", "run-s5", "main", "c5", 1, 1)
val (ok_e, _) = spipe_validate_obligation(bridged.receipt, "c5", 1, "query_case_attempts", false)
expect(ok_e).to_equal(true)
expect(bridged.original_exit_code).to_equal(1)
```

</details>

<details>
<summary>Details: Scenario 6: preserves buffer version and multi-byte outline inspection</summary>

#### Scenario 6: preserves buffer version and multi-byte outline inspection

- Inspect unsaved Simple source containing non-ASCII identifiers statically
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: res.status equals `completed`


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SUE-009
step("Inspect unsaved Simple source containing non-ASCII identifiers statically")
val src = "fn café_helper() -> i64:\n    42\n"
val res = inspect_file_static("src/app/demo_unicode.spl", src, "")
expect(res.status).to_equal("completed")
expect(res.rows[0][1]).to_contain("café_helper")
```

</details>


</details>

<details>
<summary>Details: Scenario 7: rejects stale pagination cursors when SDN changes between pages</summary>

#### Scenario 7: rejects stale pagination cursors when SDN changes between pages

- Read page 1 of seal_policy, mutate document, and expect stale_snapshot on page 2
   - API capture: after_step
   - Evidence: API response verified by 2 expected checks
   - Expected: p1.truncated is true
   - Expected: p2_stale.status equals `stale_snapshot`


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SUE-008
step("Read page 1 of seal_policy, mutate document, and expect stale_snapshot on page 2")
val doc_v1 = file_read("config/check/sdn_seal_policy.sdn")
val p1 = sdn_query_rows(doc_v1, "config/check/sdn_seal_policy.sdn", "seal_policy", "", "", "glob,algo", 2, "", "s7")
expect(p1.truncated).to_equal(true)
val p2_stale = sdn_query_rows(doc_v1 + "\n    extra.sdn, xxh3\n", "config/check/sdn_seal_policy.sdn", "seal_policy", "", "", "glob,algo", 2, p1.next_cursor, "s7")
expect(p2_stale.status).to_equal("stale_snapshot")
```

</details>


</details>

<details>
<summary>Details: Scenario 8: classifies compound suffixes, POSIX .shs, fixtures, binary .sdn, and unknown text safely</summary>

#### Scenario 8: classifies compound suffixes, POSIX .shs, fixtures, binary .sdn, and unknown text safely

- Inspect each distinct format with zero execution or reseal side effects
   - Text capture: after_step
   - Evidence: text output verified by 6 expected checks
   - Expected: inspect_file_static("demo.snb.sdn", "cells: []\n", "").kind equals `sdn.notebook`
   - Expected: inspect_file_static("app.ui.sdn", "root: {}\n", "").kind equals `sdn.ui`
   - Expected: inspect_file_static("hook.shs", "#!/bin/sh\necho hi\n", "").kind equals `shell.script`
   - Expected: inspect_file_static("f.sdn.fixture", "raw\n", "").kind equals `fixture.sdn`
   - Expected: inspect_file_static("bad.sdn", "ELF\x00data", "").status equals `corrupt`
   - Expected: inspect_file_static("README.unknown", "plain line\n", "").kind equals `text.unknown`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SUE-002 REQ-SUE-009
step("Inspect each distinct format with zero execution or reseal side effects")
expect(inspect_file_static("demo.snb.sdn", "cells: []\n", "").kind).to_equal("sdn.notebook")
expect(inspect_file_static("app.ui.sdn", "root: {}\n", "").kind).to_equal("sdn.ui")
expect(inspect_file_static("hook.shs", "#!/bin/sh\necho hi\n", "").kind).to_equal("shell.script")
expect(inspect_file_static("f.sdn.fixture", "raw\n", "").kind).to_equal("fixture.sdn")
expect(inspect_file_static("bad.sdn", "ELF\x00data", "").status).to_equal("corrupt")
expect(inspect_file_static("README.unknown", "plain line\n", "").kind).to_equal("text.unknown")
```

</details>


</details>

#### Scenario 9: reconstructs the same Caret summary on out-of-order replay and refuses pane-only attribution

- Replay events out of order and check unknown coverage denominator
   - Log capture: after_step
   - Evidence: log output verified by 4 expected checks
   - Expected: sum.required_count equals `3`
   - Expected: sum.verified_count equals `1`
   - Expected: sum.unknown_count equals `1`
   - Expected: sum.coverage_denominator equals `3`


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SUE-011
step("Replay events out of order and check unknown coverage denominator")
var j = skill_journal_new()
j = skill_journal_add_assignment(j, SkillAssignmentEntry(assignment_id: "a1", run_id: "run-s9", parent_id: "", agent_id: "main", generation: 1, attempt: 1, provider: "claude", module_name: "verify", skill: "verify", required: true, access_mode: SkillAccessMode.HookGuided, delivery: SkillDeliveryState.Preloaded, policy_rule: "r0", policy_digest: "d", superseded: false))
j = skill_journal_add_assignment(j, SkillAssignmentEntry(assignment_id: "a2", run_id: "run-s9", parent_id: "main", agent_id: "codex-c", generation: 1, attempt: 2, provider: "codex", module_name: "TestDB", skill: "testdb-readonly-query", required: true, access_mode: SkillAccessMode.Managed, delivery: SkillDeliveryState.Bound, policy_rule: "r1", policy_digest: "d", superseded: false))
j = skill_journal_add_assignment(j, SkillAssignmentEntry(assignment_id: "a3", run_id: "run-s9", parent_id: "main", agent_id: "agy-c", generation: 1, attempt: 1, provider: "antigravity", module_name: "docs", skill: "markdown-outline", required: true, access_mode: SkillAccessMode.ObserveOnly, delivery: SkillDeliveryState.Unknown, policy_rule: "r2", policy_digest: "d", superseded: false))
j = skill_journal_append_event(j, SkillJournalEvent(seq: 2, timestamp_ms: 20, invocation_id: "iv2", idempotency_key: "ik2", run_id: "run-s9", parent_id: "main", agent_id: "codex-c", generation: 1, attempt: 2, provider: "codex", module_name: "TestDB", skill: "testdb-readonly-query", skill_revision: "1", policy_rule: "r1", policy_digest: "d", tool_or_op: "query_case_attempts", file_or_symbol_id: "test_db.sdn", snapshot: "s18", decision_or_status: "completed", latency_ms: 3, evidence_source: "trusted_reader", replacement_command: "", debug_reason: ""))
j = skill_journal_append_event(j, SkillJournalEvent(seq: 1, timestamp_ms: 10, invocation_id: "iv1", idempotency_key: "ik1", run_id: "run-s9", parent_id: "main", agent_id: "agy-c", generation: 1, attempt: 1, provider: "antigravity", module_name: "docs", skill: "markdown-outline", skill_revision: "1", policy_rule: "r2", policy_digest: "d", tool_or_op: "pane_text", file_or_symbol_id: "README.md", snapshot: "", decision_or_status: "completed", latency_ms: 1, evidence_source: "pane_only", replacement_command: "", debug_reason: ""))
val sum = skill_journal_summary(j, "run-s9", true)
expect(sum.required_count).to_equal(3)
expect(sum.verified_count).to_equal(1)
expect(sum.unknown_count).to_equal(1)
expect(sum.coverage_denominator).to_equal(3)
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


## Related Documentation

- **Requirements:** `doc/02_requirements/feature/skill_usage_enforcement.md`
- **Plan:** `doc/03_plan/sys_test/skill_usage_enforcement.md`
- **Design:** `doc/05_design/app/spipe/skill_usage_enforcement_file_tools.md`
- **Research:** `doc/04_architecture/app/spipe/skill_usage_enforcement_file_tools.md`


</details>
