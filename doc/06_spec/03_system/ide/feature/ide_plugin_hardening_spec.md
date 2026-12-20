# ide_plugin_hardening_spec

> IDE Plugin Hardening Manual (PH-09)

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 1 | 1 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# ide_plugin_hardening_spec

IDE Plugin Hardening Manual (PH-09)

## At a Glance

| Field | Value |
|-------|-------|
| Category | Other |
| Status | Active |
| Source | `test/03_system/ide/feature/ide_plugin_hardening_spec.spl` |
| Updated | 2026-12-20 |
| Generator | `simple spipe-docgen` (Simple) |

IDE Plugin Hardening Manual (PH-09)

Demonstrates PH-09 of the IDE, Office & Caret Suite plugin hardening plan:
lazy command activation, per-operation live capability truth without
substring matching, narrow profile activation clearing stale `caret.*` context
keys, duplicate singleton provider refusal with handle revocation and presenter
pruning on deactivation, bounded A2UI deduplication and revision checks, and
bounded document undo/redo budgets that preserve unsaved owner edits across
extension unload and reopen.

## Scenarios

### IDE Plugin Hardening (PH-09)

#### verifies lazy activation, revision preservation across unload, narrow profile switch, provider refusal, dedupe, and undo budget

_Requirements: `REQ-PH-009`_

_Section: IDE Hardening Workflow_

- Probe markdown capability lazily on a live ExtensionHost without activating it
   - Expected: host.is_active("markdown-language") is false
   - Expected: pre.state equals `admitted`
- Verify substring tags do not falsely match capabilities
   - Expected: ide_capability_live_state_on(bogus, host, []).state equals `declared`
- Activate markdown lazily via command and apply a bounded document edit
   - Expected: host.activate_command("markdown.toggle_bold") equals `1`
   - Expected: exercised.state equals `exercised`
   - Expected: doc.undo_stack.len() <= 2 is true
   - Expected: document_stack_bytes(doc.undo_stack) <= 64 is true
- Unload extension and confirm unsaved owner edit and revision survive
   - Expected: host.deactivate("markdown-language") is true
   - Expected: revisioned_document_content(doc) equals `saved_content`
   - Expected: doc.revision equals `saved_rev`
   - Expected: document_undo(doc, saved_rev - 1).is_err() is true
- Switch from caret to narrow editor profile and clear stale caret.* context keys
   - Expected: editor_plan.steps does not contain `event:*`
   - Expected: ctrl.extension_host.context_keys.len() equals `0`
- Reject duplicate singleton provider, revoke handle, and prune presenter on deactivation
   - Expected: reg.register_provider("ext.a", "svc.ide", Count(value: 1)).is_ok() is true
   - Expected: reg.register_provider("ext.b", "svc.ide", Count(value: 1)).is_err() is true
   - Expected: reg.revoke_handle(handle.handle_id).is_ok() is true
   - Expected: reg.is_handle_active(handle.handle_id) is false
   - Expected: reg.get_presenter("pres.ide").is_none() is true
- Enforce bounded A2UI dedupe window and unknown/stale revision check
   - Expected: dedupe.record("act-1") is true
   - Expected: dedupe.record("act-1") is false
   - Expected: dedupe.record("act-2") is true
   - Expected: dedupe.record("act-3") is true
   - Expected: dedupe.len() equals `2`
   - Expected: dedupe does not contain `act-1`
   - Expected: extension_a2ui_check_revision(a2ui_host, "missing.view", 0).is_err() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 60 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Probe markdown capability lazily on a live ExtensionHost without activating it")
val host = extension_host_with_builtin_handlers()
val md_cap = ide_capability_new("markdown", "Markdown", "doc", "std.editor.render.md_renderer", ["markdown"], "")
val pre = ide_capability_live_state_on(md_cap, host, [])
expect(host.is_active("markdown-language")).to_equal(false)
expect(pre.state).to_equal("admitted")

step("Verify substring tags do not falsely match capabilities")
val bogus = ide_capability_new("bogus-sub", "Bogus", "doc", "m", ["mark"], "")
expect(ide_capability_live_state_on(bogus, host, []).state).to_equal("declared")

step("Activate markdown lazily via command and apply a bounded document edit")
expect(host.activate_command("markdown.toggle_bold")).to_equal(1)
val exercised = ide_capability_live_state_on(md_cap, host, ["markdown.toggle_bold"])
expect(exercised.state).to_equal("exercised")
var doc = revisioned_document_new_bounded("hello", 2, 64)
doc = document_transact(doc, _replace(0, 5, "hello", "world"), doc.revision).unwrap()
doc = document_transact(doc, _replace(0, 5, "world", "simple"), doc.revision).unwrap()
doc = document_transact(doc, _replace(0, 6, "simple", "ph09!!"), doc.revision).unwrap()
expect(doc.undo_stack.len() <= 2).to_equal(true)
expect(document_stack_bytes(doc.undo_stack) <= 64).to_equal(true)

step("Unload extension and confirm unsaved owner edit and revision survive")
val saved_content = revisioned_document_content(doc)
val saved_rev = doc.revision
expect(host.deactivate("markdown-language")).to_equal(true)
expect(revisioned_document_content(doc)).to_equal(saved_content)
expect(doc.revision).to_equal(saved_rev)
expect(document_undo(doc, saved_rev - 1).is_err()).to_equal(true)

step("Switch from caret to narrow editor profile and clear stale caret.* context keys")
val editor_plan = profile_activation_plan("editor")
expect(editor_plan.steps.contains("event:*")).to_equal(false)
val ctrl = _ctrl()
profile_sync_context_with(ctrl, "caret", KeyFocus.TerminalSurface, "claude")
profile_sync_context(ctrl, "editor")
expect(ctrl.extension_host.context_keys.len()).to_equal(0)

step("Reject duplicate singleton provider, revoke handle, and prune presenter on deactivation")
var reg = ScopedViewServiceRegistry.new()
expect(reg.register_provider("ext.a", "svc.ide", Count(value: 1)).is_ok()).to_equal(true)
expect(reg.register_provider("ext.b", "svc.ide", Count(value: 1)).is_err()).to_equal(true)
val handle = reg.acquire_service("ext.a", "svc.ide", Count(value: 1), "u", "tab").unwrap()
expect(reg.revoke_handle(handle.handle_id).is_ok()).to_equal(true)
expect(reg.is_handle_active(handle.handle_id)).to_equal(false)
reg.register_presenter("ext.a", "pres.ide", "v1")
reg.begin_command("pres.ide")
reg.deactivate_extension("ext.a")
expect(reg.get_presenter("pres.ide").is_none()).to_equal(true)

step("Enforce bounded A2UI dedupe window and unknown/stale revision check")
var dedupe = A2uiActionDedupeWindow.new(2)
expect(dedupe.record("act-1")).to_equal(true)
expect(dedupe.record("act-1")).to_equal(false)
expect(dedupe.record("act-2")).to_equal(true)
expect(dedupe.record("act-3")).to_equal(true)
expect(dedupe.len()).to_equal(2)
expect(dedupe.contains("act-1")).to_equal(false)
val a2ui_host = IdeA2uiHost.create()
expect(extension_a2ui_check_revision(a2ui_host, "missing.view", 0).is_err()).to_equal(true)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 1 |
| Active scenarios | 1 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>
