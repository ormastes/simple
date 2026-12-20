# caret_suite_plugin_hardening_spec

> Verifies the Caret Suite plugin hardening contracts (PH-13, PH-14, and PH-15

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 1 | 1 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# caret_suite_plugin_hardening_spec

Verifies the Caret Suite plugin hardening contracts (PH-13, PH-14, and PH-15

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Source | `test/03_system/app/llm_caret/feature/caret_suite_plugin_hardening_spec.spl` |
| Updated | 2026-12-20 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Verifies the Caret Suite plugin hardening contracts (PH-13, PH-14, and PH-15
contract) across the workbench extension router, A2UI live host, activity
monitor, typed pane delivery boundary, and native GUI host virtualization.
Audience: Caret Suite maintainers, IDE shell integrators, and release reviewers.

## Operator workflow
Run with the seed interpreter diagnostic runner:
`SIMPLE_LIB=src bin/local/simple test test/03_system/app/llm_caret/feature/caret_suite_plugin_hardening_spec.spl`

## Compatibility and limitations
Receipts produced by this spec are **seed-interpreter diagnostic on `thor`,
MC/DC absent**. Live Windows/ConPTY execution, 24-hour backend soaks, and
separate-host remote worker dispatch remain pending host/environment lanes.

## Verification guidance and troubleshooting
Failures indicate regressions in `caret.agent.next_attention` routing, typed
delivery receipt states, detach/rejoin survival of child/session/draft state,
quiet-working vs stale-telemetry classification, activity ledger bounding,
revision-gated `sync_dashboard`, or native GUI roster virtualization and
dirty-generation rerender skipping.

## Scenarios

### Caret Suite plugin hardening (PH-13, PH-14, PH-15 contract)

#### satisfies PH-13 routing, PH-14 lifecycle and telemetry safety, and PH-15 virtualization contract

- PH-13: route caret.agent.next_attention and distinguish typed pane sends
   - Expected: route.bound is true
   - Expected: route.kind equals `CaretWorkbenchCommandKind.NextAttention`
   - Expected: caret_command_cs_line("caret.agent.next_attention", "") equals `/attention next`
   - Expected: caps.requires_submit_delay_ms equals `0`
   - Expected: lit.state equals `PaneDeliveryState.Acknowledged`
   - Expected: lit.submitted is false
   - Expected: paste.state equals `PaneDeliveryState.Sent`
   - Expected: paste.submitted is true
   - Expected: key.state equals `PaneDeliveryState.Acknowledged`
   - Expected: stale.state equals `PaneDeliveryState.Rejected`
- PH-14: preserve child, session, and draft across detach/rejoin; keep explicit stop distinct
   - Expected: host.is_view_attached() is false
   - Expected: host.is_explicitly_stopped() is false
   - Expected: host.surviving_session() equals `ph-sys-caret`
   - Expected: host.surviving_pid() equals `3100`
   - Expected: host.draft_text("/draft/body") equals `preserve-me`
   - Expected: host.current_owner_generation() equals `orig_gen`
   - Expected: host.is_view_attached() is true
   - Expected: host.surviving_pid() equals `3100`
   - Expected: host.draft_text("/draft/body") equals `preserve-me`
   - Expected: host.selected_agent_id() equals `lane-2`
- PH-14: verify revision-gated sync_dashboard skips unchanged rebuilds
   - Expected: host.sync_rebuilds() equals `2`
   - Expected: host.sync_rebuilds() equals `2`
   - Expected: host.sync_skips() equals `1`
   - Expected: host.is_explicitly_stopped() is true
   - Expected: host.surviving_pid() equals `0`
   - Expected: host.current_owner_generation() equals `orig_gen + 1`
- PH-14: keep quiet working sessions active, mark stale telemetry Unknown, and bound activity ledger
   - Expected: q_st equals `CsEvidenceStatus.WorkingQuiet`
   - Expected: cs_evidence_status_label(q_st) equals `working_quiet`
   - Expected: u_st equals `CsEvidenceStatus.Unknown`
   - Expected: u_why equals `stale_telemetry`
   - Expected: cs_monitor_activity_entry_count() equals `5`
- PH-15 contract: virtualize roster > 6 cards, skip clean rerenders, and verify delivery receipts
   - Expected: tail_win.start_index equals `6`
   - Expected: tail_win.end_index equals `12`
   - Expected: native1.render_count equals `1`
   - Expected: native1.capture_skip_count equals `1`
   - Expected: native2.scroll_offset equals `4`
   - Expected: native2.render_count equals `2`
   - Expected: card_hit equals `roster_card_4`
   - Expected: native3.render_count equals `3`
   - Expected: partial.state equals `PaneDeliveryState.Partial`
   - Expected: partial.submitted is false
   - Expected: unk.state equals `PaneDeliveryState.Unknown`


<details>
<summary>Executable SSpec</summary>

Runnable source: 134 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req PH-13
step("PH-13: route caret.agent.next_attention and distinguish typed pane sends")
val ext = caret_workbench_ext_load()
expect(ext.manifest.activation_events).to_contain("onCommand:caret.agent.next_attention")
val route = caret_route_workbench_command("caret.agent.next_attention", "")
expect(route.bound).to_equal(true)
expect(route.kind).to_equal(CaretWorkbenchCommandKind.NextAttention)
expect(caret_command_cs_line("caret.agent.next_attention", "")).to_equal("/attention next")
match caret_next_attention_handler(""):
    case Ok(line): expect(line).to_equal("/attention next")
    case Err(err): expect(err).to_equal("")

val caps = pane_submit_capabilities_default()
expect(caps.requires_submit_delay_ms).to_equal(0)
val lit = pane_send_typed_with_port("ph-sys-caret", "%1", 4, 4, PaneSendKind.Literal, "Enter", false, caps, _sys_ack_write, _sys_ack_enter)
expect(lit.state).to_equal(PaneDeliveryState.Acknowledged)
expect(lit.submitted).to_equal(false)

val paste = pane_send_typed_with_port("ph-sys-caret", "%1", 4, 4, PaneSendKind.Paste, "status?", true, caps, _sys_sent_write, _sys_sent_enter)
expect(paste.state).to_equal(PaneDeliveryState.Sent)
expect(paste.submitted).to_equal(true)

val key = pane_send_typed_with_port("ph-sys-caret", "%1", 4, 4, PaneSendKind.NamedKey, "tab", false, caps, _sys_ack_write, _sys_ack_enter)
expect(key.state).to_equal(PaneDeliveryState.Acknowledged)

val stale = pane_send_typed_with_port("ph-sys-caret", "%1", 4, 9, PaneSendKind.Paste, "old", true, caps, _sys_ack_write, _sys_ack_enter)
expect(stale.state).to_equal(PaneDeliveryState.Rejected)
expect(stale.reason).to_contain("stale_pane_generation")

# @req PH-14
step("PH-14: preserve child, session, and draft across detach/rejoin; keep explicit stop distinct")
var host = CaretA2uiHost.create("ph-sys-caret", "op-1", "sys-caret-ph-issuer-secret-0123456789abcdef", false, 2000).unwrap()
val d = _ph_dashboard(12)
val views = cs_dashboard_session_views(d)
val _tree1 = host.sync_dashboard(d, views, true, 2000).unwrap()
val _saved = host.edit_draft_text("op-1", "main", "/draft/body", "preserve-me").unwrap()
val orig_gen = host.current_owner_generation()

val _det = host.detach_view("sys-det", 2010).unwrap()
expect(host.is_view_attached()).to_equal(false)
expect(host.is_explicitly_stopped()).to_equal(false)
expect(host.surviving_session()).to_equal("ph-sys-caret")
expect(host.surviving_pid()).to_equal(3100)
expect(host.draft_text("/draft/body")).to_equal("preserve-me")
expect(host.current_owner_generation()).to_equal(orig_gen)

val _rej = host.rejoin_view("sys-rej", 2020).unwrap()
expect(host.is_view_attached()).to_equal(true)
expect(host.surviving_pid()).to_equal(3100)
expect(host.draft_text("/draft/body")).to_equal("preserve-me")

val _att = host.dispatch_action("caret.agent.next_attention", [], true, None, CaretTransportDelivery.Sent, "sys-att", 2025).unwrap()
expect(host.selected_agent_id()).to_equal("lane-2")

step("PH-14: verify revision-gated sync_dashboard skips unchanged rebuilds")
val _tree2 = host.sync_dashboard(d, views, true, 2030).unwrap()
expect(host.sync_rebuilds()).to_equal(2)
val _tree3 = host.sync_dashboard(d, views, true, 2040).unwrap()
expect(host.sync_rebuilds()).to_equal(2)
expect(host.sync_skips()).to_equal(1)

val _stp = host.stop_session_explicit("sys-stop", 2050).unwrap()
expect(host.is_explicitly_stopped()).to_equal(true)
expect(host.surviving_pid()).to_equal(0)
expect(host.current_owner_generation()).to_equal(orig_gen + 1)

step("PH-14: keep quiet working sessions active, mark stale telemetry Unknown, and bound activity ledger")
val quiet = CsActivityEvidence(
    expected_generation: 5,
    observed_generation: 5,
    process_alive: true,
    liveness_known: true,
    transport_connected: true,
    telemetry_age_ms: 400,
    stale_after_ms: 5000,
    heartbeat_fresh: true,
    waiting_on_children: false,
    structured_approval: false,
    screen_silent_ms: 20000
)
val (q_st, _q_why) = cs_monitor_classify_evidence_v1("running", quiet, ["quiet work"])
expect(q_st).to_equal(CsEvidenceStatus.WorkingQuiet)
expect(cs_evidence_status_label(q_st)).to_equal("working_quiet")

val stale_tel = CsActivityEvidence(
    expected_generation: 5,
    observed_generation: 5,
    process_alive: true,
    liveness_known: true,
    transport_connected: true,
    telemetry_age_ms: 20000,
    stale_after_ms: 5000,
    heartbeat_fresh: false,
    waiting_on_children: false,
    structured_approval: false,
    screen_silent_ms: 20000
)
val (u_st, u_why) = cs_monitor_classify_evidence_v1("running", stale_tel, ["quiet work"])
expect(u_st).to_equal(CsEvidenceStatus.Unknown)
expect(u_why).to_equal("stale_telemetry")

cs_monitor_reset()
var ai: i64 = 0
while ai < 12:
    cs_monitor_observe_agent_capped_v1("ph-sys-caret", "ev-" + ai.to_text(), 4000 + ai, ["tick"], 1000 + ai, 5)
    ai = ai + 1
expect(cs_monitor_activity_entry_count()).to_equal(5)

# @req PH-15
step("PH-15 contract: virtualize roster > 6 cards, skip clean rerenders, and verify delivery receipts")
val cap = cs_roster_visible_capacity(600)
expect(cap).to_be_greater_than(6)
val tail_win = cs_roster_window(12, 12, 6)
expect(tail_win.start_index).to_equal(6)
expect(tail_win.end_index).to_equal(12)

val native0 = cs_native_state_from_dashboard(d, "software", false)
val native1 = cs_native_rerender_if_dirty(native0)
expect(native1.render_count).to_equal(1)
expect(native1.capture_skip_count).to_equal(1)
val native2 = cs_native_scroll_roster(native1, 4)
expect(native2.scroll_offset).to_equal(4)
expect(native2.render_count).to_equal(2)
val (native3, card_hit) = cs_native_click(native2, 50, 95)
expect(card_hit).to_equal("roster_card_4")
expect(native3.render_count).to_equal(3)

val partial = pane_send_typed_with_port("ph-sys-caret", "%1", 4, 4, PaneSendKind.Paste, "payload", true, caps, _sys_sent_write, _sys_err_enter)
expect(partial.state).to_equal(PaneDeliveryState.Partial)
expect(partial.submitted).to_equal(false)

val unk = pane_send_typed_with_port("ph-sys-caret", "%1", 4, 4, PaneSendKind.Literal, "payload", true, caps, _sys_err_write, _sys_ack_enter)
expect(unk.state).to_equal(PaneDeliveryState.Unknown)
# Note: Windows/ConPTY execution, 24h soak, and live separate-host dispatch remain pending host/env.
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
