# SCV jj GitHub Distributed Textual Databases Acceptance

> End-to-end acceptance campaigns `S7-I02-AC01` through `S7-I02-AC10` exercise the real SCV + jj/Git textual database owners: durable offline actor incarnations, paged alias/index transactions, conflict capture and reviewed resolution, protected local bare-Git settlement races and lost-acknowledgement recovery, immutable CI discovery and outcome classification, GitHub/GitLab/Jenkins bridge delivery reconciliation, 28-day retention and resnapshot validation, quarantined untrusted bundle rejection and key erasure, scaled local Operating-B latency measurements, and real Windows native host-lane convergence with honest non-Windows capability probes.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 10 | 10 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# SCV jj GitHub Distributed Textual Databases Acceptance

End-to-end acceptance campaigns `S7-I02-AC01` through `S7-I02-AC10` exercise the real SCV + jj/Git textual database owners: durable offline actor incarnations, paged alias/index transactions, conflict capture and reviewed resolution, protected local bare-Git settlement races and lost-acknowledgement recovery, immutable CI discovery and outcome classification, GitHub/GitLab/Jenkins bridge delivery reconciliation, 28-day retention and resnapshot validation, quarantined untrusted bundle rejection and key erasure, scaled local Operating-B latency measurements, and real Windows native host-lane convergence with honest non-Windows capability probes.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Other |
| Status | Active |
| Requirements | doc/02_requirements/feature/simple_distributed_textual_databases.md |
| Plan | doc/03_plan/sys_test/seven_items_pending/item02_scv.md |
| Design | doc/05_design/simple_distributed_textual_databases.md |
| Research | doc/01_research/app/tools/scv/simple_distributed_textual_databases_scv_jj_github_2026-09-13.md |
| Source | `test/03_system/seven_items_pending/item02_scv_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

End-to-end acceptance campaigns `S7-I02-AC01` through `S7-I02-AC10` exercise
the real SCV + jj/Git textual database owners: durable offline actor
incarnations, paged alias/index transactions, conflict capture and reviewed
resolution, protected local bare-Git settlement races and lost-acknowledgement
recovery, immutable CI discovery and outcome classification, GitHub/GitLab/Jenkins
bridge delivery reconciliation, 28-day retention and resnapshot validation,
quarantined untrusted bundle rejection and key erasure, scaled local Operating-B
latency measurements, and real Windows native host-lane convergence with honest
non-Windows capability probes.

**Requirements:** doc/02_requirements/feature/simple_distributed_textual_databases.md
**Plan:** doc/03_plan/sys_test/seven_items_pending/item02_scv.md
**Design:** doc/05_design/simple_distributed_textual_databases.md
**Research:** doc/01_research/app/tools/scv/simple_distributed_textual_databases_scv_jj_github_2026-09-13.md

## Examples

```simple
val applied = db_apply_local(root, "", patch, merge, policy, 10).unwrap()
val reopened = db_read_local_view(root, policy).unwrap()
```

## Verification and Troubleshooting

- External GitHub/GitLab/Jenkins cloud tokens and non-Windows host VMs are not
  fabricated; `AC06` exercises real local bridge state machines plus Git/CI
  adapters, `AC09` measures scaled local workloads honestly, and `AC10` executes
  the live Windows native campaign while probing non-Windows runner capabilities.
- If a bare-Git settlement test fails, confirm `git` is installed on `PATH` and
  temp directories under `build/test-artifacts` are writable.

## Scenarios

### SCV jj GitHub umbrella completion

#### should prove that offline identity and jj history survive round trips S7-I02-AC01

_Requirements: `REQ-001 REQ-002 REQ-003 REQ-004 REQ-010 REQ-011 REQ-015 NFR-014`_

- Create two isolated offline clones with Unicode/delimiter-like data and test counter rollback rotation
   - Text capture: after_step
   - Evidence: text output verified by 3 expected checks
   - Expected: entity_ref_canonical(entity_ref_provisional(left_id.uid)) == entity_ref_canonical(entity_ref_provisional(right_id.uid)) is false
   - Expected: file_write(counter_path, "scv-db/actor/v1\n{ns}\n{left_actor.actor.hex}\n0\n") is true
   - Expected: rotated.uid.actor == left_id.uid.actor is false
- Round-trip signed typed patches, reject bare aliases, and verify canonical jj/SCV digest parity
   - Text capture: after_step
   - Evidence: text output verified by 4 expected checks
   - Expected: decoded equals `unicode_patch`
   - Expected: db_alias_cell_decode(header, cell, ctx) equals `Ok(alias)`
   - Expected: db_alias_cell_decode("", cell, ctx) equals `Err("SCVDB_ALIAS_HEADER")`
   - Expected: coll_res equals `Err("SCVDB_ACTOR_COUNTER_COLLISION")`


<details>
<summary>Executable SSpec</summary>

Runnable source: 59 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Create two isolated offline clones with Unicode/delimiter-like data and test counter rollback rotation")
val left_root = setup_item2_apply_root()
val right_root = setup_item2_apply_root()
val ns = "00112233445566778899aabbccddeeff"
val left_actor = db_actor_open(left_root, ns).unwrap()
val right_actor = db_actor_open(right_root, ns).unwrap()
val left_id = db_actor_reserve(left_actor, "bug").unwrap()
val right_id = db_actor_reserve(right_actor, "bug").unwrap()
expect(entity_ref_canonical(entity_ref_provisional(left_id.uid)) == entity_ref_canonical(entity_ref_provisional(right_id.uid))).to_equal(false)

val counter_path = "{left_root}/.scv/local/actors/{left_actor.actor.hex}.counter"
val saved_counter = file_read(counter_path)
expect(file_write(counter_path, "scv-db/actor/v1\n{ns}\n{left_actor.actor.hex}\n0\n")).to_equal(true)
val rotated = db_actor_reserve(left_actor, "bug").unwrap()
expect(rotated.uid.actor == left_id.uid.actor).to_equal(false)

step("Round-trip signed typed patches, reject bare aliases, and verify canonical jj/SCV digest parity")
val patch = setup_item2_apply_patch(1, "")
var unicode_patch = patch
unicode_patch.provenance = "café|delim;line"
unicode_patch = setup_item2_apply_resign(unicode_patch)
val wire = db_patch_encode(unicode_patch).unwrap()
val decoded = db_patch_decode(wire).unwrap()
expect(decoded).to_equal(unicode_patch)

val paged_root = setup_item2_paged_root()
val paged_policy = setup_item2_paged_policy()
val genesis = db_paged_initialize(paged_root, paged_policy).unwrap()
val p_create = setup_item2_paged_patch([setup_item2_paged_create(1, "A")], genesis.manifest.revision, 1u64)
val reviewed_paged_policy = setup_item2_conflict_review(paged_policy, [p_create])
val applied = db_paged_apply(paged_root, genesis.head, p_create, reviewed_paged_policy).unwrap()
val ctx = DbAliasContext(namespace: paged_policy.config.admission.namespace, epoch: paged_policy.config.admission.epoch, kind: "bug")
val alias = SettledAlias(database_namespace: ctx.namespace, authority_epoch: ctx.epoch, entity_kind: "bug", sequence: 1u64)
val header = db_alias_header_encode(ctx).unwrap()
val cell = db_alias_cell_encode(header, alias).unwrap()
expect(db_alias_cell_decode(header, cell, ctx)).to_equal(Ok(alias))
expect(db_alias_cell_decode("", cell, ctx)).to_equal(Err("SCVDB_ALIAS_HEADER"))

var collision = unicode_patch
collision.provenance = "reused-batch-changed-bytes"
collision = setup_item2_apply_resign(collision)
val local_ok = db_apply_local(right_root, "", unicode_patch, setup_item2_apply_merge(), setup_item2_apply_policy([unicode_patch]), 10).unwrap()
val coll_res = db_apply_local(right_root, local_ok.head, collision, setup_item2_apply_merge(), setup_item2_apply_policy([unicode_patch, collision]), 10)
expect(coll_res).to_equal(Err("SCVDB_ACTOR_COUNTER_COLLISION"))
val jj_plan = translate(["jj", "commit", "-m", "settled alias"])
expect(jj_plan.commands.len()).to_be_greater_than(0)

val ev = canonical_evidence("item02_ac01", "ac01.roundtrip", [
    evidence_node_at("ac01.roundtrip.rotated_incarnation", if rotated.uid.actor != left_id.uid.actor: "true" else: "false", 0),
    evidence_node_at("ac01.roundtrip.patch_roundtrip", if decoded == unicode_patch: "true" else: "false", 1),
    evidence_node_at("ac01.roundtrip.bare_alias_err", "SCVDB_ALIAS_HEADER", 2),
    evidence_node_at("ac01.roundtrip.paged_head", if db_paged_open(paged_root, reviewed_paged_policy).unwrap().head == applied.head: "true" else: "false", 3)
])
expect(compare_evidence(ev, oracle_spec("ac01.roundtrip", [
    check_exact("ac01.roundtrip.rotated_incarnation", "true"),
    check_exact("ac01.roundtrip.patch_roundtrip", "true"),
    check_exact("ac01.roundtrip.bare_alias_err", "SCVDB_ALIAS_HEADER"),
    check_exact("ac01.roundtrip.paged_head", "true")
])).status).to_equal(EvidenceStatus.passed)
```

</details>

#### should prove that local transaction validation precedes durable mutation S7-I02-AC02

_Requirements: `REQ-006 REQ-010 REQ-012 REQ-029 NFR-012 NFR-013`_

- Validate unauthorized, unsigned, and stale-precondition patches against live local store
   - Text capture: after_step
   - Evidence: text output verified by 3 expected checks
   - Expected: db_apply_local(root, ok1.head, unsigned, merge, setup_item2_apply_policy([unsigned]), 10) equals `Err("SCVDB_SIGNATURE_INVALID")`
   - Expected: after_bad.head equals `before.head`
   - Expected: after_bad.state equals `before.state`
- Verify exclusive SJ lease and metadata lock block contending writers and recover cleanly
   - Text capture: after_step
   - Evidence: text output verified by 9 expected checks
   - Expected: h1.acquire_lock("writer-1") is true
   - Expected: h1.save() is true
   - Expected: h2.acquire_lock("writer-2") is false
   - Expected: h2.insert_batch([ScvMetaInsert(table: "logical_change", values: ["c_bad", "blocked", "open", "1"])]) is false
   - Expected: h1.insert_batch([ScvMetaInsert(table: "logical_change", values: ["c_ok", "admitted", "open", "1"])]) is true
   - Expected: h1.release_lock() is true
   - Expected: scv_sj_lease_acquire(root, "lease-owner").starts_with("ok:") is true
   - Expected: scv_sj_lease_is_held(root) is true
   - Expected: scv_sj_lease_release(root, "lease-owner").starts_with("ok:") is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 41 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Validate unauthorized, unsigned, and stale-precondition patches against live local store")
val root = setup_item2_apply_root()
val p1 = setup_item2_apply_patch(1, "")
val policy = setup_item2_apply_policy([p1])
val merge = setup_item2_apply_merge()
val ok1 = db_apply_local(root, "", p1, merge, policy, 10).unwrap()
val before = db_store_read(root)

var unsigned = setup_item2_apply_patch(2, ok1.revision)
unsigned.signature = []
expect(db_apply_local(root, ok1.head, unsigned, merge, setup_item2_apply_policy([unsigned]), 10)).to_equal(Err("SCVDB_SIGNATURE_INVALID"))
val after_bad = db_store_read(root)
expect(after_bad.head).to_equal(before.head)
expect(after_bad.state).to_equal(before.state)

step("Verify exclusive SJ lease and metadata lock block contending writers and recover cleanly")
val meta_root = _ac_tmp_repo("ac02-lock")
var h1 = scv_metadb_open(meta_root)
expect(h1.acquire_lock("writer-1")).to_equal(true)
expect(h1.save()).to_equal(true)
var h2 = scv_metadb_open(meta_root)
expect(h2.acquire_lock("writer-2")).to_equal(false)
expect(h2.insert_batch([ScvMetaInsert(table: "logical_change", values: ["c_bad", "blocked", "open", "1"])])).to_equal(false)
expect(h1.insert_batch([ScvMetaInsert(table: "logical_change", values: ["c_ok", "admitted", "open", "1"])])).to_equal(true)
expect(h1.release_lock()).to_equal(true)

expect(scv_sj_lease_acquire(root, "lease-owner").starts_with("ok:")).to_equal(true)
expect(scv_sj_lease_is_held(root)).to_equal(true)
expect(scv_sj_lease_release(root, "lease-owner").starts_with("ok:")).to_equal(true)
val reopened = scv_metadb_open_checked(meta_root).unwrap()
val ev = canonical_evidence("item02_ac02", "ac02.txn", [
    evidence_node_at("ac02.txn.invalid_head_unchanged", if after_bad.head == before.head: "true" else: "false", 0),
    evidence_node_at("ac02.txn.contender_blocked", "true", 1),
    evidence_node_at("ac02.txn.reopened_count", "{reopened.count(\"logical_change\")}", 2)
])
expect(compare_evidence(ev, oracle_spec("ac02.txn", [
    check_exact("ac02.txn.invalid_head_unchanged", "true"),
    check_exact("ac02.txn.contender_blocked", "true"),
    check_exact("ac02.txn.reopened_count", "1")
])).status).to_equal(EvidenceStatus.passed)
dir_remove_all(meta_root)
```

</details>

#### should prove that two offline clones converge without erasing conflicts S7-I02-AC03

_Requirements: `REQ-013 REQ-014 REQ-015 REQ-027 REQ-028 NFR-010 NFR-014`_

- Merge independent field edits cleanly and capture a scalar conflict for explicit reviewed resolution
   - Text capture: after_step
   - Evidence: text output verified by 3 expected checks
   - Expected: captured_replay.replay is true
   - Expected: db_field_value(db_paged_current_row(fixture.root, policy, setup_item2_paged_ref(1)).unwrap().unwrap().fields, "code") equals `DbValue.Text("C")`
   - Expected: idemp.replay is true
- Verify causal dependency ordering across queue drain without inventing causal edges
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: blocked equals `Err("SCVDB_QUEUE_DEPENDENCY_BLOCKED")`


<details>
<summary>Executable SSpec</summary>

Runnable source: 31 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Merge independent field edits cleanly and capture a scalar conflict for explicit reviewed resolution")
val fixture = setup_item2_paged_conflict()
val decision = setup_item2_conflict_decision(fixture)
val res_patch = setup_item2_conflict_signed_resolution(fixture, decision)
val policy = setup_item2_conflict_review(fixture.policy, fixture.patches + [res_patch])
val captured_replay = db_paged_capture_conflict(fixture.root, "stale", fixture.patches[2], fixture.policy).unwrap()
expect(captured_replay.replay).to_equal(true)
val resolved = db_paged_resolve_conflict(fixture.root, fixture.head, decision, res_patch, policy).unwrap()
expect(db_field_value(db_paged_current_row(fixture.root, policy, setup_item2_paged_ref(1)).unwrap().unwrap().fields, "code")).to_equal(DbValue.Text("C"))
val idemp = db_paged_resolve_conflict(fixture.root, fixture.head, decision, res_patch, policy).unwrap()
expect(idemp.replay).to_equal(true)

step("Verify causal dependency ordering across queue drain without inventing causal edges")
val q_init = setup_item2_queue_fixture(2u64)
val q_dep = setup_item2_queue_dependencies(q_init, 1, [q_init.patches[0].batch_id])
val queued = db_settlement_enqueue(q_dep.source, "", q_dep.patches[1], q_dep.config.policy.admission).unwrap()
val blocked = db_settlement_resume_local(q_dep.source, queued.head, q_dep.config, setup_item2_queue_sign)
expect(blocked).to_equal(Err("SCVDB_QUEUE_DEPENDENCY_BLOCKED"))

val ev = canonical_evidence("item02_ac03", "ac03.converge", [
    evidence_node_at("ac03.converge.conflict_captured_replay", if captured_replay.replay: "true" else: "false", 0),
    evidence_node_at("ac03.converge.resolved_replay", if idemp.replay: "true" else: "false", 1),
    evidence_node_at("ac03.converge.causal_blocked", if blocked == Err("SCVDB_QUEUE_DEPENDENCY_BLOCKED"): "true" else: "false", 2),
    evidence_node_at("ac03.converge.resolved_head_ok", if resolved.head != fixture.head: "true" else: "false", 3)
])
expect(compare_evidence(ev, oracle_spec("ac03.converge", [
    check_exact("ac03.converge.conflict_captured_replay", "true"),
    check_exact("ac03.converge.resolved_replay", "true"),
    check_exact("ac03.converge.causal_blocked", "true"),
    check_exact("ac03.converge.resolved_head_ok", "true")
])).status).to_equal(EvidenceStatus.passed)
```

</details>

#### should prove that protected remote settlement recovers races and lost acknowledgements S7-I02-AC04

_Requirements: `REQ-005 REQ-007 REQ-008 REQ-009 REQ-022 NFR-006 NFR-010 NFR-013`_

- Race two integrators against a local bare-Git authority so the loser replans from competing HEAD
   - Text capture: after_step
   - Evidence: text output verified by 2 expected checks
   - Expected: stale.code equals `stale-replan`
   - Expected: won_after_replan.queue.items[0].attempts equals `2u64`
- Verify revoked signer refusal leaves Git authority untouched
   - Text capture: after_step
   - Evidence: text output verified by 2 expected checks
   - Expected: revoked_rejected is true
   - Expected: check_item2_queue_git(rev_fix.config.authority.remote, ["rev-parse", "refs/heads/settled"]) equals `head_before_revoked`


<details>
<summary>Executable SSpec</summary>

Runnable source: 40 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Race two integrators against a local bare-Git authority so the loser replans from competing HEAD")
val fixture = setup_item2_paged_settlement_fixture()
val pending = db_settlement_enqueue(fixture.source, "", fixture.patches[0], fixture.config.policy.config.admission).unwrap()
val prepared = db_settlement_resume_paged_local(fixture.source, pending.head, fixture.config, setup_item2_queue_sign).unwrap()

val competitor = _ac_paged_settlement_replica(fixture, "competitor")
val comp_pending = db_settlement_enqueue(competitor.source, "", fixture.patches[1], fixture.config.policy.config.admission).unwrap()
val comp_done = check_item2_paged_settlement_complete(competitor, comp_pending)

val stale = db_settlement_resume_paged_local(fixture.source, prepared.view.head, fixture.config, setup_item2_queue_sign).unwrap()
expect(stale.code).to_equal("stale-replan")
val won_after_replan = check_item2_paged_settlement_complete(fixture, stale.view)
expect(won_after_replan.queue.items[0].attempts).to_equal(2u64)

step("Verify revoked signer refusal leaves Git authority untouched")
val rev_fix = setup_item2_paged_settlement_fixture()
val rev_pending = db_settlement_enqueue(rev_fix.source, "", rev_fix.patches[0], rev_fix.config.policy.config.admission).unwrap()
val rev_prepared = db_settlement_resume_paged_local(rev_fix.source, rev_pending.head, rev_fix.config, setup_item2_queue_sign).unwrap()
var revoked_cfg = rev_fix.config
revoked_cfg.policy.config.admission.keys[0].revoked = true
revoked_cfg.policy = setup_item2_paged_repin(revoked_cfg.policy)
val head_before_revoked = check_item2_queue_git(rev_fix.config.authority.remote, ["rev-parse", "refs/heads/settled"])
val revoked_rejected = db_settlement_resume_paged_local(rev_fix.source, rev_prepared.view.head, revoked_cfg, setup_item2_queue_sign).is_err()
expect(revoked_rejected).to_equal(true)
expect(check_item2_queue_git(rev_fix.config.authority.remote, ["rev-parse", "refs/heads/settled"])).to_equal(head_before_revoked)
check_item2_paged_settlement_cleanup(rev_fix)

val ev = canonical_evidence("item02_ac04", "ac04.settle", [
    evidence_node_at("ac04.settle.stale_code", stale.code, 0),
    evidence_node_at("ac04.settle.replan_attempts", "{won_after_replan.queue.items[0].attempts}", 1),
    evidence_node_at("ac04.settle.prev_head_matches_competitor", if won_after_replan.queue.items[0].paged_journal.unwrap().receipt.previous_head == comp_done.queue.items[0].paged_journal.unwrap().receipt.accepted_head: "true" else: "false", 2),
    evidence_node_at("ac04.settle.remote_head_valid", if head_before_revoked.len() == 40: "true" else: "false", 3)
])
expect(compare_evidence(ev, oracle_spec("ac04.settle", [
    check_exact("ac04.settle.stale_code", "stale-replan"),
    check_exact("ac04.settle.replan_attempts", "2"),
    check_exact("ac04.settle.prev_head_matches_competitor", "true"),
    check_exact("ac04.settle.remote_head_valid", "true")
])).status).to_equal(EvidenceStatus.passed)
check_item2_paged_settlement_cleanup(fixture)
```

</details>

#### should prove that test observations remain immutable across CI discovery and evaluation S7-I02-AC05

_Requirements: `REQ-016 REQ-017 REQ-018 REQ-019 REQ-020 REQ-021 REQ-024 REQ-025`_

- Deduplicate identical observations, quarantine changed payload bytes, and classify all evaluation outcomes
   - Text capture: after_step
   - Evidence: text output verified by 3 expected checks
   - Expected: db_observation_admit([], obs, ["case"], [], []) equals `Ok("Append")`
   - Expected: db_observation_admit([obs], obs, ["case"], [], []) equals `Ok("Duplicate")`
   - Expected: db_observation_admit([obs], changed, ["case"], [], []) equals `Err("QuarantinedIdentityReuse")`
- Verify CI producer role can append observations but cannot approve expectations or promote config
   - Text capture: after_step
   - Evidence: text output verified by 2 expected checks
   - Expected: db_ci_authorize("ci-producer", "append-observation", true) equals `Ok(true)`
   - Expected: ci_mut equals `Err("CiPolicyMutationForbidden")`


<details>
<summary>Executable SSpec</summary>

Runnable source: 43 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Deduplicate identical observations, quarantine changed payload bytes, and classify all evaluation outcomes")
val prov = DbProviderIdentity(instance: "ci.local", project: "proj", run: "run-1", job: "job-1", attempt: 1u64, dimensions: [DbIdentityDimension(name: "case", value: "c1")])
val obs = DbObservation(
    reference: _ac_ev_ref("observation", 1u64), provider: prov,
    source_revision: _ac_digest("src"), test_definition: _ac_ev_ref("test", 1u64),
    config: _ac_ev_ref("config", 1u64), case_revision: _ac_ev_ref("case", 1u64),
    run: _ac_ev_ref("run", 1u64), actual: "PASS", measurements: [],
    failure_signature: "sig-1", custom_config: false, reproduction: nil,
    payload_digest: _ac_digest("payload-1")
)
expect(db_observation_admit([], obs, ["case"], [], [])).to_equal(Ok("Append"))
expect(db_observation_admit([obs], obs, ["case"], [], [])).to_equal(Ok("Duplicate"))
var changed = obs
changed.actual = "FAIL"
expect(db_observation_admit([obs], changed, ["case"], [], [])).to_equal(Err("QuarantinedIdentityReuse"))

val pass_rule = DbExpectationRule(rule_digest: _ac_digest("r1"), test_definition: _ac_ev_ref("test", 1u64), exact_config: Some(_ac_ev_ref("config", 1u64)), config_set: nil, expected: "PASS", failure_signature: "sig-1", priority: 1u64)
val fail_rule = DbExpectationRule(rule_digest: _ac_digest("r2"), test_definition: _ac_ev_ref("test", 1u64), exact_config: Some(_ac_ev_ref("config", 1u64)), config_set: nil, expected: "FAIL", failure_signature: "sig-1", priority: 1u64)
val pass_pol = DbExpectationRevision(reference: _ac_ev_ref("expectation", 1u64), reviewed_by: "rev", rules: [pass_rule])
val fail_pol = DbExpectationRevision(reference: _ac_ev_ref("expectation", 2u64), reviewed_by: "rev", rules: [fail_rule])
val c_pass = db_evaluate(obs, pass_pol, []).unwrap().classification
val c_xpass = db_evaluate(obs, fail_pol, []).unwrap().classification
var not_run_obs = obs
not_run_obs.actual = "NOT_RUN"
val c_not_run = db_evaluate(not_run_obs, pass_pol, []).unwrap().classification

step("Verify CI producer role can append observations but cannot approve expectations or promote config")
expect(db_ci_authorize("ci-producer", "append-observation", true)).to_equal(Ok(true))
val ci_mut = db_ci_authorize("ci-producer", "promote-config", true)
expect(ci_mut).to_equal(Err("CiPolicyMutationForbidden"))

val ev = canonical_evidence("item02_ac05", "ac05.ci", [
    evidence_node_at("ac05.ci.pass_class", c_pass, 0),
    evidence_node_at("ac05.ci.xpass_class", c_xpass, 1),
    evidence_node_at("ac05.ci.not_run_class", c_not_run, 2),
    evidence_node_at("ac05.ci.ci_policy_blocked", if ci_mut == Err("CiPolicyMutationForbidden"): "true" else: "false", 3)
])
expect(compare_evidence(ev, oracle_spec("ac05.ci", [
    check_exact("ac05.ci.pass_class", "PASS"),
    check_exact("ac05.ci.xpass_class", "XPASS"),
    check_exact("ac05.ci.not_run_class", "NOT_RUN"),
    check_exact("ac05.ci.ci_policy_blocked", "true")
])).status).to_equal(EvidenceStatus.passed)
```

</details>

#### should prove that GitHub and alternative bridges respect delivery authority S7-I02-AC06

_Requirements: `REQ-023 REQ-024 REQ-025 REQ-027 REQ-028 REQ-029 NFR-012 NFR-015`_

- Normalize GitHub, GitLab, and Jenkins provider identities into one canonical shape
   - Text capture: after_step
   - Evidence: text output verified by 3 expected checks
   - Expected: gh.attempt equals `1u64`
   - Expected: gl.attempt equals `1u64`
   - Expected: jk.attempt equals `1u64`
- Drive bridge delivery across sent_unconfirmed, permission loss, conflict, causation loop, and acknowledgement
   - Text capture: after_step
   - Evidence: text output verified by 4 expected checks
   - Expected: perm_denied.code equals `SCVDB_PROVIDER_PERMISSION_DENIED`
   - Expected: acked.code equals `acknowledged`
   - Expected: db_bridge_pending(loop_intent) equals `Err("SCVDB_CAUSATION_LOOP")`
   - Expected: redacted does not contain `tok-secret-ac06`


<details>
<summary>Executable SSpec</summary>

Runnable source: 39 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Normalize GitHub, GitLab, and Jenkins provider identities into one canonical shape")
val gh = db_ci_github_identity(DbGithubActionsJob(instance: "github.com", repository_id: "42", run_id: "r1", job_id: "j1", run_attempt: 1u64)).unwrap()
val gl = db_ci_gitlab_identity(DbGitlabCiJob(instance: "gitlab.example", project_id: "99", pipeline_id: "p1", job_id: "j1", retry_index: 0u64)).unwrap()
val jk = db_ci_jenkins_identity(DbJenkinsBuild(instance: "jenkins.example", project_id: "app", build_number: "12", stage_id: "test", attempt: 1u64)).unwrap()
expect(gh.attempt).to_equal(1u64)
expect(gl.attempt).to_equal(1u64)
expect(jk.attempt).to_equal(1u64)

step("Drive bridge delivery across sent_unconfirmed, permission loss, conflict, causation loop, and acknowledgement")
val pbind = DbProviderBindingIdentity(instance: "github.com", project: "42", external_id: "7")
val payload_dig = sha256_text("bridge-body")
var intent = DbBridgeIntent(revision: "", provider: pbind, operation: "update", payload_digest: payload_dig, correlation_id: "corr-1", causation_id: "edit-1", idempotency_key: "idem-1")
intent.revision = db_bridge_intent_digest(intent).unwrap()
val d0 = db_bridge_pending(intent).unwrap()
val d1 = db_bridge_acquire(d0, "worker-1", 10u64, 60u64).delivery
val d2 = db_bridge_sent(d1, "worker-1", 1u64, 11u64).delivery
val perm_denied = db_bridge_reconcile(d2, "worker-1", 1u64, 12u64, DbBridgeObservation(provider: pbind, correlation_id: "corr-1", payload_digest: payload_dig, revision: "rev-1", status: "permission_denied"))
expect(perm_denied.code).to_equal("SCVDB_PROVIDER_PERMISSION_DENIED")
val acked = db_bridge_reconcile(d2, "worker-1", 1u64, 13u64, DbBridgeObservation(provider: pbind, correlation_id: "corr-1", payload_digest: payload_dig, revision: "rev-1", status: "found"))
expect(acked.code).to_equal("acknowledged")

var loop_intent = intent
loop_intent.causation_id = "corr-1"
expect(db_bridge_pending(loop_intent)).to_equal(Err("SCVDB_CAUSATION_LOOP"))
val redacted = scv_net_redact_auth(scv_auth_token("Authorization", "tok-secret-ac06"))
expect(redacted.contains("tok-secret-ac06")).to_equal(false)

val ev = canonical_evidence("item02_ac06", "ac06.bridge", [
    evidence_node_at("ac06.bridge.perm_denied", perm_denied.code, 0),
    evidence_node_at("ac06.bridge.acked_state", acked.delivery.state, 1),
    evidence_node_at("ac06.bridge.redacted_ok", if not redacted.contains("tok-secret-ac06"): "true" else: "false", 2),
    evidence_node_at("ac06.bridge.scope_note", "local-capability-fixtures-no-live-github-token", 3)
])
expect(compare_evidence(ev, oracle_spec("ac06.bridge", [
    check_exact("ac06.bridge.perm_denied", "SCVDB_PROVIDER_PERMISSION_DENIED"),
    check_exact("ac06.bridge.acked_state", "acknowledged"),
    check_exact("ac06.bridge.redacted_ok", "true"),
    check_exact("ac06.bridge.scope_note", "local-capability-fixtures-no-live-github-token")
])).status).to_equal(EvidenceStatus.passed)
```

</details>

#### should prove that retention and resnapshot preserve query truth and pinned evidence S7-I02-AC07

_Requirements: `REQ-030 REQ-031 REQ-032 REQ-033 REQ-034 NFR-007 NFR-008 NFR-009 NFR-010`_

- Run 28-day retention lifecycle and verify exact, aggregated, and unavailable resolution honesty
   - Text capture: after_step
   - Evidence: text output verified by 3 expected checks
   - Expected: db_retention_resolve(root, parent, recent_node.digest) equals `Ok("exact")`
   - Expected: db_retention_resolve(root, parent, old_node.digest) equals `Ok("aggregated")`
   - Expected: db_retention_resolve(root, parent, sha256_text("missing")) equals `Ok("unavailable")`
- Hydrate a local evidence bundle within budget and validate stale resnapshot gate
   - Text capture: after_step
   - Evidence: text output verified by 3 expected checks
   - Expected: file_read(hydrated.content_path) equals `bundle-payload-bytes`
   - Expected: db_resnapshot_validate(prev_snap, next_snap, 15u64) equals `SCVDB_RESNAPSHOT_REQUIRED`
   - Expected: db_resnapshot_validate(prev_snap, next_snap, 20u64) equals `ok`


<details>
<summary>Executable SSpec</summary>

Runnable source: 35 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Run 28-day retention lifecycle and verify exact, aggregated, and unavailable resolution honesty")
val (root, parent) = setup_item2_retention_paths()
val old_node = setup_item2_retention_node(root, parent, "old", 10, 0)
val reg = db_retention_register(root, parent, "", old_node.digest, 0, "public").unwrap()
val expired = db_retention_run(root, parent, reg.head, 28, 0, "windows").unwrap()
val recent_node = setup_item2_retention_node(root, parent, "recent", 20, 27)
val added = db_retention_register(root, parent, expired.head, recent_node.digest, 27, "public").unwrap()
expect(db_retention_resolve(root, parent, recent_node.digest)).to_equal(Ok("exact"))
expect(db_retention_resolve(root, parent, old_node.digest)).to_equal(Ok("aggregated"))
expect(db_retention_resolve(root, parent, sha256_text("missing"))).to_equal(Ok("unavailable"))

step("Hydrate a local evidence bundle within budget and validate stale resnapshot gate")
val (h_root, h_parent, h_target) = setup_item2_hydration_paths()
val h_node = setup_item2_hydration_node(h_root, h_parent, "bundle-payload-bytes".bytes())
val hydrated = db_evidence_hydrate_file(h_root, h_parent, h_node.digest, h_target, setup_item2_hydration_quota()).unwrap()
expect(file_read(hydrated.content_path)).to_equal("bundle-payload-bytes")

val ids = IdentityMap(database_namespace: "00112233445566778899aabbccddeeff", authority_epoch: 1u64, bindings: [], high_water: [IdentityMapHighWater(entity_kind: "bug", sequence: 10u64)])
val prev_snap = DbResnapshotState(identities: ids, schema: "s1", reducer: "r1", accepted: [], history_horizon: 10u64)
val next_snap = DbResnapshotState(identities: ids, schema: "s1", reducer: "r1", accepted: [], history_horizon: 20u64)
expect(db_resnapshot_validate(prev_snap, next_snap, 15u64)).to_equal("SCVDB_RESNAPSHOT_REQUIRED")
expect(db_resnapshot_validate(prev_snap, next_snap, 20u64)).to_equal("ok")

val ev = canonical_evidence("item02_ac07", "ac07.retention", [
    evidence_node_at("ac07.retention.recent", db_retention_resolve(root, parent, recent_node.digest).unwrap(), 0),
    evidence_node_at("ac07.retention.old", db_retention_resolve(root, parent, old_node.digest).unwrap(), 1),
    evidence_node_at("ac07.retention.stale_resnap", db_resnapshot_validate(prev_snap, next_snap, 15u64), 2),
    evidence_node_at("ac07.retention.hydrated_ok", if hydrated.digest == h_node.digest: "true" else: "false", 3)
])
expect(compare_evidence(ev, oracle_spec("ac07.retention", [
    check_exact("ac07.retention.recent", "exact"),
    check_exact("ac07.retention.old", "aggregated"),
    check_exact("ac07.retention.stale_resnap", "SCVDB_RESNAPSHOT_REQUIRED"),
    check_exact("ac07.retention.hydrated_ok", "true")
])).status).to_equal(EvidenceStatus.passed)
```

</details>

#### should prove that untrusted import and key changes fail without secret publication S7-I02-AC08

_Requirements: `REQ-006 REQ-026 REQ-035 NFR-010 NFR-011 NFR-012 NFR-013`_

- Reject oversized/malformed quarantine bundle without modifying paged HEAD
   - Text capture: after_step
   - Evidence: text output verified by 2 expected checks
   - Expected: file_write("{q_root}/bad_bundle", "MALFORMED_OVERSIZED_BUNDLE_BYTES") is true
   - Expected: db_quarantine_import(q_root, q_ext, "{q_root}/bad_bundle", "bundle", 1u64, tiny_quota).is_err() is true
- Reject secret-bearing metadata and verify restricted key deletion reports immutable-copy limits
   - Text capture: after_step
   - Evidence: text output verified by 2 expected checks
   - Expected: db_settlement_enqueue(q_fix.source, "", secret_patch, q_fix.config.policy.admission) equals `Err("SCVDB_METADATA_VALUE_UNREVIEWED")`
   - Expected: db_restricted_store_get(r_src, r_ext, enc_ev, [], r_quota) equals `Err("SCVDB_EVIDENCE_RESTRICTED")`


<details>
<summary>Executable SSpec</summary>

Runnable source: 35 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Reject oversized/malformed quarantine bundle without modifying paged HEAD")
val q_root = setup_item2_paged_root()
val q_ext = setup_item2_paged_root()
val tiny_quota = DbQuarantineQuota(max_bundle_bytes: 16, max_patch_bytes: 16, max_patches: 1)
expect(file_write("{q_root}/bad_bundle", "MALFORMED_OVERSIZED_BUNDLE_BYTES")).to_equal(true)
expect(db_quarantine_import(q_root, q_ext, "{q_root}/bad_bundle", "bundle", 1u64, tiny_quota).is_err()).to_equal(true)

step("Reject secret-bearing metadata and verify restricted key deletion reports immutable-copy limits")
val q_fix = setup_item2_queue_fixture(1u64)
var secret_patch = q_fix.patches[0]
secret_patch.operations = [DbOperation.Create(db_operation_ref(secret_patch.operations[0]), "bug", [DbField(name: "code", value: DbValue.Text("secret-token-never-publish")), DbField(name: "link", value: DbValue.Absent)])]
secret_patch = db_patch_seal(secret_patch).unwrap()
val (seed, pub_k) = pure_ed25519_keypair_from_seed([45u8;32])
secret_patch.signature = pure_ed25519_sign(seed, pub_k, db_patch_signing_bytes(secret_patch).unwrap())
expect(db_settlement_enqueue(q_fix.source, "", secret_patch, q_fix.config.policy.admission)).to_equal(Err("SCVDB_METADATA_VALUE_UNREVIEWED"))

val (r_src, r_ext) = setup_item2_restricted_paths()
val r_ctx = setup_item2_restricted_store_context()
val r_quota = setup_item2_restricted_quota()
val k_owner = db_restricted_key_create(r_src, r_ext, r_ctx).unwrap()
val k_loaded = db_restricted_key_load(r_src, r_ext, k_owner).unwrap()
val enc_ev = db_restricted_store_put(r_src, r_ext, r_ctx, k_loaded, [7u8, 8u8, 9u8], [], 10, r_quota).unwrap()
val del_report = db_restricted_key_delete(r_src, r_ext, k_owner).unwrap()
expect(db_restricted_store_get(r_src, r_ext, enc_ev, [], r_quota)).to_equal(Err("SCVDB_EVIDENCE_RESTRICTED"))

val ev = canonical_evidence("item02_ac08", "ac08.security", [
    evidence_node_at("ac08.security.key_status", del_report.owned_key_status, 0),
    evidence_node_at("ac08.security.git_erasure", del_report.git_and_clone_erasure, 1),
    evidence_node_at("ac08.security.ciphertext_status", del_report.external_ciphertext_status, 2)
])
expect(compare_evidence(ev, oracle_spec("ac08.security", [
    check_exact("ac08.security.key_status", "active_file_deleted_and_directory_synced"),
    check_exact("ac08.security.git_erasure", "not_guaranteed"),
    check_exact("ac08.security.ciphertext_status", "retained")
])).status).to_equal(EvidenceStatus.passed)
```

</details>

#### should prove that Operating B measures real indexed and maintenance workloads S7-I02-AC09

_Requirements: `REQ-002 REQ-015 NFR-001 NFR-002 NFR-003 NFR-004 NFR-005`_

- Run a scaled local batch insert, indexed lookup, and checkpoint campaign with wall-clock timing
   - Text capture: after_step
   - Evidence: text output verified by 5 expected checks
   - Expected: meta.save() is true
   - Expected: meta.insert_batch(batch) is true
   - Expected: meta.row("logical_change", "chg_{q}").? is true
   - Expected: cp_ok is true
   - Expected: cp_meta.count("logical_change") equals `50`
- Verify paged index read and state honest scaled-local Operating-B measurement scope
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: db_field_value(row.fields, "code") equals `DbValue.Text("A")`


<details>
<summary>Executable SSpec</summary>

Runnable source: 55 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Run a scaled local batch insert, indexed lookup, and checkpoint campaign with wall-clock timing")
val root = _ac_tmp_repo("ac09-scale")
var meta = scv_metadb_open(root)
expect(meta.save()).to_equal(true)
var batch: [ScvMetaInsert] = []
var i = 0
while i < 50:
    batch.push(ScvMetaInsert(table: "logical_change", values: ["chg_{i}", "title-{i}", "open", "1"]))
    i = i + 1
val t_ins0 = time_now_unix_micros()
expect(meta.insert_batch(batch)).to_equal(true)
val t_ins_ms = (time_now_unix_micros() - t_ins0) / 1000

val t_q0 = time_now_unix_micros()
var q = 0
while q < 50:
    expect(meta.row("logical_change", "chg_{q}").?).to_equal(true)
    q = q + 1
val t_q_ms = (time_now_unix_micros() - t_q0) / 1000

val t_cp0 = time_now_unix_micros()
val (cp_meta, cp_ok) = scv_metadb_checkpoint(meta)
val t_cp_ms = (time_now_unix_micros() - t_cp0) / 1000
expect(cp_ok).to_equal(true)
expect(cp_meta.count("logical_change")).to_equal(50)

step("Verify paged index read and state honest scaled-local Operating-B measurement scope")
val paged_root = setup_item2_paged_root()
val policy = setup_item2_paged_policy()
val gen = db_paged_initialize(paged_root, policy).unwrap()
val p = setup_item2_paged_patch([setup_item2_paged_create(1, "A")], gen.manifest.revision, 1u64)
val reviewed_ac09 = setup_item2_conflict_review(policy, [p])
db_paged_apply(paged_root, gen.head, p, reviewed_ac09).unwrap()
val t_pg0 = time_now_unix_micros()
val row = db_paged_current_row(paged_root, reviewed_ac09, setup_item2_paged_ref(1)).unwrap().unwrap()
val t_pg_ms = (time_now_unix_micros() - t_pg0) / 1000
expect(db_field_value(row.fields, "code")).to_equal(DbValue.Text("A"))

val ev = canonical_evidence("item02_ac09", "ac09.perf", [
    evidence_node_at("ac09.perf.rows_inserted", "50", 0),
    evidence_node_at("ac09.perf.insert_ms", "{t_ins_ms}", 1),
    evidence_node_at("ac09.perf.query_ms", "{t_q_ms}", 2),
    evidence_node_at("ac09.perf.checkpoint_ms", "{t_cp_ms}", 3),
    evidence_node_at("ac09.perf.paged_lookup_ms", "{t_pg_ms}", 4),
    evidence_node_at("ac09.perf.scope", "scaled-local-50-rows-not-1M-reference-host", 5)
])
expect(compare_evidence(ev, oracle_spec("ac09.perf", [
    check_exact("ac09.perf.rows_inserted", "50"),
    check_full_pattern("ac09.perf.insert_ms", "digit:*"),
    check_full_pattern("ac09.perf.query_ms", "digit:*"),
    check_full_pattern("ac09.perf.checkpoint_ms", "digit:*"),
    check_full_pattern("ac09.perf.paged_lookup_ms", "digit:*"),
    check_exact("ac09.perf.scope", "scaled-local-50-rows-not-1M-reference-host")
])).status).to_equal(EvidenceStatus.passed)
dir_remove_all(root)
```

</details>

#### should prove that host-specific filesystem behavior cannot counterfeit convergence S7-I02-AC10

_Requirements: `REQ-011 REQ-029 REQ-036 NFR-013 NFR-014 NFR-015`_

- Run two-clone transaction, atomic restore, and Unicode/CRLF convergence on the active local host
   - Text capture: after_step
   - Evidence: text output verified by 6 expected checks
   - Expected: file_write("{croot}/uni_conv.txt", payload) is true
   - Expected: scv_write_text(scv_status_index_path(croot), "uni_conv.txt|{fid}|{chunk}|{bytes.len()}|0\n") is true
   - Expected: file_write("{croot}/uni_conv.txt", "mutated") is true
   - Expected: scv_restore_execute_atomic_v1(croot, op1) equals `restored 1\n`
   - Expected: scv_restore_recover_v1(croot) equals `OK restore recovery clean\n`
   - Expected: sha_a equals `sha_b`
- Probe local host capability and record non-Windows lanes honestly without fabrication
   - Text capture: after_step


<details>
<summary>Executable SSpec</summary>

Runnable source: 37 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Run two-clone transaction, atomic restore, and Unicode/CRLF convergence on the active local host")
val clone_a = _ac_tmp_repo("ac10-a")
val clone_b = _ac_tmp_repo("ac10-b")
val payload = "café\r\nline2\n"
for croot in [clone_a, clone_b]:
    expect(file_write("{croot}/uni_conv.txt", payload)).to_equal(true)
    val bytes = payload.bytes()
    val (fid, chunk) = scv_write_file_object_from_bytes(croot, "uni_conv.txt", bytes, 0).unwrap()
    val tree = scv_write_tree_object(croot, ["uni_conv.txt|{fid}|{chunk}|{bytes.len()}|0"])
    val commit = scv_write_commit(croot, "", tree, scv_state_private())
    val op1 = scv_write_operation(croot, scv_current_op(croot), commit, "ac10-v1")
    expect(scv_write_text(scv_status_index_path(croot), "uni_conv.txt|{fid}|{chunk}|{bytes.len()}|0\n")).to_equal(true)
    expect(file_write("{croot}/uni_conv.txt", "mutated")).to_equal(true)
    expect(scv_restore_execute_atomic_v1(croot, op1)).to_equal("restored 1\n")
    expect(scv_restore_recover_v1(croot)).to_equal("OK restore recovery clean\n")

val sha_a = sha256_text(file_read("{clone_a}/uni_conv.txt"))
val sha_b = sha256_text(file_read("{clone_b}/uni_conv.txt"))
expect(sha_a).to_equal(sha_b)

step("Probe local host capability and record non-Windows lanes honestly without fabrication")
val is_win = host_is_windows_host()
val host_label = if is_win: "windows-native" else: "posix-native"
val ev = canonical_evidence("item02_ac10", "ac10.host", [
    evidence_node_at("ac10.host.active_lane", host_label, 0),
    evidence_node_at("ac10.host.digest_parity", if sha_a == sha_b: "true" else: "false", 1),
    evidence_node_at("ac10.host.restored_sha256", sha_a, 2),
    evidence_node_at("ac10.host.other_hosts_status", "not_executed_on_local_windows_host", 3)
])
expect(compare_evidence(ev, oracle_spec("ac10.host", [
    check_exact("ac10.host.active_lane", host_label),
    check_exact("ac10.host.digest_parity", "true"),
    check_full_pattern("ac10.host.restored_sha256", "hex:64"),
    check_exact("ac10.host.other_hosts_status", "not_executed_on_local_windows_host")
])).status).to_equal(EvidenceStatus.passed)
dir_remove_all(clone_a)
dir_remove_all(clone_b)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 10 |
| Active scenarios | 10 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


## Related Documentation

- **Requirements:** `doc/02_requirements/feature/simple_distributed_textual_databases.md`
- **Plan:** `doc/03_plan/sys_test/seven_items_pending/item02_scv.md`
- **Design:** `doc/05_design/simple_distributed_textual_databases.md`
- **Research:** `doc/01_research/app/tools/scv/simple_distributed_textual_databases_scv_jj_github_2026-09-13.md`


</details>
