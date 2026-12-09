# Messenger, Visual Meetings, Scale Gates & 13-Owner Restore — Scenario Manual

**Status:** `AUTHORED` (manual mirror of [collaboration_and_restore_spec.spl](../../../../test/01_unit/app/dev_server/collaboration_and_restore_spec.spl))
**Source SHA-256:** `ba2b776a88c084ce723f56a318d380ee398bfaaf2ad027fd5ba7c9635efed46e`
**Requirements Covered:** `REQ-SDS-013`, `REQ-SDS-014`
**Plan, Architecture & Design:** [simple_developer_server_carbon_review_replan_2026-12-09.md](../../../03_plan/release/1.0.0/simple_developer_server_carbon_review_replan_2026-12-09.md) · [simple_developer_server_carbon_v1.md](../../../04_architecture/simple_developer_server_carbon_v1.md) · [simple_developer_server_carbon_design_2026-12-09.md](../../../05_design/simple_developer_server_carbon_design_2026-12-09.md)

## Purpose

Documents Caret Messenger remote room sequencing, gateway-group fan-out, gap-reporting resume cursors, membership revocation, Visual Meeting E2EE/recording consent and moderator revocation, fail-closed `1.2M` / `1,000` scale gate evaluation, and 13-owner isolated egress-paused restore.

## Audience

Collaboration, conferencing, scale qualification, and SRE restore engineers.

## Scope

Covers `HostedMessengerGatewayV1`, `HostedMeetingControlV1`, `compute_gateway_cluster_nodes_v1`, `evaluate_messenger_scale_gate_v1`, `evaluate_meeting_scale_gate_v1`, and `create_and_verify_13_owner_restore_v1`.

## Assumptions and Preconditions

- Legacy 8-owner `DevHubCheckpointV1` ustar verification runs inside the 13-owner restore flow alongside the 5 extended owners (`identity`, `files`, `meetings`, `packages`, `service_runtime`).

## Primary Workflow

1. Send deduplicated room messages, advance retention floor, verify gap reporting, and revoke a member.
2. Validate meeting E2EE/consent conflict, moderator revocation, `1.2M` cluster node formula, and scale gate rejection/pass cases.
3. Verify unpaused-egress restore fails and egress-paused 13-owner restore succeeds.

## Unsupported and Limitations

- Scale gate validators check submitted distributed measurement structs; full multi-host 1.2M/1,000 hardware campaigns run separately under §§11–12.

## Scenarios

- **Messenger Fan-Out, Gaps & Revocation (`REQ-SDS-013`):** Deduplicates `cmid-1`, fans out to 2 gateway groups, detects pruned gap `1-1`, and blocks revoked user send/read.
- **Meetings & Fail-Closed Scale Gates (`REQ-SDS-013`):** Refuses E2EE+recording, revokes publish/recording access, calculates `38` nodes (`35 + 3`), rejects socket-only `1.2M` claims, and passes valid distributed receipts.
- **13-Owner Isolated Restore (`REQ-SDS-014`):** Refuses unpaused egress (`RESTORE_EGRESS_MUST_BE_PAUSED`) and verifies all 13 owners before releasing external workers.

## Evidence Captures

```text
exec captures:
- seq1=1;dup_seq=1;groups=2;seq3=3;gap=true:1-1;rev_send=MEMBERSHIP_REVOKED;rev_read=MEMBERSHIP_REVOKED
- e2ee=E2EE_RECORDING_CONFLICT;bob_pub=MEETING_PUBLISH_REVOKED;bob_rec=MEETING_RECORDING_ACCESS_DENIED;nodes=38;fake_sock=QUALIFICATION_EVIDENCE_INCOMPLETE;msg_pass=PASS;mtg_pass=PASS
- unpaused=RESTORE_EGRESS_MUST_BE_PAUSED;owners=13;released=true;custom_owners=13;custom_diff=true;empty_err=EMPTY_LEGACY_OWNER_PAYLOAD:wiki
```

## Verification and Troubleshooting

- Run `sh scripts/check/sspec-score-seed-lane.shs test/01_unit/app/dev_server/collaboration_and_restore_spec.spl`.

## Generation History

- `2026-12-09`: Authored unit manual (`AUTHORED`).
