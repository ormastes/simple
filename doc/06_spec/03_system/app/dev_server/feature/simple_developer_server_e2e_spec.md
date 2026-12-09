# Simple Developer Server End-to-End Qualification — Scenario Manual

**Status:** `AUTHORED` (manual mirror of [simple_developer_server_e2e_spec.spl](../../../../../test/03_system/app/dev_server/feature/simple_developer_server_e2e_spec.spl))
**Source SHA-256:** `bde8af5f329ac726f2c4d429f922372c56a0acffe2e109869801569afb31110f`
**Requirements Covered:** `REQ-SDS-001`, `REQ-SDS-002`, `REQ-SDS-003`, `REQ-SDS-004`, `REQ-SDS-005`, `REQ-SDS-006`, `REQ-SDS-007`, `REQ-SDS-008`, `REQ-SDS-009`, `REQ-SDS-010`, `REQ-SDS-011`, `REQ-SDS-012`, `REQ-SDS-013`, `REQ-SDS-014`
**Plan, Architecture & Design:** [simple_developer_server_carbon_review_replan_2026-12-09.md](../../../../03_plan/release/1.0.0/simple_developer_server_carbon_review_replan_2026-12-09.md) · [simple_developer_server_carbon_v1.md](../../../../04_architecture/simple_developer_server_carbon_v1.md) · [simple_developer_server_carbon_design_2026-12-09.md](../../../../05_design/simple_developer_server_carbon_design_2026-12-09.md)

## Purpose

End-to-end system manual for the Simple Developer Server Section 14 demonstration: hosted `ssod` key provisioning, SWA mounting, SDN/JSON capability discovery, defect creation, reproducer upload, Wiki revision edit, Caret SSpec linkage, Orchestrator fix execution, SCV crash/reconcile producing a single GitHub topic, cross-surface reopening, project chat & meeting revocation, and 13-owner isolated restore.

## Audience

Release managers, DevHub/Caret/SCV/Orchestrator/Collaboration engineers, and deployment operators.

## Scope

Covers all 14 `REQ-SDS-*` requirements end-to-end across `src/app/dev_server/` and integrated `release/1.0.0` owners.

## Assumptions and Preconditions

- [developer_server_policy_v1.sdn](../../../../../config/dev_server/developer_server_policy_v1.sdn) is present and valid.

## Primary Workflow

1. Provision hosted keys, mount DevHub SWA, and verify SDN/JSON capability discovery.
2. Execute the Section 14 defect-to-fix-to-SCV-crash-recovery-to-closure workflow.
3. Verify membership revocation removes chat, meeting recording, and attachment access, then execute 13-owner isolated restore.

## Unsupported and Limitations

- Live multi-node 1.2M messenger and 1,000-participant media hardware campaigns remain independently gated by `CollaborationScaleQualifierV1`.

## Scenarios

- **Provisioning, SWA & Capabilities (`REQ-SDS-001`, `REQ-SDS-003`, `REQ-SDS-006`, `REQ-SDS-007`):** Validates policy, verifies non-fixture key entropy, serves `200` from mounted SWA, and emits matching SDN/JSON capability documents.
- **Section 14 Defect-to-SCV-Recovery Demonstration (`REQ-SDS-002`, `REQ-SDS-004`, `REQ-SDS-005`, `REQ-SDS-008`, `REQ-SDS-009`, `REQ-SDS-010`):** Executes authorize -> managed invoke (`rev=1`) -> multipart reproducer upload -> defect/wiki -> failing Caret trace -> Orchestrator fix -> SCV worker crash/restart (`writes=1`) -> verified closure -> passing Caret trace.
- **Revocation & 13-Owner Isolated Restore (`REQ-SDS-011`..`REQ-SDS-014`):** Revokes Bob's membership and confirms immediate `MEMBERSHIP_REVOKED`, `MEETING_RECORDING_ACCESS_DENIED`, and `SHARE_TICKET_REVOKED_OR_EXPIRED`, followed by 13-owner isolated restore.

## Evidence Captures

```text
exec captures:
- policy_ok=true;entropy=true;swa_http=200;sdn=true;json=true
- inv_rev=1;wiki_rev=2;fail_state=failed;orch=applied;scv=published:writes=1;closed=closed_verified;pass_state=verified
- chat=MEMBERSHIP_REVOKED;mtg=MEETING_RECORDING_ACCESS_DENIED;file=SHARE_TICKET_REVOKED_OR_EXPIRED;restore_owners=13;workers=true;spk=service;api=200;cli=true
```

## Verification and Troubleshooting

- Run `sh scripts/check/sspec-score-seed-lane.shs test/03_system/app/dev_server/feature/simple_developer_server_e2e_spec.spl`.

## Generation History

- `2026-12-09`: Authored Section 14 system manual (`AUTHORED`).
