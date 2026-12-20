# DevHub, Identity, Project Apps, SCV, Orchestrator, Files & Mail Integration — Scenario Manual

**Status:** `AUTHORED` (manual mirror of [devhub_scv_orch_files_mail_integration_spec.spl](../../../../../test/02_integration/app/dev_server/devhub_scv_orch_files_mail_integration_spec.spl))
**Source SHA-256:** `f69eac3c529316918e6f677047ac5e34436cddb78e02303d7073929728f2f242`
**Requirements Covered:** `REQ-SDS-001`, `REQ-SDS-006`, `REQ-SDS-007`, `REQ-SDS-008`, `REQ-SDS-009`, `REQ-SDS-010`, `REQ-SDS-011`, `REQ-SDS-012`
**Plan, Architecture & Design:** [simple_developer_server_carbon_review_replan_2026-12-09.md](../../../../03_plan/release/1.0.0/simple_developer_server_carbon_review_replan_2026-12-09.md) · [simple_developer_server_carbon.md](../../../../04_architecture/simple_developer_server_carbon.md) · [simple_developer_server_carbon_design_2026-12-09.md](../../../../05_design/simple_developer_server_carbon_design_2026-12-09.md)

## Purpose

Documents cross-owner integration across `ssod` key provisioning, external federation policies, reauthenticated account linking, `devhub_project_authorize_v1`, `DevHubConnectorHostV1`, Tracker/Wiki/Caret Traceability, `SupervisedScvQueueServiceV1`, `OrchestratorControlServiceV1`, `HostedFileServiceV1`, and `HostedMailServiceV1`.

## Audience

DevHub, Identity, SCV, Orchestrator, File Storage, and Mail maintainers.

## Scope

Verifies composition over existing `release/1.0.0` owners (`project_authority_v1`, `gateway_publish_queue_v1`, `delivery_state_v1`) and failure/recovery paths for Milestones 2–6.

## Assumptions and Preconditions

- External GitHub/Slack/SMTP network endpoints are exercised through local deterministic adapters rather than live internet calls.

## Primary Workflow

1. Exercise hosted `ssod` seed block, reauth link guard, Slack bot separation, cross-project admission denial, and connector loop suppression.
2. Exercise Tracker alias settlement/verified closure, Wiki move-safe IDs, Caret unattempted planned rollup, SCV crash reconcile, Orchestrator fencing/CI replay, Files multipart/retention, and Mail post-DATA `Uncertain`.

## Unsupported and Limitations

- Live remote SMTP/IMAP sockets and real GitHub repository pushes are qualified separately at deployed worker boundaries.

## Scenarios

- **Identity & DevHub Integration (`REQ-SDS-001`, `REQ-SDS-006`, `REQ-SDS-007`):** Refuses fixture seeds in `SingleTeam`, requires reauth before account linking, isolates Slack login from bot grants, enforces `PERMIT_SCOPE_DENIED` cross-project, suppresses webhook loops, and returns `CAPABILITY_UNSUPPORTED` with alternatives.
- **Tracker, Wiki, Caret, SCV, Orchestrator, Files & Mail (`REQ-SDS-008`..`REQ-SDS-012`):** Enforces closure evidence, move-safe `page_id`, `incomplete_planned` Caret rollup, `WEB_RAW_WORKER_FORBIDDEN`, `scv=published:writes=1` on post-write crash recovery, `STALE_CONTROLLER_GENERATION`, CI step skip on replay, `RETENTION_REFERENCED_BY_EVIDENCE`, revoked share ticket denial, `RELAY_UNAUTHORIZED`, `MailDeliveryStateV1.Uncertain`, and monotonic IMAP UIDs.

### Replay a completed SCV job

1. Recover the interrupted publication and confirm exactly one write.
2. Reconcile again as `worker-3` at time 132, after the original lease expires. Expect `replay=NO_RECONCILE_JOB_DUE`. A completed job must remain terminal.
3. Use the [operator guide](../../../../07_guide/app/llm/cs_distributed_workers.md) for separate live gateway checks. This service fixture exercises queue behavior in process.

## Historical captures before the replay assertion

```text
exec captures:
- seed=SSOD_FIXTURE_SEED_FORBIDDEN_IN_HOSTED_MODE;link=ACCOUNT_LINK_REAUTH_REQUIRED;slack=SLACK_USER_LOGIN_MUST_NOT_IMPLY_BOT_GRANT;adm=true;cross=PERMIT_SCOPE_DENIED;loop=LOOP_SUPPRESSED:op-out-1;unsup=CAPABILITY_UNSUPPORTED:bitbucket:wiki.edit:alt=simple_native;ops=9
- close_fail=CLOSURE_EVIDENCE_INCOMPLETE;closed=closed_verified;wiki_same=true;wed_den=WIKI_ACCESS_DENIED;wmv_den=WIKI_ACCESS_DENIED;wed_rev=3;trace=incomplete_planned;web=WEB_RAW_WORKER_FORBIDDEN;scv=published:writes=1;cap_retry=true;cap_err=SCV_QUEUE_AT_CAPACITY;orch_stale=STALE_CONTROLLER_GENERATION;ci=executed/skipped_already_completed;del=RETENTION_REFERENCED_BY_EVIDENCE;dl=SHARE_TICKET_REVOKED_OR_EXPIRED;post_fin_part=UPLOAD_ALREADY_FINALIZED;post_del_fin=FILE_NOT_FOUND;relay=RELAY_UNAUTHORIZED;mail_unc=true;uid=1
```

## Verification and Troubleshooting

- Run `SIMPLE_LIB=src bin/simple test test/02_integration/app/dev_server/devhub_scv_orch_files_mail_integration_spec.spl`.

## Generation History

- `2026-12-20` Added the expected terminal replay result. Historical captures remain unchanged.

- `2026-12-09`: Authored integration manual (`AUTHORED`).
