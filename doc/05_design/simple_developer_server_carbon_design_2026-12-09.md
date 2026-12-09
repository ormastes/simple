# Detail Design — Simple Developer Server (Carbon, 2026-12-09)

**Architecture:** [simple_developer_server_carbon_v1.md](../04_architecture/simple_developer_server_carbon_v1.md)
**Policy File:** [developer_server_policy_v1.sdn](../../config/dev_server/developer_server_policy_v1.sdn)

## 1. Module Inventory (`src/app/dev_server/`)

| File | Responsibility | Key Contracts & Error Codes |
|---|---|---|
| `types_v1.spl` | Canonical enums, invocation envelope, health report, audit & outbox structs | `DeploymentProfileKindV1`, `PackageShapeKindV1`, `ComponentKindV1`, `TransactionModeV1`, `ServiceHealthReportV1` |
| `policy_v1.spl` | Fail-closed SDN parser & validator for `simple.developer-server-policy/v1` | Duplicate/unknown scalar rejection, bounded integers, interceptor/owner completeness |
| `swa_archive_host_v1.spl` | Canonical `META-SWA/descriptor.sdn` writer, dual-descriptor reader, hosted SWA router, SSE/WS frame helpers | `SWA_CONFLICTING_DESCRIPTOR`, `SWA_META_NOT_PUBLIC`, `SWA_PATH_TRAVERSAL`, `CSRF_TOKEN_INVALID`, `BODY_LIMIT_EXCEEDED` |
| `managed_service_server_v1.spl` | `.spk` 4-shape manifests, staged generation lifecycle, 6 component kinds, 6-stage interceptor pipeline, 4 tx modes | `TX_CROSS_OWNER_FORBIDDEN`, `STALE_OWNER_GENERATION`, `SINGLETON_LEASE_EXPIRED`, `CONCURRENCY_LIMIT_EXCEEDED` |
| `identity_and_devhub_v1.spl` | `ssod` hosted key guard, 7 federation profiles, reauth account linking, `devhub_project_authorize_v1` wrapper, `OperationCatalogV1`, `DevHubConnectorHostV1` | `SSOD_FIXTURE_SEED_FORBIDDEN_IN_HOSTED_MODE`, `ACCOUNT_LINK_REAUTH_REQUIRED`, `CAPABILITY_UNSUPPORTED`, `REVISION_CONFLICT` |
| `project_services_v1.spl` | `TextualJournalStoreV1`, `AuthorizedIndexViewV1`, `HostedTrackerServiceV1`, `HostedWikiServiceV1`, `HostedCaretTraceServiceV1` | Torn-tail recovery, pre-result ACL filtering, offline alias settlement, verified closure gate, unattempted-planned guard |
| `scv_and_orchestrator_v1.spl` | `SupervisedScvQueueServiceV1` (`ScvGatewayPublishQueueV1`), `OrchestratorControlServiceV1` (`/v1/projects/{p}/plans`, `/operations`) | `SCV_QUEUE_AT_CAPACITY`, `WEB_RAW_WORKER_FORBIDDEN`, `PLAN_DIGEST_MISMATCH`, `STALE_CONTROLLER_GENERATION` |
| `files_and_mail_v1.spl` | `HostedFileServiceV1` (multipart staging, SHA-256 blob commit, ACL/retention), `HostedMailServiceV1` (`MailDeliveryRecordV1` + IMAP UID) | `UPLOAD_PART_INCOMPLETE`, `UPLOAD_ALREADY_FINALIZED`, `UPLOAD_DIGEST_MISMATCH`, `RETENTION_REFERENCED_BY_EVIDENCE`, `RELAY_UNAUTHORIZED` |
| `collaboration_and_ops_v1.spl` | `HostedMessengerGatewayV1`, `HostedMeetingControlV1`, `CollaborationScaleQualifierV1`, `IsolatedRestoreCoordinatorV1` (13 owners + payload map) | `MEMBERSHIP_REVOKED`, `E2EE_RECORDING_CONFLICT`, `QUALIFICATION_EVIDENCE_INCOMPLETE`, `RESTORE_EGRESS_MUST_BE_PAUSED` |
| `spk_service_package_v1.spl` | 3 non-web `.spk` package shapes (`service_manifest.sdn`, `cli_manifest.sdn`, `composition.sdn`) builder & inspector | `SPK_SHAPE_MUST_NOT_BE_WEB_SWA`, `SPK_DESCRIPTOR_MISSING`, `SPK_CONFLICTING_DESCRIPTORS`, `SPK_PATH_TRAVERSAL` |
| `api_router_v1.spl` | Full 9-operation REST/SSE API router (`/v1/projects/{p}/...`, `/v1/rooms/{id}/messages`, `/v1/meetings/{id}/join`) with query stripping & host admission | `CALLER_NOT_PERMITTED`, `WIKI_BASE_REVISION_CONFLICT`, `ISSUE_NOT_FOUND`, `API_PATH_TRAVERSAL` |
| `devhub_client_v1.spl` | Bidirectional `DevHubSimpleServerClientV1` remote HTTP client & typed `OperationCatalogV1` lookup (`CAPABILITY_UNSUPPORTED`) | `CAPABILITY_UNSUPPORTED`, `HTTP_CONNECT_FAILED`, `MALFORMED_HTTP_RESPONSE`, `INVALID_PATH_SEGMENT` |
| `main.spl` | CLI (`status`, `doctor`, `policy-check`, `capabilities`, `swa-inspect`, `spk-inspect`, `client`, `service ...`) & loopback HTTP `--serve` | Binds `TcpListener`, serves `/health`, `/v1/capabilities`, `/v1/{projects,rooms,meetings}/...`, mounted SWA `/app/...`, `POST /v1/invoke`, `403`/`404`/`409`/`413` |

## 2. Canonical Data & State Invariants

1. **SWA Descriptor Precedence:** `META-SWA/descriptor.sdn` (`simple.swa-descriptor/v1`) is canonical. If absent and `META-SWA/webapp.sdn` is present, read falls back with `descriptor_source="legacy_webapp_sdn"`. If both exist with differing normalized content, archive inspection fails with `SWA_CONFLICTING_DESCRIPTOR`.
2. **Staged Generation Lifecycle:** `stage -> validate_deps -> checkpoint -> migrate -> probe -> switch_active -> drain_old`. In-flight requests pin their generation ID until completion; rollback restores the previous active generation without deleting owner data.
3. **Textual Append Journal Format:** Each entry carries `seq`, `revision`, `mutation_id`, `record_id`, `payload`, `sha256`, and `committed` (`COMMIT` marker). Replay scans sequentially, stops at any torn or checksum-mismatched tail, and deduplicates committed `mutation_id`s.
4. **SCV Reconciliation After Crash:** On `lease_reconcile` or `uncertain` post-write outcome, `reconcile_job` inspects observed remote `(topic_ref, observed_oid)` before permitting any retry write: if `observed_oid == candidate_oid`, settles directly to `published` (`1` remote effect total).
5. **13-Owner Restore Manifest:** Preserves all 8 `DevHubCheckpointV1` owners (`devhub`, `wiki`, `tracker`, `messenger`, `mail`, `trace`, `scv`, `orchestrator`) and adds `identity`, `files`, `meetings`, `packages`, and `service_runtime`. Unpausing egress requires `egress_paused == true` during restore, `sessions_invalidated == true`, `indexes_rebuilt == true`, and `uncertain_outbox_reconciled == true`.
