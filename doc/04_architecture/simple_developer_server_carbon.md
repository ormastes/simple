# Carbon Architecture v1 — Simple Developer Server

**Status:** Approved Carbon Redesign (`release/1.0.0`, `2026-12-09`)
**Replan Reference:** [simple_developer_server_carbon_review_replan_2026-12-09.md](../03_plan/release/1.0.0/simple_developer_server_carbon_review_replan_2026-12-09.md)

## 1. MDSOC+ Component & Trust Topology

```mermaid
flowchart TD
  CLI["DevHub CLI / Caret / Browser SWAs"] --> HTTP["HostedSwaRouterV1 & HTTP Loopback/TLS"]
  CLI --> SSOD["ssod + Identity Federation Gate"]
  HTTP --> SSOD
  HTTP --> CAT["OperationCatalogV1 + DevHubConnectorHostV1"]
  CAT --> AUTH["devhub_project_authorize_v1 (Realm/Project)"]
  AUTH --> MSH["ManagedServiceHostV1 (6 Component Kinds / 6 Interceptors)"]
  MSH --> PROJ["Project Owners: Tracker / Wiki / Caret Trace / Journal"]
  MSH --> SCVO["SupervisedScvQueueServiceV1 & OrchestratorControlServiceV1"]
  MSH --> FMAIL["HostedFileServiceV1 & HostedMailServiceV1"]
  MSH --> COLLAB["HostedMessengerGatewayV1 & HostedMeetingControlV1"]
  SCVO --> WORKER["Enrolled Host Worker / GitHub Topic Publisher"]
  OPS["IsolatedRestoreCoordinatorV1 (13 Owners)"] --> PROJ
  OPS --> FMAIL
  OPS --> COLLAB
```

## 2. Carbon Pack & Closure Boundary

- **Binary Ownership:** `src/app/dev_server/` compiles as standalone application `simple_dev_server` (shipped tool #26). Zero files are added to `src/app/cli/main.spl` or `src/compiler/**`.
- **Reused Library Packs (`config/build/carbon_lib_packs.sdn`):**
  - `simple_common`: SDN (`value`, `encode`, `strict_v1`), `crypto.sha256`, `archive.ustar`, `contracts.security.authority_v1`.
  - `simple_nogc_sync_mut`: `archive.zip` (pure-Simple ZIP), `io.file_ops`, `io.dir_ops`, `io.tcp`, `io.time_ops`, `security.ssod`, `security.web.bff_v1`, `daemon_sdk`, `service`.
- **Reused App Owners:**
  - `app.devhub.project_authority_v1` (realm-bound admission)
  - `app.devhub.operations_checkpoint_v1` (legacy 8-owner ustar bundle codec)
  - `app.scv.gateway_publish_queue_v1` (`64`-job / `16`-attempt queue model)
  - `app.mail_server.delivery_state_v1` (per-recipient SMTP phase state machine)

## 3. Managed Component & Transaction Isolation Rules

1. **Uniform Interceptor Pipeline:** Every local and remote invocation enters `ManagedServiceHostV1.invoke_component` and runs `[auth_admission, concurrency_budget, transaction_boundary, domain_handler, commit_and_outbox, audit_and_result]` in exact order.
2. **Single-Owner Transactions:** A transaction opened for owner `A` rejects component invocations targeting owner `B` (`TX_CROSS_OWNER_FORBIDDEN`). Cross-owner workflows emit outbox events after local commit and reconcile asynchronously.
3. **SWA Metadata & Traversal Boundary:** `HostedSwaRouterV1` blocks `..` path traversal and refuses HTTP access to `META-SWA/*` (`403 SWA_META_NOT_PUBLIC`).
4. **Credential Domain Separation:** Web transports cannot invoke raw SCV host workers (`WEB_RAW_WORKER_FORBIDDEN`). Hosted `ssod` deployments forbid deterministic fixture seeds (`SSOD_FIXTURE_SEED_FORBIDDEN_IN_HOSTED_MODE`).
5. **Egress-Paused Restore:** `IsolatedRestoreCoordinatorV1` refuses worker release until all 13 owner watermarks match, stale sessions/tickets are invalidated, derived indexes are rebuilt, and uncertain outbox items are reconciled.
