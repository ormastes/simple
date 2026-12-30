# Feature Requirements — Universal Installer, Service Lifecycle & Deferred Updater

- **Feature:** `universal_installer_service_lifecycle`
- **Contract Version:** `install.simple/v1`
- **Plan Reference:** [simple_universal_installer_plan.md](../../03_plan/release/1.0.0/simple_universal_installer_plan.md) §§2.1, 4.3–4.6, 6.1–6.2

| ID | Requirement | Verification |
|---|---|---|
| `REQ-UNI-INST-001` | Typed `InstallIntentV1`, `InstallPlanV1`, `InstallReceiptV1`, `InstallErrorV1` contracts with domain-separated SHA-256 digests and strict SDN codecs rejecting empty/invalid IDs, path traversal (`..`, `\`, leading `/`), control bytes, unknown fields, and mismatched digests. | `intent_v1_spec.spl`, system spec |
| `REQ-UNI-INST-002` | `InstallProviderV1` transaction-rooted bounded staging with plan/apply/verify/rollback/remove/recover over durable SDN receipts and journal state, rejecting path escapes, stale plan digests, oversized payloads, and foreign ownership. | `provider_v1_spec.spl`, integration & system specs |
| `REQ-UNI-INST-003` | `ServiceKeyV1`, `ServiceBindingV1`, `ServiceViewV1`, `ServiceStateV1`, and `ServiceSupervisorKindV1` contracts with version-independent stable key IDs and strict SDN codecs. | `service_contract_v1_spec.spl`, system spec |
| `REQ-UNI-INST-004` | `ServiceProviderV1` lifecycle (`observe`, `reconcile`, `set_enabled`, `start`, `drain_stop`, `deregister`, `recover`) with durable per-key state, foreign-unit preservation, idempotent double-deregister, and native unit renderers (systemd, launchd, FreeBSD `rc.d`, Windows SCM, SimpleOS init). | `service_provider_v1_spec.spl`, integration & system specs |
| `REQ-UNI-INST-005` | `WebDeploymentV1` and `WebRouteSnapshotV1` contracts with deterministic hostname/prefix normalization, cross-tenant collision detection, and reserved `/management/` & `/boot/` path guards. | `web_deploy_contract_v1_spec.spl`, system spec |
| `REQ-UNI-INST-006` | `WebDeployEngineV1` CAS route-snapshot engine staging hidden generations, rejecting stale revisions/collisions/reserved paths, rolling back only when observed revision matches, and undeploying one tenant without affecting shared server or sibling tenants. | `web_deploy_v1_spec.spl`, integration & system specs |
| `REQ-UNI-INST-007` | `SemVerCoreV1` numeric SemVer 2.0.0 parser & ordering comparison, `UpdateCandidateV1`, `UpdateNoticeStateV1`, `UpdateDecisionV1`, `UpdateSurfaceV1`, terminal-control stripping, and owner action labels. | `update_contract_v1_spec.spl`, system spec |
| `REQ-UNI-INST-008` | `UpdateCoordinatorV1` implementing Launch A -> Launch B -> Launch C deferred update flow (zero network wait before readiness, 24h cadence, 7-day snooze, `SIMPLE_NO_UPDATE_NOTIFIER=1` opt-out, CAS notice claim, exact skip-version scope, interactive-stderr-only CLI notice, sanitized GUI model) plus hardened `desktop/updater.spl`. | `update_coordinator_v1_spec.spl`, integration & system specs |
