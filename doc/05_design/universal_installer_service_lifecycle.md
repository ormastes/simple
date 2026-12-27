# Detail Design — Universal Installer, Service Lifecycle & Deferred Updater

- **Feature:** `universal_installer_service_lifecycle`
- **Date:** 2026-12-27

## Module Inventory

| Module | Key Types & Functions |
|---|---|
| `src/lib/common/install/intent_v1.spl` | `InstallOperationKindV1`, `InstallScopeV1`, `InstallTargetKindV1`, `ComponentRoleV1`, `InstallStatusV1`, `RollbackClassV1`, `InstallErrorKindV1`, `InstallErrorV1`, `InstallTargetV1`, `InstallIntentV1`, `InstallPlanV1`, `InstallReceiptV1`, strict validators, domain-separated SHA-256 digests, strict SDN codecs |
| `src/lib/common/install/service_contract_v1.spl` | `ServiceStateV1`, `ServiceSupervisorKindV1`, `ServiceStartModeV1`, `ServiceHealthV1`, `ServiceDrainStatusV1`, `ServiceKeyV1`, `ServiceBindingV1`, `ServiceViewV1`, `ServiceReceiptV1`, version-independent stable ID, strict SDN codecs |
| `src/lib/common/install/web_deploy_contract_v1.spl` | `WebComponentKindV1`, `WebMigrationClassV1`, `WebRetentionPolicyV1`, `WebDeploymentV1`, `WebRouteEntryV1`, `WebRouteSnapshotV1`, hostname/prefix normalization, reserved `/management/` & `/boot/` guard, collision check, strict SDN codecs |
| `src/lib/common/install/update_contract_v1.spl` | `SemVerCoreV1`, `UpdateCandidateV1`, `UpdateNoticeStateV1`, `UpdateDecisionV1`, `UpdateSurfaceV1`, `UpdateCheckOutcomeV1`, `UpdateNoticePayloadV1`, strict SemVer 2.0.0 parse/compare, scoped `@scope/name` package ID validator, ANSI/control stripping, owner action labels, strict SDN codecs |
| `src/lib/nogc_sync_mut/install/provider_v1.spl` | `InstallProviderV1`, `InstallStagedFileV1`, bounded staging, plan/apply/verify/rollback/remove/recover over durable SDN receipts & journal |
| `src/lib/nogc_sync_mut/install/service_provider_v1.spl` | `ServiceProviderV1`, durable per-key state store, foreign-unit preservation, idempotent double-deregister, renderers for systemd (`Type=exec`, `Restart=on-failure`), launchd `.plist`, FreeBSD `rc.d`, Windows SCM SDN, SimpleOS init SDN |
| `src/lib/nogc_sync_mut/install/web_deploy_v1.spl` | `WebDeployEngineV1`, hidden generation staging, CAS snapshot commit, guarded rollback, multi-tenant undeploy |
| `src/lib/nogc_sync_mut/install/update_coordinator_v1.spl` | `UpdateCoordinatorV1`, `UpdateLaunchSnapshotV1`, `UpdatePromptResultV1`, 24h cadence, 7-day snooze, `SIMPLE_NO_UPDATE_NOTIFIER=1` opt-out, CAS claim, interactive-stderr CLI notice renderer, GUI notice model |
| `src/lib/nogc_sync_mut/desktop/updater.spl` | Backward-compatible `UpdateInfo`, `UpdateConfig`, `check_for_update`, `download_update`, `apply_update` (now fails closed instead of raw `chmod +x`), `suggest_update_from_feed` (strict SemVer 2.0.0 + control-byte sanitization) |

## Error Handling

All fallible APIs return `Result<T, InstallErrorV1>` (or `NotSupported` in legacy `desktop/updater.spl`). Corrupt or unreadable cache files in `UpdateCoordinatorV1` degrade safely to no-suggestion (`CorruptCache`) rather than throwing or crashing app startup.
