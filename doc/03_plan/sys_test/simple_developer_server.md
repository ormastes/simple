# System Test Plan — Simple Developer Server

**Feature:** Simple Developer Server & Managed Service Server (`REQ-SDS-001`..`REQ-SDS-014`)
**Executable Specs:**
- `test/01_unit/app/dev_server/policy_and_swa_host_spec.spl`
- `test/01_unit/app/dev_server/managed_service_and_journal_spec.spl`
- `test/01_unit/app/dev_server/collaboration_and_restore_spec.spl`
- `test/02_integration/app/dev_server/devhub_scv_orch_files_mail_integration_spec.spl`
- `test/03_system/app/dev_server/feature/simple_developer_server_e2e_spec.spl`

## Coverage Matrix

| Suite | Focus | Negative Controls |
|---|---|---|
| `policy_and_swa_host_spec.spl` | SDN policy parsing, canonical `META-SWA/descriptor.sdn` write/read, legacy `webapp.sdn` read-only fallback, SWA mount & asset/controller dispatch | Duplicate conflicting descriptors (`SWA_CONFLICTING_DESCRIPTOR`), `META-SWA/` HTTP read (`403`), `..` traversal, missing CSRF, oversized body |
| `managed_service_and_journal_spec.spl` | 4 `.spk` shapes, 6 component kinds, 6-stage interceptors, 4 tx modes, staged drain/rollback, checksummed journal + torn-tail recovery, ACL-first keyset index | Cross-owner tx propagation (`TX_CROSS_OWNER_FORBIDDEN`), stale singleton/partition generation, incompatible cursor revision |
| `collaboration_and_restore_spec.spl` | Messenger room writer/fan-out/gap cursor/revocation, Meeting E2EE/recording/moderator revoke/cascade, `1.2M` / `1,000` scale qualifier, 13-owner isolated restore | Socket-only/multi-room scale rejection (`QUALIFICATION_EVIDENCE_INCOMPLETE`), E2EE+recording refusal, unpaused-egress restore refusal |
| `devhub_scv_orch_files_mail_integration_spec.spl` | Cross-surface operation parity, `ssod` key gate & 7 federation profiles, reauth account link, Tracker/Wiki/Caret, SCV post-crash reconcile, Orchestrator plan/apply, Files multipart, Mail post-DATA `Uncertain` | Hosted fixture-seed refusal, email-only link refusal, web raw SCV worker refusal, stale controller generation, retention delete block, relay denial |
| `simple_developer_server_e2e_spec.spl` | Full §14 First End-to-End Demonstration across all 14 `REQ-SDS-*` requirements | Cross-project denial, duplicate SCV topic prevention, membership revocation removing chat/recording/file access |
