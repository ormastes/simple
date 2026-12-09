# Non-Functional Requirements — Simple Developer Server

**Date:** 2026-12-09

| NFR ID | Category | Target / Constraint | Verification Mechanism |
|---|---|---|---|
| **NFR-SDS-001** | Closure & Pack Purity | `0` new files added to `src/app/cli/main.spl` closure (`<= 1669`) and `0` modifications to `src/compiler/`; `build-carbon-libs.shs --check-versions` passes (`0` cycles). | `scripts/build/build-carbon-libs.shs --check-versions` + `git diff --stat`. |
| **NFR-SDS-002** | Runtime Facade & Safety | `0` direct `rt_env_get`/`rt_process_run*` violations, `0` new `Option == nil` readers, `0` unannotated primitive API regressions, `0` files > 800 lines under `src/app/dev_server/`. | `direct-env-runtime-guard.shs`, `check-nil-option-reader-mix.shs`, `check-primitive-api-added.shs`, `wc -l`. |
| **NFR-SDS-003** | Data Integrity & Determinism | Checksummed append journal recovers torn tails without corrupting committed records; SCV worker recovery produces `<= 1` remote topic effect; SDN canonical by default (`--json` explicit). | `managed_service_and_journal_spec.spl`, `devhub_scv_orch_files_mail_integration_spec.spl`. |
| **NFR-SDS-004** | Messenger Scale Gate (§11) | `1,200,000` distinct authenticated users for 2h, `10,000` sends/s (`200,000` deliveries/s), hot room `100,000` online members; p99 ack `<= 250 ms`, p99 delivery `<= 1,000 ms`, p99 catch-up `<= 60,000 ms`. | `CollaborationScaleQualifierV1` fails closed (`QUALIFICATION_EVIDENCE_INCOMPLETE`) until real distributed receipts meet every bound. |
| **NFR-SDS-005** | Meeting Scale Gate (§12) | Separate `1,000`-publisher interactive and `8+992` webinar qualification; p95 join-to-first-decoded-media `<= 3,000 ms`, p95 audio `<= 300 ms`, `< 1%` frozen frames (`> 500 ms` gap). | `CollaborationScaleQualifierV1` + `collaboration_and_restore_spec.spl`. |
| **NFR-SDS-006** | Security & Isolation | Hosted modes forbid deterministic `ssod` seeds; cross-project lookups, revoked memberships, raw web-to-SCV-worker calls, `META-SWA/` HTTP reads, and unauthenticated email account links fail closed. | `simple_developer_server_e2e_spec.spl` negative controls + native probe. |
| **NFR-SDS-007** | Restore Safety | Isolated restore verifies 13 owner watermarks, pauses external egress, invalidates stale sessions/tickets, rebuilds derived indexes, and reconciles uncertain outbox entries before releasing workers. | `collaboration_and_restore_spec.spl` + `simple_developer_server_e2e_spec.spl`. |
| **NFR-SDS-008** | Spec & Doc Quality | All new/updated SSpecs score `GATE >= 95`, `SCAN >= 95`, `0` blockers, `mirror=current`, and `0` `.spl` files in `doc/06_spec/`. | `sspec-score-seed-lane.shs` + `find doc/06_spec -name '*_spec.spl'`. |
