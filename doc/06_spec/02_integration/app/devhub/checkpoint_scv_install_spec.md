# DevHub Operator-Authorized SCV Checkpoint Install & Resume Specification

- **Section ID:** `devhub-checkpoint-scv-install`
- **Source Owner:** [`checkpoint_scv_install_v1.spl`](../../../../src/app/devhub/checkpoint_scv_install_v1.spl)
- **Executable SSpec:** [`checkpoint_scv_install_spec.spl`](../../../../test/02_integration/app/devhub/checkpoint_scv_install_spec.spl)
- **Native Fixture:** [`main.spl`](../../../../test/fixtures/devhub/checkpoint_scv_install/main.spl)

## Purpose and Audience

Verifies DevHub's operator-authorized SCV checkpoint restoration pipeline (A11): dedicated `devhub.checkpoint.restore` permit issuance scoped to a canonical destination repository, durable-intent acknowledgement, signed checkpoint preparation (`devhub_checkpoint_prepare_scv_v1`), SJ-barrier install staging (`db_checkpoint_prepare_install`), journal-head-verified activation (`db_checkpoint_resume_install`), and active readback verification (`db_checkpoint_read_active`).

| Requirement | Scenario | Expected Verification |
|---|---|---|
| `REQ-A11-SCV-CHECKPOINT-INSTALL-001` | Generic `Read`/`Edit` permit, wrong-destination permit, unpermitted principal, channel mismatch, wrong signer, missing page, intent refusal, stale active head | Deterministically rejects (`RESTORE_SCOPE_DENIED`, `scv_restore_denied`, `scv_install_channel_mismatch`, `scv_install_intent_refused`, signature/page/head rejections) with empty `checkpoint-install` store and untouched destination state. |
| `REQ-A11-SCV-CHECKPOINT-INSTALL-001` | Authorized `devhub_checkpoint_prepare_install_scv_v1` | Verifies external metadata pages, prepares bundle, enters `Prepared` phase with active `db_store_checkpoint_barrier == true`, and causes ordinary competing `db_store_commit` to fail with `SCVDB_CHECKPOINT_INSTALL_PENDING`. |
| `REQ-A11-SCV-CHECKPOINT-INSTALL-001` | Mismatched `expected_journal_head`, authorized `devhub_checkpoint_resume_install_scv_v1`, revocation | Preserves barrier on mismatched journal head, installs on matching `journal_head`, clears barrier (`db_store_checkpoint_barrier == false`), confirms `db_checkpoint_read_active` encoded wire bytes equal the signed checkpoint wire, and rejects subsequent revoked session operations. |
