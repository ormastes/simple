# A9 — local release-path orchestrator validation observation

The workspace contains `bin/release/x86_64-unknown-linux-gnu/simple-orchestrator`, a 26,095,456-byte dynamically linked ELF with BuildID `e4c019d83e0f5b4dc85adf8a542dd5ecde26b3c5` and SHA-256 `ca0399d2d55d24d319631349756e7947a70ae8606cc9c6d5455f8377c379c720`. No matching build/installation receipt was found in the pinned release documentation; its source/compiler lineage and package identity remain unverified. This is a local release-path binary observation, not qualification of an installed SDK or a release promotion.

On Linux x86_64, three exact repository fixtures were exported from `1becf872baa1f738e77175b531c8bef239f25b7c` to a temporary local directory and passed to the actual binary's `validate` command (15-second timeout per command). No remote endpoint, enrollment, grant issuance, container execution or mutation was requested. The fixture revision is not a claim about the binary's source. Retained [SDN receipt and outputs](../../../08_tracking/evidence/a9_local_orchestrator_validation_2026-12-09/receipt.sdn):

| Fixture | Exit | Observed structured result |
|---|---:|---|
| `echo_deployment.sdn` | 0 | `schema-valid`, 1 resource, source digest exactly matching fixture SHA-256 |
| `selector_mismatch.sdn` | 1 | `rejected`, `selector_template_mismatch`, `spec.template.metadata.labels`, line 13, column 13 |
| `duplicate_key.sdn` | 1 | `rejected`, `duplicate_key`, `metadata.name`, line 6, column 5 |

All three stderr streams were empty. Every result explicitly reports `authorized: false` and `referencesResolved: false`. This verifies only actual schema validation/refusal at this observed binary; it does not qualify plan resolution, reservation/signing, host submission, reconciliation, rollback, or CLI/web parity. Combine only with the separately scoped [native rootless Podman observation](../../../08_tracking/evidence/completion_a9_native_podman_session_2026-12-09.md), not as one end-to-end operation. A9 remains open until the same admitted installed producer demonstrates the live authenticated workflow.
