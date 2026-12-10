# AuthorityStore outward snapshot ownership

**Source baseline:** `bd3e4524eda96bf3d5a473f1860ea6dee07ab7f4`.
The prior RBAC native cycle 5 observed an expiry mutation through a
reassigned session record reaching the authoritative value; the linked
fixture copied the record pointer, then wrote the expiry field. The prior
owner `AuthorityStoreV1.create_session` inserted a session object into its
map and returned the same object. Refresh-family creation and rotation
also returned the canonical mutation object. This is an authority-owner
ownership defect, not a new transport or permit interface.

## Contract

The owner must store its canonical session and return a separately
materialized observation. Reconstruct the outer record **and all four
identity wrappers**, preserving exact identity, generation, revision,
expiry, revocation flag and assurance. The new `session_snapshot_v1`
returns the same detached observation for a current lookup; a missing
record is an error. A session observation is not a permit and must
be revalidated against current authority before use. Revocation advances
the original generation/epoch and reconstructs canonical identity fields.

Refresh-family outward observations reconstruct the entire record plus
the consumed-token list. Creation and successful rotation return detached
observations. Mutating transitions first construct a working record from
the canonical family, then publish that record to the owner. Preserve
client mismatch, revoked/missing parent, invalid-token, replay detection,
generation and family-revocation semantics; do not change token generation
or authentication policy. Text fields remain value observations, not
mutable references to record storage.

This is only an outward-method ownership boundary. Direct access to
`AuthorityStoreV1.sessions` or `refresh_families` remains trusted
owner-internal capability; this change does not make the publicly
accessible maps tamper-proof or authorize their transfer. After integrating
PR #15871, both `AuthorityStoreV1.create_issuer_session_v1` (preflight
proposal and returned session) and `ssod_live_session_v1` (on which
`SsodServerV1.verify_access_session` relies) now materialize detached outward
session snapshots through `_copy_session_snapshot_v1` /
`session_snapshot_v1`. Remaining direct readers outside this session/refresh
boundary (`devhub_project_current_session_v1` in
`src/app/devhub/project_authority_v1.spl` and
`AuthorityStoreV1.resolve_external_identity`) are unchanged here.

## Actual native fixture

`test/fixtures/security/authority_outward_snapshot/main.spl` constructs
synthetic sessions and refresh families within a local owner. It asserts
all nine returned session values and eight returned family fields match
the canonical initial/current record. It then writes every outward field,
including nested identity wrapper values and consumed-token array entries,
and checks the local mutation actually happened before asserting all
stored authoritative values remain unchanged. It exercises `create_session` and
`session_snapshot_v1`, `issue_refresh_family` and `rotate_refresh_token`, client/token refusals, replay family
revocation, session revocation/epoch, prior snapshot retention,
post-revocation refusal, `create_issuer_session_v1` (preflight and published session), and `ssod_live_session_v1`. No production keys or credential material.

## Native qualification evidence

- **Tested source:** `8a38b8102b8c9c4aaf2af204dbb3c300bc158c93` (`origin/release/1.0.0` `bb9cd17eda3` + outward snapshot merge, `simple_nogc_sync_mut` `1.31.0`).
- **Admitted Stage 2 producer:** `/home/yoon/dev/simple-completion-m0-build-attempt6/stage3/x86_64-unknown-linux-gnu/stage2-admitted/simple` (SHA-256 `11634635f66634cc8f8f56a6a5667d63ddc17f98282b99c747e570e225c53464`), 2 workers, `--entry-closure --runtime-bundle core-c-bootstrap --strip`.
- **Cycle 1:** build exited `0` (239s, `build.log` SHA-256 `c5b1a651c8641f7616c3f1601b595accd84f0485ee29a55d3f19ed717d8022d7`), probe SHA-256 `b49204635d159535cc329f34451330dab794c3db62a955be3af04b2b3a4f6011`, fixture exited `0` (`run.log` SHA-256 `49d6f51a737667f1c08eb0ad602523145cf486786f6145d0eb297573e9df0efb`, peak RSS `7,040` KiB). Output confirmed all 4 `PASS` lines.
- **Logs:** `/home/yoon/dev/simple-completion-authority-snapshot-native-20261209/cycle1`.
- **Scope:** qualifies detached outward session and refresh snapshots across `AuthorityStoreV1` and `ssod_live_session_v1`; `devhub_project_current_session_v1` and broader full-suite migration remain separate.
