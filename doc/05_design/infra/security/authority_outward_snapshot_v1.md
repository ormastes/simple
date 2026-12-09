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
accessible maps tamper-proof or authorize their transfer. The separate
unmerged SSOD live-session verifier must use the snapshot owner on
its outward success path once integrated, and the trusted DevHub
admission/permit owner must not expose an underlying canonical record.
No change to those active drafts is included.

## Actual native fixture

`test/fixtures/security/authority_outward_snapshot/main.spl` constructs
synthetic sessions and refresh families within a local owner. It asserts
all nine returned session values and eight returned family fields match
the canonical initial/current record. It then writes every outward field,
including nested identity wrapper values and consumed-token array entries,
and checks the local mutation actually happened before asserting all
stored authoritative values remain unchanged. It exercises create and
getter, issue and rotation, client/token refusals, replay family
revocation, session revocation/epoch, prior snapshot retention and
post-revocation refusal. No production keys or credential material.

The fixture must execute successfully with an actual admitted native
producer. A failed mutation expression, unintended alias, or unsupported
constructor/array behavior is an explicit compiler/ownership prerequisite,
not successful isolation. This draft has no native run or broad
qualification yet.
