# DevHub project operation authority adapter (A3)

Source requirements: completion plan A3 and the existing
REQ-SEC-PHASE0-AUTHORITY / REQ-SEC-PHASE2-SSOD-SSH security authority
contracts. The existing SSOD authority store owns sessions, revocations and
policy revision; the existing PermissionResolver/CapabilityGate owns
authorization and permit issuance. DevHub owns project binding resolution
and domain operation dispatch. It does not create another session/permit
database.

The new adapter is a check over the current authority store, a verified
transport session identity, an exact project binding from the trusted
resolver, a typed operation and a permit issued by the existing authority.
It rejects wildcard grants and cross-principal, cross-session, cross-realm,
cross-project and cross-operation use. It applies session generation, policy
revision and expiry checks and requires durable intent before a mutation.
Its output records attribution but is not a transferable permit.

The future CLI/browser/agent transport must derive caller identity from
verified transport, never a request body or raw forwarded header. The
project binding and permit must be loaded/issued by their trusted owners.
Call the same adapter within the current authority read/transaction
boundary, before data lookup, indexes, caches, snapshots or mutations.
For a write, the domain writer must validate the expected authority
generation and policy revision at its admission boundary and retain the
durable intent; the validation result alone cannot authorize later work.
There is no network route, remote binding, credential parsing, permit
minting or enforcement against actual project state in this slice.

Executable unit: `test/01_unit/app/devhub/project_authority_v1_spec.spl`.
Standalone native fixture: `test/fixtures/devhub/project_authority/main.spl`.
The fixture uses two synthetic principals/projects and locally created
authority records only. It exercises exact matching, distinct operations,
durability, wildcard, expiry, revocation and revision rejection. Positive
authorization observations are not executed effects.

Remaining A3: connect the actual SSO verified session loader and project
binding resolver, route CLI/web/agent through shared typed commands, apply
the gate to every read/mutation and index/cache/stream surface, enforce
atomic domain admission and audit; qualify authenticated TLS, restart,
two real clients and two real project scopes. The existing read-only
loopback dashboard remains unchanged.
