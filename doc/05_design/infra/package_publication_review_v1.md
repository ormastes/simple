# Package publication review input v1

The bounded review validator and its focused SSpec are implemented. Runtime
qualification and admission integration remain pending.

`review_package_release_request_v1` consumes request envelope bytes, reviewed
official namespace ledger bytes, and authenticated
GitHub provider evidence containing current canonical repository URL and stable
owner/repository IDs. Public structs alone are not evidence. The caller must read
the namespace from its pinned reviewed ledger and obtain provider observations
through trusted authentication; never copy these authorities from the proposal.
The schema matches the existing child `simple-registry-namespace/1` record and has
no invented status field. Current owner/repository IDs must equal the reviewed
binding, so transfers require administrator reauthorization. Renames need an
explicit reviewed URL binding update; no punctuation/login ownership inference.

The reader accepts at most 2 MiB envelope, 16 KiB namespace and the existing
1 MiB release sidecar profile, with strict depth/node budgets. It validates exact
envelope/proposal keys, prepared/unverified state, SHA-256 canonical proposal ID,
official registry/package namespace binding and exact repository/tag/asset URL.
It reconstructs the release sidecar from canonical SDN with either no LF or one
terminal LF, selected only by the bound raw digest and length, then invokes the
existing release decoder. Exactly one full variant may match selected archive
SHA-256 and length. The reviewer receives the selected variant, every declared
artifact, the reconstructed sidecar bytes, the location and the outstanding
evidence. Every declared artifact needs its own exact-byte evidence before the
release can enter a signed snapshot.

This is review preparation only. Untrusted authors can recompute proposal hashes;
those hashes do not authenticate them or remote archive bytes. The ledger and
provider evidence prove only their independently supplied reviewed binding. Remote
exact archive/sidecar acquisition, immutable tag/source provenance, embedded
manifest/integrity and runtime qualification, current moderation and admission,
and signed snapshot publication remain required. No approval/published status,
file writes, credentials, network or install/activation effects are produced.

Focused regression: `test/01_unit/app/pkg/publish_request_review_spec.spl` covers
both exact LF representations, provider owner transfer/repository mismatch,
envelope request-ID tampering, selected digest mismatch and full variant mutation
against the bound sidecar. Execution evidence is pending; no compile claimed.
