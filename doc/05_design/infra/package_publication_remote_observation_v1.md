# Independent GitHub release observation matching

Status: AUTHORED_UNRUN; pure review evidence comparisons, not admission.

`validate_github_release_observations_v1` takes a previously reviewed proposal,
the independently reviewed stable GitHub repository binding, an independently
approved exact source commit, and separately collected repository/release/ref
JSON values plus up to eight annotated tag object observations. Public structs
are not authentication. The trusted collector must bind each response to its
requested GitHub endpoint, validate TLS, bound and strictly parse JSON, record
observation freshness, and never source these observations or the approved commit
from the untrusted proposal. This function performs no network, file or CLI work.

Repository ID, owner ID, canonical browser/API URLs and public visibility must
match the reviewed binding. The exact release tag and browser/API URLs must
match the proposal. `draft` must explicitly be false, `immutable` explicitly
true, and `published_at` present. Missing historical/provider fields fail closed.
The release may be a prerelease: immutability is independent of release channel.
The asset list is capped at 1,000 observations and must contain exactly one
requested browser-download URL, with exact asset basename, uploaded state,
positive integer resource ID, repository API URL, size and `sha256:<digest>`.
These are provider metadata assertions; no downloaded bytes are verified here.

The exact `refs/tags/<tag>` observation must identify the same repository. A
lightweight commit ref is accepted directly. Annotated tags require an ordered
chain whose object SHA/API URL matches every preceding reference and ends in a
commit, with no unused observations. At most eight tags are accepted. The final
commit must equal the independently approved full lowercase Git object ID;
`target_commitish` is deliberately not a commit identity and is never trusted.
No signature verification is inferred from an annotation or its mere presence.

The result names the matched release/asset resource IDs and approved commit while
retaining pending exact downloaded archive/sidecar verification, package/runtime
qualification, current moderation/admission, and trusted snapshot publication.
It never grants authorship, reports accepted/admitted/published state, or replaces
the release authority. Sampling provider responses does not itself authenticate
the collector, prove freshness, or establish registry-wide immutable admission.

Official REST field sources checked 2026-12-01:

- [Releases](https://docs.github.com/en/rest/releases/releases?apiVersion=latest):
  release `immutable`, `draft`, tag, assets and explicit SHA-256 digest fields.
- [References](https://docs.github.com/en/rest/git/refs): exact ref and typed
  object SHA/API URL; matching-prefix list responses are not accepted as one ref.
- [Tag objects](https://docs.github.com/en/rest/git/tags?apiVersion=2026-03-10):
  annotated tag SHA and target object type/SHA/API URL.

Focused source fixture `test/01_unit/app/pkg/publish_remote_observation_spec.spl`
covers lightweight/annotated tags, missing annotated evidence, mutable/draft
release refusal, moved tags, wrong digests/sizes, duplicate assets and stable owner
mismatch. Assertions remain authored pending execution by a qualified producer.
