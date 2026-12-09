# A4: revision-checked scoped Wiki write — missing canonical writer

**Status:** source review at `13fc050ba87`; no new write API, repository
mutation, remote publication or runtime qualification. The existing scoped
document reader is not a revision-checked writer.

## Owner and capability review

| Existing owner at baseline | Contract and limitation |
|---|---|
| SPipe `knowledge_scope_resolver_v1.spl:43–47,157–159` | Trusted `KnowledgeScopeMountV1` supplies key, owner ID, opaque revision and wiki root. Its validity check does not establish a repository, target ref, immutable tree identity or mutation protocol. The root may describe a non-Git mount. |
| DevHub `wiki_scope_authority_v1.spl:13–41` and `wiki_document_read_v1.spl:32–55` | Revalidates project Read admission, trusted scope lookup and expected mount revision; reads bounded Markdown beneath the supplied root. It does not atomically advance a mount generation or establish the contents of an immutable Git commit. |
| DevHub `cmd_wiki.spl:564–629` and `wiki_git.spl:193–214` | Existing GitHub-wiki CLI reads page content into an editor exchange file, then writes the cache, stages the Markdown and commits locally. Explicit --push is separate. No owning expected revision is passed from editor admission to the final mutation, and the checked-out cache/index are shared mutable state. Do not wrap this sequence with a preflight HEAD check and advertise it as atomic. |
| DevHub `cmd_wiki.spl:297–328` | Existing Confluence edit passes the observed provider page version to the Confluence update owner. That provider-specific API cannot establish a SPipe local mount revision or a Git ref transaction. |
| SCV `db/git_candidate.spl:128–155,220–274,277–306` | Dedicated settled-tree candidate owner validates its manifest, uses isolated scratch, builds a tree and a single-parent commit; this supplies useful architecture, not admission to mutate arbitrary Wiki paths. |
| SCV `db/git_candidate.spl:341–367` | Candidate publication reconciles and performs a guarded non-force push to the fixed protected settlement ref, with SJ lease exclusion. It is not a local Wiki ref-CAS or mount-generation writer. The receipt-index owner's update-ref at `db/receipt_index_git.spl:163` only deletes its private readback ref. |
| SCV `db/local_apply.spl` | Local apply/resolve operates on the typed SCV DB patch, state head, merge and admission contracts; it does not write arbitrary Markdown in a Wiki mount. |

No compatible existing local Wiki revision transaction was identified in
these owners at this pin. Building a new bare Git writer in the DevHub API
would invent the actual missing canonical owner and a second source of
revision truth. Do not claim a lock, Git ref or SCV lease that the current
scope descriptor does not bind. Existing provider-specific editing remains
separate from this hosted SPipe Wiki work.

## Required canonical writer contract (owning team decision)

1. SPipe Wiki owner defines the trusted write-capable mount and revision
   contract. Bind the canonical owner, scope and current immutable generation;
   a Git-backed mount additionally needs an owner-resolved repository and
   target ref. Other backends need their own equivalent revision transaction.
   Distinguish immutable content generation from policy/authorization revision.
2. DevHub performs immediate project Edit (or distinct WikiPromote) admission
   using verified authority and durable-intent permit, before resolving write
   paths or materializing content. Read grants do not authorize writes.
   Project grants authorize only the matching canonical Project scope, not
   common, organization, user or host scopes. Opaque user selectors may
   identify the intended page and expected revision;
   caller-supplied repository paths, refs, policy or permission are not trust.
3. The actual mount writer validates the page path and bounded UTF-8, creates
   an isolated draft from exactly the expected immutable parent, and computes
   a canonical new generation. For Git, use owner-controlled isolated index
   or equivalent tree construction; no arbitrary shared worktree/index
   mutation. Publish through a guarded atomic comparison of current owning
   revision against the expected revision. Competing updates must not race
   between a preflight check and publication. Before the guarded publication,
   require the owning durable-intent acknowledgment binding canonical project
   and mount, operation identity, expected parent, page and content digest,
   and verified caller. Revalidate current authority/session generation,
   policy revision, permit validity and exact project/mount/operation at
   publication, including after reopening a persisted draft. Refuse
   publication if acknowledgment fails or authority has changed; a stored
   draft is not a deferred grant.
4. A revision conflict returns the current authorized revision and preserves
   both drafts without changing the current authoritative generation. A durable
   success receipt binds owner, old/new revision, exact page/digest, principal,
   operation identity and result, and is observable by the scoped reader.
   If the ref and reader mount are different stores, define their atomic
   observation/recovery contract: readers must not see the new revision with
   old content or vice versa. The local publication path does not imply
   remote publication or normative promotion.
5. Retain the existing scope discovery and explicit promotion requirements;
   rollback/history and stale-index invalidation use the same owning generation.
   Evaluate whether the SCV candidate preparation owner can be deliberately
   extracted/reused under the Wiki writer's authority rather than duplicated,
   without reusing its settlement-specific publication.

## Acceptance on an actual private local repository

Use a separately created private Git-backed Wiki mount once the owning
contract above exists; no production/cache/remote writes.

- Establish an initial immutable revision and two independent drafts of
  the same page, both pinned to that revision. Commit the first through
  the writer, assert exact parent/tree and content; submitting the second
  reports conflict and leaves the first revision/content unchanged.
- Verify the first and conflicting drafts remain available and the owner
  can produce a separately authorized new candidate based on the new
  revision. A repeated equivalent operation uses the same identity and
  cannot silently publish another generation.
- Concurrently submit from the same base; exactly one advances the owning
  generation. Inspect actual repository refs, trees and index/worktree
  state, not only returned status.
- Reject unauthorized/cross-scope or Read-only requests before candidate
  construction; reject stale policy and invalid path/encoding/size. Verify
  no unauthorized generation or path appears in the actual repository.
  Prepare a draft, revoke or expire the caller's permit/session, then
  attempt publication: refuse and assert the actual ref/content unchanged.
  Also refuse a failed durable-intent acknowledgment with unchanged ref.
- Restart after draft construction and after the guarded publication but
  before receipt; recover actual ref/content and reconcile the same operation.
  The scoped reader returns only matching generation and content. Verify
  legacy mutable-cache paths were not touched and no network command occurred.

Record source/toolchain identity, repository object format, exact old/new
revisions, actual Git observations, draft/receipt/reopen evidence, negative
results and owner. No such writer or private concurrent fixture has been
implemented in this documentation-only pass.

## Read-only local Git generation registration

The operator can now register a local bare repository and a full branch ref against the existing project binding and SPipe mount. Each registration binds realm, canonical project ID, repository ID, Wiki owner ID and canonical compatibility mount directory. The registry rejects duplicate project identities, logical domain owners, mount roots and physical repository/ref pairs. Registration and each observation resolve Git’s reported common directory and require its canonical path to match the registered bare repository. The operator owns the configured directory ancestry and keeps its paths stable for the duration of an observation. [Registry](../../../../src/app/devhub/wiki_git_generation_registry_v1.spl)

The request supplies a project selector. The existing binding resolver selects the project in the current realm, and current project Read admission runs before the trusted mount lookup. The registry checks the returned identities and directory before reading Git. It uses the existing isolated Git process owner, disables lazy fetching and replacement objects, and accepts only a direct branch pointing at a commit whose full OID equals the mount revision. The result carries the project scope, logical owners, registered ref, object format and observed commit. A ref can move immediately after observation. [Isolated Git process owner](../../../../src/app/build/trusted_git_process.spl)

The existing directory-backed document reader remains available. This registry observes a Git generation only. An immutable Markdown reader, expected-old publication, durable-intent admission, draft/receipt recovery and reader-visible publication remain open. The private fixture prepares SHA-1 and SHA-256 repositories with distinct project owners and moves one ref externally. It checks exact scope, wrong owner, symbolic and prefix-only refs, stale mount revision and revoked access. Native execution is pending. [Fixture](../../../../test/fixtures/devhub/wiki_git_generation_registry/main.spl)
