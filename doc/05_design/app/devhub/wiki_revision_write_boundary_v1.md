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

The existing directory-backed document reader remains available. This registry observes a Git generation only. An immutable Markdown reader, expected-old publication, durable-intent admission, draft/receipt recovery and reader-visible publication remain open. The private fixture prepares SHA-1 and SHA-256 repositories with distinct project owners and moves one ref externally. It checks exact scope, wrong owner, symbolic and prefix-only refs, stale mount revision and revoked access. [Fixture](../../../../test/fixtures/devhub/wiki_git_generation_registry/main.spl)

#### Native Wiki Git generation registry evidence

- **Tested source:** `593560bb277798ea04d9e762a21e4ca591d2ee26` (identical `.spl`/`.shs` blobs preserved after rebase onto `origin/release/1.0.0`).
- **Admitted Stage 2 producer:** `/home/yoon/dev/simple-completion-m0-build-attempt6/stage3/x86_64-unknown-linux-gnu/stage2-admitted/simple` (SHA-256 `11634635f66634cc8f8f56a6a5667d63ddc17f98282b99c747e570e225c53464`), 2 workers, `--entry-closure --runtime-bundle core-c-bootstrap --strip`.
- **Cycle 1 (`a39fe992a6c`):** build exited 0; runtime panicked at `test/fixtures/devhub/wiki_git_generation_registry/main.spl` because `var invalid = left` aliased `left` under `stage2-admitted` struct reassignment. Fixed by constructing variants via `_row_with(...)`.
- **Cycle 2 (`9ab2a5398a9`):** build exited 0; runtime exited 25 at line 146 because `git rev-parse --is-bare-repository` returns `false` when a bare clone has a redirected `commondir`, so checking `parts[0] != "true"` before `parts[1]` (`--git-common-dir`) returned `wiki_generation_git_unavailable` instead of `wiki_generation_repository_redirected`. Fixed in `_wiki_bare_format` (`src/app/devhub/wiki_git_generation_registry_v1.spl`) and reviewed (`P0=0, P1=0, P2=0`).
- **Cycle 3 (`593560bb277798ea04d9e762a21e4ca591d2ee26`):** build exited `0` (577s, log SHA-256 `6f9a933b6cfa0b5cf44bbff89534742fce52dd451e574c8949fef729aac80017`), probe SHA-256 `b79fa5d4fe07df7edff18cdb0987eff04a04ed13d5b5dd26dd33a0a48283cce0`, harness exited `0` (5s, `run.log` SHA-256 `4fb6b78008356c314a9f73a2fc24c2186cc93d177960382037e6da22d4df3bd5`, probe peak RSS `7,680` KiB). Output confirmed `PASS initial`, `PASS advanced`, and `PASS independently observed both direct refs across the external expected-old advance`.
- **Logs:** `/home/yoon/dev/simple-completion-a4-wiki-generation-registry-native-20261209` (`cycle1/`, `cycle2/`, and Cycle 3 root).
- **Scope:** qualifies read-only direct Git ref observation on Linux x86-64 in the private fixture; page reading, expected-old publication CAS, and installed CLI/web integration remain open.

## Qualified immutable bare-Git wiki page read and CAS write slice

- **Tested commit:** `485437f890246d66db18ed8809d198222c7ef220` (`work/release/completion-a4-wiki-git-page-cas-20261209`, prior to merge onto `release/1.0.0`).
- **Admitted Stage 2 producer:** `/home/yoon/dev/simple-completion-m0-build-attempt6/stage3/x86_64-unknown-linux-gnu/stage2-admitted/simple` (SHA-256 `11634635f66634cc8f8f56a6a5667d63ddc17f98282b99c747e570e225c53464`), `--threads 2 --runtime-bundle core-c-bootstrap --entry-closure --strip`.
- **Cycle 1 (`485437f890246d66db18ed8809d198222c7ef220`):**
  - Native build (`test/fixtures/devhub/wiki_git_page/main.spl`): `BUILD_EXIT=0` (`602s`), `build.log` SHA-256 `f92f33c154dfc4f4db12954056988cf2c2263e03a52d8f311f6868bc37beaf3a`, probe SHA-256 `3a50ba47f98efa0e5cdd313e9f4f1a637f011e5b5925de0cd29e3cd3f238fbeb`.
  - Executed native harness (`bash test/fixtures/devhub/wiki_git_page/run.shs`): `RUN_EXIT=0`, `PEAK_RSS_KIB=7592`, `run.log` SHA-256 `9da4a60eed2e16a30f9ee7ec27b9dd6e651107b204659117de250ac09226393c`.
  - Verified output: `PASS immutable bare-git page reader, isolated drafts, conflict preservation, revocation and SHA-1/SHA-256 checks`, `PASS two-process concurrent bare-git CAS winner verified`, and `PASS concurrent two-process CAS winner=A oid=e6c8e55655d2d4aeea4a1c218490eae27bd8206f08bc6e08f419a046face2939 fsck=clean`.
  - Receipt logs directory: `/home/yoon/dev/simple-completion-w2b-wiki-page-native-20261209/cycle1`.
- **Scope:** qualifies the immutable bare-Git wiki page reader (`devhub_wiki_git_page_read_v1`), isolated draft construction (`devhub_wiki_git_draft_prepare_v1`), durable-intent expected-old CAS publication (`devhub_wiki_git_publish_cas_v1`), receipt recovery/reconciliation (`devhub_wiki_git_reconcile_v1`), SPipe spec/manual (`test/02_integration/app/devhub/wiki_git_page_spec.spl`, `doc/06_spec/02_integration/app/devhub/wiki_git_page_spec.md`), and two-process bare-Git CAS contention + `git fsck --strict` on Linux x86-64; installed CLI/web transport handlers remain open.
