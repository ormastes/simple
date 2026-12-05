# Pure registry release admission evidence adapter

Status: source-authored proposed-admission preparation. No durable admission,
signing, publication, provisioning or end-to-end registry completion is claimed.

`prepare_release_admission(PackageReleaseAdmissionInputV1)` re-runs the existing
request/namespace review, pins its request and exact namespace bytes to a
protected review scope, and binds stable GitHub owner/repository IDs. For every
artifact declared by the reconstructed exact release sidecar it requires both
an exact-byte receipt subject and a qualified-runtime receipt subject matching
the full selection, source commit and sidecar length. Receipt roles, hashes and
explicit UTC freshness are checked. No publisher `approved`/`identity_verified`
claim grants authority; requests must retain the existing unverified proposal
state. Missing, duplicate or conflicting variant evidence fails closed.

The existing immutable GitHub observation validator runs for every variant,
binding the same published immutable release, tag commit, stable repository IDs,
asset ID, URL, uploaded state, exact digest and length. Metadata observations
alone are insufficient: independently authenticated exact-download and runtime
qualification receipt subjects are separate required inputs. The adapter does
not fetch bytes, authenticate GitHub responses or verify receipt signatures.

Current typed policy must match the protected registry/snapshot/generation/
revision scope and remain unexpired at the explicit trusted clock. Every variant
is checked against package, publisher, version and digest denials. Unknown policy
kinds fail closed. There is no fabricated already-admitted release shard.

`release_admission_catalog_sha256_v1` defines a canonical, bounded projection of
the caller's complete existing admitted exports. The protected scope must pin
that digest independently; computing it from publisher-supplied rows does not
establish authority. Each prior sidecar and location binding is validated before
projection. The same package/version cannot change publisher, kind or sidecar
bytes. Exact same bytes/locations return AlreadyAdmittedSameBytes; adding variants
or changing locations requires a separate explicit authority/profile. Canonical
projection ordering makes input catalog and receipt-arrival ordering irrelevant.

The result contains canonical SDN proposal bytes, their digest, a NewRelease or
AlreadyAdmittedSameBytes disposition and a complete PackageReviewedReleaseExport
for the existing snapshot exporter. The record status is always proposed. The
caller must not rewrite an existing admission merely because a new idempotent
proposal has a newer review/timestamp; its durable writer decides the no-op.

Mandatory caller trust boundary:

- Obtain the review scope from independently authenticated administrator/reviewer
  authorization for this exact request, namespace, source, current policy and
  publisher. The namespace ledger currently has provider IDs but no independent
  registry publisher ID; protected review supplies that stable principal.
- Authenticate provider observations to their requested GitHub endpoints and
  receipt, enforce bounded strict parsing, and retain trustworthy observation time.
- Authenticate successful exact-byte and qualification receipts, extract their
  subjects/profile/time, and verify the review authority accepts that qualification
  profile. Public Trusted* structs and valid digest strings are forgeable data.
- Enforce publishing rights and publish-only suspensions in that authorization
  authority: the current shared policy wire type models install denials only.
  This adapter must not be advertised as implementing all future moderation.
- Supply the complete durable catalog base and authenticated current policy.
  A registry with no initial trusted snapshot/policy needs a separately approved
  bootstrap; the adapter provides no default root or synthetic genesis policy.
- Recheck current authority and CAS the catalog/policy base before durable
  create-once admission. Pure preflight cannot prevent a concurrent decision or
  reserve the generation. Signing must receive an independently approved exact
  export/scope and distinct protected role keys; publication remains separate.

Bounds: at most256 variants,1024 prior releases,16MiB retained prior sidecar
bytes, the existing request/sidecar/provider limits,2048 denials and1MiB output
proposal. No whole package payload is retained. Sidecar and location validation,
pure SHA, canonical SDN and provider identity logic reuse their current owners.

Focused SSpec covers complete per-variant evidence, order determinism, receipt
role/subject/freshness failures, current policy denials including a non-selected
variant, publisher self-approval refusal, immutable conflict, exact-byte replay,
catalog-base omission and separately authorized location changes. Execution
evidence includes a native Windows diagnostic from overlay `937c84ed34f`,
binary SHA-256
`2ddbdefc9c7ad875ddfc5aeba4ef794255c1d9afb1cb7e0f97a99b0056c1bfb5`.
It passed all nine admission scenarios using the SSpec fixture inputs and
native assertions. The SSpec runner, durable writer and live admission still
have separate verification requirements.

### Shared install-denial record contract

The signed policy decoder, unsigned snapshot exporter and protected release
preflight now run the same typed denial-list validator. Each record requires
a bounded nonempty reason without control characters, the canonical package
identity or stable publisher identifier, an exact semantic version where
applicable, and a lowercase artifact digest for digest records. Duplicate
kind/subject/version keys are refused, even when their reasons differ.
The validator preserves valid record bytes and distinct version subjects.
It establishes no reviewer identity, publisher privilege, or live approval.

The admission scope rejects invalid current policy before it evaluates variant
receipts. The snapshot export acceptance case binds actual canonical policy
SDN bytes to a fixture snapshot reference and checks matching export/decode
behavior. Run the following with the admitted source-matched FullCLI:

- `test/01_unit/app/pkg/registry_snapshot_export_spec.spl --assert-ran`
- `test/01_unit/app/pkg/registry_release_admission_spec.spl --assert-ran`

These new cases remain authored and unexecuted until that compiler is
available. The earlier native diagnostic does not qualify these changes.
Publish-only suspensions and durable authenticated admission remain an
independent authority concern.

### Protected catalog transition planning

`plan_release_admission_transition_v1` re-runs full evidence validation against
an independently supplied catalog base, copies the validated catalog, and
appends only a newly admitted release. An exact replay returns an unchanged
catalog digest, never a duplicate. The complete proposed successor is checked
again by the existing catalog digest owner (including bounds and immutable
publisher bindings). The typed plan returns both base and successor hashes and
the actual successor rows for the protected writer/exporter. A stale base is
rejected; the plan is not a durable CAS, signed decision or authorization token.
The protected writer must still hold and recheck the current catalog, policy,
namespace and provider authority before committing the exact successor; no
private storage or provider writes are introduced by this API.

The modern admission SSpec includes real fixture transitions for new admission,
exact replay, stale base refusal and an admitted successor exported by the
existing unsigned snapshot owner. Execute the same focused admission spec with
an admitted source-matched FullCLI and `--assert-ran`. Authored cases are not
native proof; the durable transaction and actual provider registration remain
open.

### Exact catalog persistence bytes and authority isolation

The digest owner `release_admission_catalog_bytes_v1` returns the exact
canonical projection bytes, including the terminal newline; the existing
`release_admission_catalog_sha256_v1` hashes precisely those bytes. The
transition now carries the exact successor bytes rather than requiring a
storage adapter to reconstruct the digest preimage. They do not contain the
sidecar bodies: the protected ledger must retain those immutable objects and
bind their exact lengths/digests before a commit. A single-registry protected
preflight rejects an existing row bound to any other registry even when the
caller supplied the matching catalog digest. The general digest utility still
supports review of all bounded, internally valid rows; it grants no authority.

The actual durable writer is blocked until the admission source ledger has a
protected read/conditional-write provider that holds the same mutation
boundary for current namespace ownership, current policy and catalog revision.
`registry_local_publication` operates on the separately approved signed
snapshot deployment, while `registry_state` is the client rollback floor.
Neither lock authorizes mutation of the admission ledger. A second private
file or lock would not make a concurrent moderation decision atomic. Do not
invent a source authority or independently accept a proposed catalog digest.
The new tests reproduce exact successor projection/replay and foreign-registry
refusal; execute the focused modern SSpec when the source-matched FullCLI is
admitted. No durable transaction or native qualification is claimed here.
