# Signed snapshot publication write planner

Status: publication planner and hosted readback with native Windows diagnostic
evidence. Public hosting and end-to-end installation still need qualification.

The Windows diagnostic from `8f31d2a6f31` passed exact replay with no
activation, same-generation conflict and rollback refusal, and rejection of
tampered signatures and invalid approval scope. Its executable SHA-256 is
`de27e1cd43775e91a0493a0441d2f7ef9916ac8a0a1d4306a65fafeecb6885b2`.
This run used native assertions derived from the SSpec scenarios.

`plan_package_snapshot_publication_v1(unsigned, signed, approval, current)`
consumes the existing unsigned export and detached signer result, an independently
authenticated exact approval/scope, and authenticated current durable state. It
reuses the signer's complete preflight without signing: canonical hashes/paths,
reachable policy/shards/sidecars, variants, locations, signing roles and keys all
retain their existing validation. Every detached signature is separately matched
to its exact request and verified with the scoped public key. The ordinary client
snapshot verification boundary is exercised as well. Missing, extra, duplicated,
misbound or invalid signatures fail; there is no unsigned fallback.

The supported client route must be explicitly ContentAddressed. Fixed
snapshot.ed25519 requires coordinated changes to a mutable pair and is refused.
The signer's root signature, identified internally as snapshot.ed25519, becomes
the immutable `objects/sha256/<snapshot-sha256>.ed25519` object required by that
client route. Exact versioned snapshot bytes are also retained under its `.sdn`
digest path. Shard signatures, sidecars, shard documents and policy documents
remain immutable dependencies. No fixed mutable signature alias is written.

The plan has three ordered responsibilities for the authenticated writer:

1. Apply each immutable put with CreateOrVerifyIdentical semantics. An existing
   path must contain the exact expected bytes; never overwrite a conflicting
   object, repack metadata or reinterpret a put success as verification.
2. Establish every require_verified_present entry by exact length and SHA-256
   readback at the intended serving location. This includes both signature and
   metadata objects. Keep old referenced immutable generations available.
   Verify the serving profile too: Sdn means application/sdn and DetachedEd25519
   means application/octet-stream, with no Content-Encoding/transfer transforms.
   The immutable-set digest binds those media requirements. A host unable to
   serve the current client's strict metadata HTTP profile is unsupported.
3. Only after those prerequisites, execute the single conditional activation:
   put the exact snapshot.sdn bytes and next durable head using
   VerifiedDependenciesAndCompareExchange semantics. Recheck authenticated
   approval, current state and trusted time before commit; do not activate after
   its signed expiry. The plan is not an ordinary unconditional PUT permission.

`verify_hosted_package_snapshot_dependencies_v1` provides the read-only
hosting check between these steps. The caller supplies a preselected client
binding with the same registry and role keys as the independent approval.
The verifier rebuilds the signed plan, then reads its immutable set from that
exact HTTPS endpoint using the client transport. Each response must match its
required media type, byte length and SHA-256. The reader requires status 200,
explicit `Content-Length`, `Connection: close`, and identity bytes with no
`Content-Encoding`, `Transfer-Encoding`, or redirect. Qualify the selected
provider's actual serving responses before enabling public installs. A
detached signature's filename uses the digest of its signed document. Its
verification uses the digest of the signature bytes. A single monotonic
budget covers planning and reads, and each request is capped at the bounded
client deadline.

Run this check after immutable writes. The check returns the verified plan
for the hosted publisher, which still owns the fresh authorization, expiry
and compare-and-exchange checks immediately before advancing the pointer.

After the protected writer commits, call `verify_hosted_package_snapshot_pointer_v1`
with the reviewed signed export, authenticated approval and state, and the same
client binding. It rebuilds the signature-verified plan, reads `snapshot.sdn`
from the configured HTTPS endpoint, verifies its exact length and digest, and
then checks the expected detached signature at the snapshot's content-addressed
path. A second pointer read detects an observed newer or stale pointer during
the signature read. All reads and planning share one monotonic deadline. Exact
signature-byte verification binds the served signature to the signature already
verified by the planner. The result records observation only and mutates neither
the client's rollback state nor the published registry. Treat a failure after
commit as uncertain externally served state requiring reconciliation; do not
reverse or blindly repeat the pointer write.

For a Linux HTTPS server backed by the existing protected publication roots,
`package_hosted_local_publication_approval_bytes_v1` extends the same local
approval authority. It binds the original local approval digest and a fixed
local-tree provider profile, concrete HTTPS host, port, IPv4 connection address,
metadata path, content-addressed route and bounded readback timeout. The
operator must independently confirm the approved origin serves the selected
public root, then provision the exact canonical bytes under the same private
approvals directory keyed by their SHA-256. Local-only approval bytes cannot
authorize hosted mode. `publish_package_snapshot_locally_hosted_v1` reuses the
existing root ownership, lock, immutable puts and pointer CAS path. It checks
remote immutable objects before final approval/current-state/expiry checks and
the local commit, then confirms the public pointer/signature after commit. A
post-commit readback error returns `CommittedNeedsRecovery`. Ordinary local-only
publication retains its original approval encoding and filesystem-only behavior.

Hosted qualification still requires an independently selected/provisioned
operator origin, approved signing trust, and a real provider TLS/framing round
trip. This mode supports a protected Linux local tree served by an explicitly
approved host; an unrelated storage service needs its own supported writer
implementation and approvals. No origin is inferred from development
configuration. Test both preactivation immutable
readback and postactivation pointer readback against the approved host, including
missing/corrupted dependencies, stale pointer, expiry before CAS, and replay;
then verify live publisher admission, moderation, and installation. The added
step-based local SSpec exercises pointer path, digest, signature reference and
binding refusals. The local writer SSpec checks distinct approval bytes for
hosted mode/path/timeout and refusal of a local-only approval before filesystem
writes. Native SSpec and live provider verification remain pending.

The plan is ordinary data. The publisher must obtain it from this check in
the same operation and rely on immutable serving storage to preserve the
checked dependencies through activation. The publisher controls object
writes and pointer activation. Hosted deployment must demonstrate that the
serving endpoint exposes these exact bytes.

A native Windows diagnostic built from `59e1c9d931a` passed the six
SSpec-derived cases for endpoint and signature path selection, malformed
references, exact body verification, HTTP framing, and refusal of a mismatched
role key. Its executable SHA-256 is
`eddc92566ac4c24b3d6083bf8301faa8b0c4be19e5c3a1a311193b7ad7dc4e3a`.
The diagnostic used local response fixtures. The configured provider still
needs a real HTTPS readback.

The CAS expectation includes registry, generation, snapshot digest, policy
revision, denial-content digest and the canonical immutable-object-set digest.
That set digest binds all dependency paths/lengths/hashes, including the exact
signature bytes. Uninitialized requires verified absence and genesis generation1.
Existing generations may advance monotonically; a delayed/conflicting job fails
CAS instead of replacing newer state. Denial changes require a higher policy
revision. The same generation is idempotent only when the complete expected head
and immutable set agree. An exact replay has no activation operation, but retains
dependency verification/repair puts; it does not prove remote objects still exist.

The writer must provide a real atomic authority for the head/pointer transition,
or a separately reviewed durable coordination/recovery protocol. Two unrelated
database/object-store writes or a best-effort read-then-PUT are insufficient.
Providers lacking the required CAS capability must refuse this plan. Deployment
destination credentials and registry-root binding come from trusted configuration,
never from package locations, a project-relative directory or public structs.

Approval/current-state structs and an approval receipt hash are not provenance.
The caller must authenticate them independently and approve the exact export and
role keys. A planner cannot check live revocation, reserve a generation, update
client trust or establish publication privileges. No secret key is accepted or
returned. Installability here means complete, signed metadata and the supported
client fetch routes under the chosen trust binding; policy may still deny an
individual package, and artifact availability/runtime qualification is separate.

Focused SSpec constructs real signatures using public RFC8032 test seeds in the
test harness only. It checks immutable root-signature placement, all dependency
paths and the sole activation put; reconstructs metadata for the actual pure
client install planner; and covers replay, rollback, same-generation conflicts,
policy-revision conflicts, signature/path corruption, changed documents and the
unsupported fixed-signature route. These cases remain unrun in this lane; no
competing native build or remote mutation was started.

### Hosted serving-base preflight

The shared approval/readback preflight refuses ambiguous doubled separators.
Explicit local TLS fixture profiles remain usable without granting them live
public qualification. It proves the selected HTTPS base
can form both the public pointer and longest content-addressed signature route
under the bounded HTTP target contract before any immutable write or request.
The syntactic check does not attest that the origin actually serves the
approved root: operator-provisioned approval and real TLS readback remain
mandatory. Both readback entrypoints reject an invalid base even if role keys
match. Offline tests cover refusal before the signed-plan or transport path.
