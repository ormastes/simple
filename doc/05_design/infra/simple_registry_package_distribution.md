# Simple Registry, Package Manager, and Release Distribution

Date: 2026-11-30, Asia/Seoul. Status: user-selected implementation contract;
implementation and qualification remain incomplete. This is the canonical
registry/package distribution design; the earlier package-manager and GHCR
designs remain historical background where they conflict with this contract.

This document preserves the user-selected consolidated architecture and uv
transfer decisions. The source-audit baselines are Simple
`6a7fa7e1b0e97c7b9c0a0cb1ed665c32151953e4` and uv
`2bb590d95c7df940359a2c094f33751a2e307d52` (workspace version 0.13.10).
Those pins describe the supplied audit, not current execution results. Current
adoption targets `release/1.0.0` through a reviewed work branch under explicit
user authorization; this does not widen general maintenance-backport policy.

The public [registry repository](https://github.com/ormastes/simple_registry)
and development submodule landed through [release-line PR #13033](https://github.com/ormastes/simple/pull/13033).
GitHub validated the [sample registration submission](https://github.com/ormastes/simple_registry/pull/2).
The protected-main namespace workflow verified its exact bytes and publisher,
then the registry approved the [greeting namespace](https://github.com/ormastes/simple_registry/pull/4).
The updated registry pin landed through [release-line PR #13116](https://github.com/ormastes/simple/pull/13116).
The sample's public artifact release, signed official catalog and production
distribution are separate gates.

The Windows native preview packed and independently verified a real archive,
bound its digest and length in a release sidecar, and reproduced the reviewed
GitHub registration. A signed offline install activated the exact payload
in a clean store. A repeat preserved the active pointer bytes and write time.
Tampered inputs, signed denials and expired snapshots failed with no active
pointer. The executable manual's interpreter child exited before reporting
passing scenarios. See the
[candidate execution record](../../bug_report/package_manager_candidate_execution_2026_11_30.md).

## 1. Selected decisions and evidence boundaries

| Concern | Contract |
|---|---|
| Initial hosting | GitHub admission/policy repository, trusted CI, static HTTPS reads, publisher-owned Releases for artifacts; OCI/GHCR optional |
| Registry owner | `ormastes` controls official namespace admission, trust roots, moderation and provider policy |
| Client | `src/app/pkg/` is the canonical facade; `simple add/install/publish` and `simple spm` delegate through compatibility adapters |
| Archive | `.spk` distribution is real tar plus gzip with canonical SDN metadata; package algorithms execute in pure Simple |
| Native bundle | Loader SPK1 remains a separate executable/module format and can be an archive payload |
| Platforms | Same logical version, explicitly distinct host/ABI/profile/role/CPU/compatibility variants and digests |
| Release authority | Extend existing version/support/candidate/admission modules; promote admitted exact bytes |
| Performance | Avoid unchanged work, share verified artifacts, bound and overlap work; measure actual stages |
| Growth | Shard metadata/search, federate publisher bytes, track CI/storage/bandwidth budgets; no unlimited-free claim |
| Future server | Stable provider-independent identities and static read contracts survive independent provider switches |
| Compiler | Resolution precedes compilation; no registry network access per source file or ordinary resolved build |
| SPipe | Preserve established source/state/plugin/release conventions; add only an interoperability adapter |

Registration establishes ownership once; every release then admits a small
immutable version/variant/digest record. A publisher's mutable version list is
insufficient registry-wide authority. A pinned submodule is development input,
not the live moderation feed or a prerequisite for installed clients.
`compatibility.package_format: 3` is a lifecycle epoch, not an SPK3 format.
Repacking or changing embedded RC identity changes archive digest and requires
new admission even if compiled payload bytes are reused.

## 2. Existing owners and correctness-first consolidation

The supplied source audit found real Git/path, SDN manifest, storage and receipt
machinery in `app/pkg`; registry dependencies and transitive/frozen/no-op
semantics remain incomplete. Legacy `app/install` and spm installation paths
contain placeholder success; spm range-prefix stripping is not SemVer solving.
Both `app/package.registry` and `app/package/registry` claim a logical registry
namespace, with conflicting HTTP/OCI/cache implementation and stubs. Map actual
imports and dispatch before moving files; retain tested forwarding modules only
where needed. Do not combine directory relocation and new protocol semantics.

Existing pure `common/compress/{gzip,lz4,zstd}` and ZIP implementations are reuse
candidates, not evidence of bounded streaming or package conformance. SimpleOS
text/tab pseudo-tar is not production tar. `common/crypto/sha256.spl` provides
`Sha256StreamV1`; qualify its byte and incremental behavior rather than using
FFI-routed convenience helpers or external hash tools. Preserve real fail-closed
verification and replace empty-digest acceptance/placeholder signing paths.

Before performance work: propagate resolver and I/O errors; install actual
downloaded bytes; replay exact Git commits/registry digests on cache misses;
require trusted expected SHA-256; keep binary bytes out of text conversion;
prove production dispatch; never issue success receipts after failed work.
Publishing distinguishes upload, submission and accepted availability.

SimpleOS registry/portal routes and models are adapters pending exact auth,
binary-safe transactional storage and bounded parsing. Substring token matching
must not authorize production requests. Existing release authority is the base;
the supplied baseline's RC/beta disagreement, Linux-only hosted receipts versus
required Windows/MSVC, publication rebuild/repack/overwrite and forced-tag paths
must be checked against current source and repaired, not copied into new rules.

## 3. Architecture, contracts and repository ownership

```mermaid
flowchart TD
  P[Publisher CI] --> A[Immutable publisher release artifacts]
  P --> Q[Data-only admission submission]
  Q --> V[Trusted ownership, policy and digest validation]
  V --> S[Signed static metadata and policy]
  C[Package client] --> S
  C --> A
  C --> T[Verified staging and durable generation activation]
```

| Boundary | Owns | Excludes |
|---|---|---|
| CLI facade | Parsing, progress, typed results | Independent solver/cache/trust model |
| Package core | Identity, manifest, SemVer, constraints, target, lock and plan | GitHub-specific details |
| Archive/crypto | Binary codec/tar/hash and safe extraction | Namespace/network credentials |
| Registry services | Admission, policy, signed snapshots/search | Execution of submitted applications |
| Providers | HTTP/GitHub/OCI/filesystem/central transport | Alternate mutable identity rules |
| Storage/deploy | Staging, immutable objects, generations, leases, GC | Authorization from filenames |
| Release authority | Version/support/candidate/evidence/promotion | Building during final promotion |
| Build runner | Declared resolved inputs and provenance | Eager provider/catalog initialization |

Shared typed contracts: `RegistryReader`, `SubmissionProvider`,
`PublisherIdentityProvider`, `ArtifactTransport`, `ModerationReader`,
`SnapshotPublisher`, `PackageResolver`, `PackageArchive`, `InstalledState`,
`ActivationTransaction`. Start with static modules and conformance tests, not a
general plugin framework. Basic native install lazily initializes optional OCI,
publisher, portal, diagnostics and build facilities. Shared modules live under
existing declared library owners after consumer mapping.

| Location | Responsibility |
|---|---|
| `config/registry/` | Client defaults, capabilities, explicit development bindings |
| `config/tools/` | Product/version/source/entrypoint/closure/target/qualification inventory |
| `release/` | Existing version/support authority |
| `registry/` | Optional pinned `simple_registry` development submodule |
| Registry `registry.sdn` | Public protocol/capability descriptor and checkout canary |
| Registry `namespaces/`, `packages/` | Stable publisher ownership and admitted release/variant records |
| Registry `policy/`, `trust/` | Append-only moderation and public trust/delegation material; no secrets |
| Registry `config/`, `schemas/`, `fixtures/` | Deployment budgets, versioned contracts and conformance data |
| Registry workflows | Thin trusted orchestration invoking pinned Simple tools |

Generated shards/search belong to owned outputs/static snapshots, not repeated
full catalog commits. Durable admissions remain source authority; history can be
partitioned without changing identities. Parent integration updates `.gitmodules`,
gitlink, root/child ownership, `config/build/submodule_inventory.sdn` and workspace
read/write policy. Record the real full pin; never fabricate it. Ordinary builds
and installs do not initialize the submodule or use `--remote`. An arbitrary
project-relative registry directory cannot become official authority.

## 4. Identity, metadata, locks and publication transactions

Authoritative binding:
`registry_id + namespace_id + name + semver + artifact_variant -> archive_sha256`.
Variant includes kind/role, OS, architecture, ABI/libc baseline, CPU baseline,
profile and compiler/runtime/plugin compatibility. Compiler variants include
`phase_schema + phase`. Attempt identity is provenance, never permission to
admit multiple digests for one variant. URLs, login names, filenames, release/OCI
tags are transport/provider hints. Bind stable GitHub actor/repository IDs;
renames do not change publisher identity, transfers require reauthorization.
Selectors such as `@alice/editor@1.2.0` are independent of dotted module imports.
Unscoped aliases require explicit ownership; no punctuation-derived aliases.

Separate four record families: versioned registration/ownership events;
immutable release manifests (deps, variants, digests, format, provenance,
qualification); signed mutable same-byte locations; append-only moderation.
Official release variant sets freeze at admission; later platform additions need
explicit supplemental admission or a new release, never digest replacement.

The artifact projection of `simple-registry-release/1` contains a `package`
mapping with `registry`, `name`, `version`, and `kind`, and an `artifacts` list.
Each entry carries `sha256`, byte `length`, and the same `artifact`, `platform`,
and `compatibility` groups used by the archive descriptor. The client checks the
sidecar's exact byte length and SHA-256 against the trusted snapshot reference
before decoding. The first reader caps metadata at 1 MiB and 256 artifacts.
The explicit `dependencies` array contains declarations with `registry`,
`name`, `constraint`, `kind`, and `role`. An optional `hosts` list narrows an
edge to exact compatible host triples. An absent list applies to every host.
An empty dependency array represents a leaf. The same metadata decoder
produces typed edges for solving and validates the dependency projection
emitted by the packer. A signed sidecar can declare an edge to another
registry. The solver must independently authorize that registry binding.
Provenance and locations keep their separate record authorities.

The release-shard reader accepts exact signed SDN bytes and a detached Ed25519
signature. Its caller supplies the delegated key, registry/shard identity, and
exact digest from the trusted parent snapshot, plus the recorded generation,
policy floor, and clock. The `simple-registry-release-shard/1` document carries
`registry`, `shard`, `generation`, `policy_revision`, `issued_unix_seconds`,
`expires_unix_seconds`, and up to 512 `releases`. Each release binds its `package`
identity and stable `publisher_id` to the sidecar `sha256` and byte `length`. The reader refuses stale
revisions, changed bytes at the accepted generation, expired documents, and
duplicate references to the requested release. Version enumeration uses the
same signature, digest, rollback and policy-window checks. It filters by exact
package name, requires consistent registry and kind, and rejects repeated
exact versions. This supplies authenticated metadata candidates before any
archive download. A separate resolver applies deterministic SemVer ordering
and compatibility preferences. The signed shard also carries
the mutable `locations` projection per release. Its keys are exact archive
SHA-256 strings and each value supplies the archive byte `length` and an
`https` endpoint. A planned install requires a location for its selected
digest and verifies that the signed lengths agree. During download the
network provider supplies only the connection address. The signed endpoint
determines the TLS hostname, port and request path. A newer signed shard
can move an artifact while preserving its immutable sidecar. The first
transport takes a numeric IPv4 address and uses a single location per
artifact. The parent
`simple-registry-snapshot/1` document uses a separately configured snapshot key.
It carries the registry identity, generation, policy revision, issued and expiry
times, a `shards` mapping of IDs to SHA-256 digests, and a `policy` mapping with
SHA-256 and length. Each child repeats the same generation and policy revision
and expires within the parent window. Authenticate the snapshot once and
resolve each required shard from that pinned map. The client records the
authenticated snapshot and policy revision before looking up the requested
shard, so a missing shard cannot permit a retry against an older generation.

The initial static HTTPS reader uses a configured metadata origin and path
prefix. It fetches `snapshot.sdn` and its 64-byte detached
`snapshot.ed25519` signature, then reads policy, shard and sidecar documents
from `objects/sha256/<digest>.sdn`. The shard signature is served as
`objects/sha256/<shard-digest>.ed25519`. The reader verifies each parent
before using its object references and selects an archive only after checking
the policy and sidecar. Metadata requests require an exact-length HTTP response
framing, with `application/sdn` for documents and `application/octet-stream`
for signatures. Snapshot signature and snapshot bytes must agree even during
deployment of a new generation.

A trusted HTTPS binding can set `metadata.snapshot_signature_route:
content-addressed`. The reader takes SHA-256 over the exact fetched
`snapshot.sdn` and requests its detached signature from
`objects/sha256/<snapshot-digest>.ed25519`. The binding's snapshot key still
authenticates the bytes. The digest only selects a path. This mode has no
fallback to the fixed signature. Existing bindings default to `fixed`, and
offline snapshots retain their two fixed local filenames.

Windows uses the native WinHTTP provider for this bounded GET contract.
The HTTP hostname remains the certificate identity, and the numeric address
is passed as the resolution override. WinHTTP verifies certificates and
disables redirects. It applies request-specific header and byte caps before
the Simple framing reader checks status, media and exact length. The
non-Windows client continues to use the existing pinned-address TLS stream.
[WinHTTP option flags](https://learn.microsoft.com/en-us/windows/win32/winhttp/option-flags)

The initial protocol-1 operator binding is a bounded SDN document with schema
`simple-registry-client-binding/1`. It binds `registry` and `protocol`
to `metadata.endpoint`, `metadata.connection_ipv4`, and separate
`trust.snapshot_ed25519` and `trust.release_shard_ed25519` public keys.
The parser requires lowercase hex for the 32-byte keys. When loading a file,
the caller supplies an explicit absolute path to trusted configuration. The
workspace manifest can select a package source by identity and cannot supply
its trust binding. The HTTPS planner reads the accepted generation, snapshot
digest and policy floor from the managed package state for that registry.
After verifying the snapshot and policy, the planner records the floor before
looking up the specific release. A stale in-flight plan must match the floor
before downloading or reporting that it is already active. Final activation
holds the registry state lock through active-pointer publication. This
serializes activation with acceptance of newer policy. Installed defaults and
automatic address resolution remain integration work. Crash durability of the
state record requires platform qualification.

An explicit absolute `--registry-snapshot-dir=DIR` selects the offline byte
provider with the same trusted binding. It reads the fixed `snapshot.sdn` and
`snapshot.ed25519` files, then selects authenticated metadata and the archive
by digest under `objects/sha256/`. The archive filename is
`<archive-sha256>.spk`. Rooted bounded reads enforce file and path limits.
Snapshot and shard signatures, policy expiry, the persisted rollback floor,
platform compatibility, and the activation transaction apply in both modes.
Missing or expired offline inputs fail locally. An offline client can enforce
known policy only through its current signed lease.

The exact install CLI entry is
`simple pkg install @namespace/name@version --registry=ID --registry-binding=FILE --toolchain-version=FILE`.
The binding and installed toolchain version manifest are explicit absolute
operator inputs. The toolchain manifest provides the compiler ABI and package
epoch. The runtime provides host architecture and libc evidence. The host
decoder accepts only the exact architecture and platform spellings emitted by
the native C and Rust evidence providers; a shared architecture prefix is
insufficient. Linux GNU requires numeric glibc evidence. This wire vocabulary
does not grant release support or qualify a native package. The client
hashes the canonical scoped package name and uses the first two hexadecimal
digits for the shard. The default variant is an app distribution with the
release profile. Compiler installs use `--kind=compiler --phase=N`.
The signed sidecar declares dependencies explicitly. The scoped installer
plans a graph against one pinned snapshot when dependencies are present.
Repeated identical active dependency declarations count against the raw edge
budget, then contribute one canonical graph edge to solving and frozen replay.
The signed sidecar data and digest stay unchanged. Different ranges or host
lists remain distinct declarations, and all active constraints are intersected.
The 128-node limit applies to a selected graph, not to all candidate choices.
The resolver checks the union of selected and active required names before
materializing a larger search prefix. An oversized candidate branch is a
conflict and may backtrack to an eligible smaller version; the hard global
search, work and pending-state budgets remain unchanged. Repeated names do
not inflate the node count, including at the exact bound.
`--registry-lock=FILE` records and replays the selected graph.
`--registry-preference-lock=OLD --registry-lock=NEW` instead treats OLD as a
soft preference source for the same exact root install inputs. OLD must be an
existing bounded valid lock, NEW must not exist, and `--frozen` is prohibited.
The current authenticated catalog, target, policy and constraints determine all
selected bytes; unavailable or incompatible preferences may be abandoned.
The original OLD lock is never overwritten and normal exact replay is unchanged.
The canonical graph lock uses the same single host, profile and package epoch
as ordinary resolution. It refuses mixed selected variants, edges whose host
conditions exclude that host, and compiler dependency edges until an explicit
dependency phase contract is supported. These checks apply both when encoding
and when validating the canonical decoded lock before frozen replay.
`--frozen` requires that absolute lock path before snapshot discovery and uses
the locked variants under the applicable signed policy. The managed activation
receipt records the selected archive digests.
After metadata and policy checks, the artifact TLS host is resolved through
the hosted DNS facade when the selected location uses a hostname. This first
path requires a compatible direct HTTPS response and supports IPv4.

Public read resources are bounded HTTPS GETs: small descriptor, authenticated
trust/snapshot, sparse version shards, complete dependency/target sidecars,
revisioned expiring policy, optional non-authoritative search, immutable artifacts.
Hash the normalized full package identifier for sharding; one versioned library
defines scopes, short names, case, Unicode and encoding. Claim TUF only after
actual standard roles/protocol conformance; preserve required JSON wire data.

Extend the existing SDN lock with schema/source authority, exact graph edges,
registry/package IDs, selected target variants, archive/manifest digests,
immutable Git commits and ABI/capability constraints. URLs are relocatable hints.
Strict frozen requires a matching normalized-input fingerprint, never changes
the lock or resolves latest/branches, and fetches only locked objects. Frozen
may use network; offline is separate. This intentionally differs from uv stale
lock frozen semantics. Current mandatory policy can deny an otherwise valid lock.

Publication validates current ownership/policy and artifact bytes, conditionally
commits against an expected admission revision, generates immutable referenced
objects, verifies uploads, then advances the signed snapshot/timestamp. Delayed
jobs cannot roll back snapshots or bans. Retain old referenced objects while
valid clients need them. Actions concurrency is not a durable queue/CAS; canceled
intermediate jobs require authoritative reconciliation of every accepted record.

### Release admission and snapshot assembly

A publisher request supplies immutable sidecar bytes and proposed asset
locations. Review binds it to the namespace ledger, stable provider IDs, and an
independently approved source revision. A GitHub response can establish
immutable release, tag and asset metadata. The trusted verification job must
also retrieve and hash the exact bytes, validate the package contents against
the sidecar, and associate qualification evidence with each selected variant's
archive digest and host. An administrator's approval binds the same reviewed
request and verification receipts.

The admission writer loads current namespace and moderation state within its
expected source revision. It compares the complete release identity and
variant digest bindings with existing admitted records. An identical retry
returns the existing admission. A conflicting binding fails before committing,
and an intervening policy or namespace decision requires revalidation. The
registry source ledger stores accepted records separately from submissions.
The [release admission evidence adapter](registry_release_admission_evidence_v1.md)
prepares the canonical proposal against those trusted inputs.

The catalog assembler reads one complete admitted revision, preserves earlier
identities and current policy, and projects the accepted sidecars and approved
locations into the existing unsigned exporter. Protected signing independently
approves the export digest and binds both signing roles to that export. The
deployment authority verifies referenced objects and signatures before it
changes the public snapshot. For content-addressed bindings, deploy the signed
export's detached snapshot signature under the digest of its exact document
before replacing `snapshot.sdn`. Retain earlier digest-addressed signatures and
referenced objects through their validity window. This lets a client finish
authenticating the document it already fetched when a publication overlaps its
request. Legacy clients pair two independently fetched fixed resources and
reject any transient mismatch.
The [publication planner](registry_snapshot_publication_v1.md) verifies detached
signatures and supplies the ordered object writes and compare-and-swap inputs
for a protected publisher.
The [Linux filesystem writer](registry_local_publication_v1.md) applies that plan
under an operator-owned lock. It stages immutable dependencies before the atomic
snapshot update. Linux runtime qualification and hosting integration are pending.

## 5. Settings, deployment profiles, publication and governance

Separate embedded registry/root/protocol defaults, user performance preferences,
workspace package/target inputs, administrator restrictions, registry deployment
settings and credential handles. Workspace data cannot weaken mandatory policy.
Reuse typed SDN parsing; conflicting project/package manifest identities fail.
Secrets stay in credential stores/protected CI, not committed settings.

Initial defaults: static HTTP metadata, HTTPS artifacts, embedded trust root,
auto resource-aware download/read/parse/extract/build limits, bounded prefetch,
generation activation, explicit source-build fallback, strict new-install
freshness, known denials always enforced. A 256 MiB standard memory budget is a
tuning starting point, not a measured requirement. No placeholder domain becomes
an official endpoint by appearing in an example.

GitHub profile: provider identity + Git records/PRs + trusted Actions + static
snapshots + publisher Releases + static search. Hybrid: GitHub identity with
central submission/admission and federated artifacts. Centralized: OIDC,
transactional admission/API, object storage, optional search service and CDN.
Select providers independently and reject unsupported capability combinations.
Configuration strings do not implement a service.

Protect registry branches/environments, pin validator/packer versions, scope
signer/deployer credentials, keep root keys offline/protected and narrow online
role authority. Interactive GitHub OAuth/device login needs a registered
integration or explicit provider credential. A publisher workflow token does not
grant separate-registry writes: metadata PRs, restricted App or authorized
submission credentials bridge the boundary.

The public registry's `main` branch now requires one approving review and
dismisses stale reviews. Force pushes and deletions are disabled. The owner
retains the administrator merge path. The read-only intake workflow reports
review evidence before namespace admission. A deployment branch and signing
environment still need their own policies.
[GitHub branch protection API](https://docs.github.com/en/rest/branches/branch-protection)

Registration proves namespace/repository authority via authenticated provider
evidence or challenge bound to registry/package/stable repo ID, key, nonce and
expiry. Organizations need explicit publish permission. Publisher CI uploads
immutable assets and submits data; trusted validation admits before signed
availability. Identical retry is idempotent; same identity/different bytes conflicts.

The publisher-side GitHub preview prepares a data-only registration record
using an explicitly selected GitHub CLI and registry checkout. It checks the
authenticated user ID against the current personal repository owner, requires a
canonical public repository and administrator access, and matches the initial
namespace to the owner's login. The record carries stable owner and repository
IDs. The SHA-256 of its canonical bytes determines its submission filename.
An identical retry reuses the record. The publisher can submit it in a
data-only PR. The registry intake workflow uses a read-only GitHub token and
the trusted base commit. It accepts one new submission file, verifies its
canonical record and exact blob, and looks up the stable GitHub repository
ID independently. The PR author's stable account ID must match the current
public repository owner. A successful run passes the request to moderators.
Organization delegation and admission remain separate work.
[GitHub repository REST API](https://docs.github.com/en/rest/repos/repos#get-a-repository)

CLI target contract (new/extended unless already proved): existing `simple pkg`,
`simple spm`, top-level aliases; `pkg login --provider github`, `register
--repository`, `pack --target`, `inspect --archive`, `publish --channel`,
`publish status --request`, `sync --frozen`, `search --kind`, global install,
update and verify. Publish returns `uploaded|submitted|pending|accepted|rejected`
plus stable request ID; only admission plus public snapshot verification proves
available. Admin commands ban package/publisher, suspend publish, deny digest and
restore a named decision; admin authority is separate from publisher credentials.

| Decision | New selection/search | Exact locked/cached install |
|---|---|---|
| Delist | Hidden normally | Allowed if otherwise permitted |
| Yank | Excluded | Allowed unless separately blocked |
| Quarantine/package ban/publisher all-ban | Blocked, tombstone retained | Blocked |
| Publisher publish suspension | Existing accepted releases remain | Allowed unless separately blocked |
| Digest deny | Exact bytes blocked through aliases/mirrors | Blocked |
| Key revocation | New signatures denied | Historical effect follows explicit compromise policy |
| Restore | New authorized event | Allowed only when every applicable deny is cleared |

Decisions bind ID, monotonic revision, subject/scope/effect, reason, issue/expiry
and authorizer. Preserve names after ban and sensitive evidence separately.
Denials/revocation outrank allow/lock/cache/mirror. Never delete user data or
automatically reinstall. Managed activation/launch may enforce a valid policy
lease; copied binaries/forked clients remain outside that control.

Check policy before solving and activation, refreshing if its generation changed
during long work. Persist known denials and highest accepted revisions; reject
rollback. Strict new installs refuse expired metadata/unsafe clocks. Offline
snapshots enforce known policy with explicit expiry rules and cannot learn new
bans. Signed expiry, not HTTP TTL, bounds adversarial freshness. Scheduled CI
delay can cause expiry; no real-time ban SLA is promised.

The client-side `simple-registry-policy/1` projection carries `registry`,
`revision`, `expires_unix_seconds`, and `install_denials`. Entries identify a
`kind` (`package`, `publisher`, `version`, or `digest`), exact `subject`, and
`reason`. Version denials also require `version`. This is the active denial
projection of the moderation ledger, including resolved restoration decisions.
Staging checks that policy, publisher binding and selected sidecar belong to
the same snapshot, then checks denials before hashing or writing archive bytes.

Untrusted PRs parse bounded declarative records only. They cannot execute app
hooks/generators/expressions, replace validators/workflows/admin/trust data, or
feed privileged jobs executable artifacts. Trusted post-admission validation
reruns against current authoritative state. Allowlist contribution paths and
sandbox even archive inspection; a submitted `approved` field conveys no authority.

## 6. Pure Simple archive, packing and extraction

New labels: `simple-spk-archive/1`, tar container, gzip compression,
`simple-package/1` manifest. Validate magic/profile, not suffix. Existing
gzip/tar layouts have explicit imports; pseudo-tar is rejected. Native
`spk-executable/1` SPK1 preserves Settlement/custom resource RLE/TOML/trailer
semantics pending separate compatibility specification; no silent codec flag reuse.

One typed `PackageManifest` has explicit adapters from project `simple.sdn`, spm
`package.sdn`, SimpleOS and native bundle TOML. Conflicts fail. New archives put
canonical `metadata/package.sdn` first, then integrity metadata, then sorted
normalized payload paths; generated root compatibility manifests must agree.
Fields bind registry/name/version/kind, role/phase schema/phase, format/schema,
host/CPU/libc/minimum-platform/profile, compatibility epochs, source commit,
candidate attempt and producer compiler digest. Never publish placeholder values.
External trusted records carry archive SHA-256 and length; inner integrity tables
hash entries, avoiding an impossible self-containing whole-archive digest.
`metadata/integrity.sdn` is the second member. Its `simple-package-integrity/1`
schema has a `files` mapping from each exact payload path to its lowercase
SHA-256 hex digest. The mapping excludes the two metadata members and must match
the payload's exact path set. The regular-file profile currently limits that
mapping to 8,192 entries and the SDN document to 4 MiB. Staging checks every
digest before creating the private directory.

Implement byte-oriented USTAR and a specified bounded PAX subset; unsupported
records fail. Reuse pure Simple incremental gzip/DEFLATE and SHA-256 candidates
after qualification, with typed completion/error/checksum/length states. Normal
host filesystem/network/syscalls are permitted; wrappers around external tar,
gzip, zip, zstd, Python, ORAS or foreign algorithm functions do not qualify.

Packing consumes a declared built payload closure, validates paths/types/inputs,
streams tar→gzip→SHA, writes immutable archive/sidecars, then clean-installs and
qualifies exact bytes before admission. Keep libraries/resources/licenses/private
helpers; exclude secrets/caches/unrelated outputs by inventory, not whole-tree
guessing. Determinism fixes metadata order, per-entry PAX placement, path sort,
uid/gid/time/modes, canonical SDN, gzip settings/headers/packer version. Volatile
machine paths/times belong in non-identity diagnostics. Deterministic packing
does not prove reproducible compiler binaries. Sign/notarize payloads before pack.

The bounded CLI uses `simple pkg pack --plan=FILE --payload-root=DIR
--output=FILE [--target=TRIPLE]`. A `simple-package-pack-plan/1` document
contains the archive `descriptor` and an explicit `entries` array of
relative paths and numeric permission modes. The packer checks the target
against the descriptor, reads the declared regular files beneath the payload
root, writes the descriptor and generated integrity table first, and
publishes one new archive without replacing an existing file. The result
includes its exact SHA-256 and byte length. This implementation has bounded
buffers and uses USTAR regular members. Streaming and PAX remain rollout work.

With `--release-sidecar`, the same pack command emits a canonical
`simple-registry-release/1` record on stdout after archive creation. It
binds the exact compressed bytes and repeats the descriptor's package
identity, target and compatibility. The descriptor must declare a
`dependencies` array. A dependency-free package declares `dependencies: []`.
The output is the metadata for one packed variant. Registry admission
still authenticates the publisher and verifies the offered bytes.

Extraction rejects absolute/traversing/NUL/ambiguous paths, duplicate destinations,
Windows devices/alternate streams/case collisions, escaping links, device/special
entries and unsupported records. Use destination-relative safe filesystem
operations; string validation before symlink following is insufficient. Bound
compressed/expanded bytes, file count, entry/path sizes, windows, nesting and time.
Distinguish truncation, overflow, checksum, header and codec errors. CRC detects
corruption; trusted SHA-256 binds identity, never CRC/FNV/XXH3 substitutes.
Overlap transfer/hash/decode/extract only in untrusted staging. No hook/executable
or visible object activates before full digest/archive/policy validation.

Gzip remains default; identity/LZ4/Zstd need explicit negotiated capabilities and
independent interoperability/performance qualification. Gzip is sequential;
mandatory complete metadata sidecars avoid payload reads during solving. Byte
ranges can resume raw compressed spool bytes, not arbitrary decoder state.

## 7. Platform products, storage, resolver and installation

Variant selection distinguishes executable host from compiler output target;
OS/architecture from ABI/libc/CPU/minimum platform; runtime/compiler/plugin ABI;
profile/role/accelerator from default payload. Evidence is native, emulated,
build-only or untested; policy decides support. Source-only packages still declare
target dependencies. Mobile/web distribution retains vendor signing/store rules.

For an exact admitted release, select the requested role, profile, and compiler
phase. Filter candidates against the host triple and verified CPU/libc/ABI
capabilities. Prefer explicitly supported CPU baselines in host preference
order, with generic artifacts last. Equal-priority candidates fail selection
with an ambiguity error. Carry the exact identity,
variant, SHA-256, and byte length from selection through staging.

Generate asset names from records, e.g.
`simple-1.0.0-rc.1-phase4-x86_64-pc-windows-msvc-release.spk` and
`simple-mcp-1.0.0-rc.1-stage5-x86_64-unknown-linux-gnu-release.spk`; filenames do
not establish identity/availability. Include discriminators for otherwise colliding
CPU/ABI/role variants; candidate storage retains attempt identity.

Payload locations: public `bin/`, private `libexec/<product>/`, runtime/plugins
`lib/<product>/`, SDK `include/<product>/`, assets/defaults/licenses
`share/<product>/`, receipts/manifests `metadata/`. Reuse existing storage-root
authority. Separate disposable downloads, immutable prepared trees, durable active
and rollback generations, dependency views, build cache and evidence. Active,
rollback and in-progress lease roots survive GC. Never link durable tools to
evictable cache checkouts. Prefer clone→copy; hardlinks require qualified managed
immutability/copy-before-write, not chmod alone. Keep mutable state/config/receipts
outside shared payloads. Qualify Windows in-use/DLL, macOS relocation/signing,
Linux rpath and BSD behavior with real resources/protocols, not version-only smoke.

Install is plan→prepare missing objects→validate→activate. Matching strict lock
bypasses solving; matching intact generation receipt returns a policy-aware no-op.
Nonmatching/missing frozen lock fails before solver. Ordinary solve uses SemVer,
prereleases, transitive constraints, deterministic locked preference and useful
conflicts; implement PubGrub-style incompatibility learning/backjumping, not
prefix stripping/post-hoc duplicate checks. Cycles/target-conditioned dependencies
need real tests. Registry authority never races; only same-digest authorized mirrors
may race. Explicit Git/path sources remain typed. Selected-target solve is default;
explicit universal locks share equivalence-class state, not every hardware tuple.
Multiple native versions require explicit linkage/ABI isolation.

| Cache | Identity and validation |
|---|---|
| HTTP/metadata | Registry/source/auth scope, URL or immutable digest, schema; validators plus authenticated hash/expiry |
| Prepared tree | Archive digest + extraction policy/schema; verified immutable receipt |
| Build | Source/submodules, dependency/toolchain/compiler digests, host/target ABI/profile/features, recipe/declared environment; output provenance |

Version buckets independently of archive format. No global filesystem lock spans
network work. Local edits invalidate via declared content/tree/build inputs,
not manifest mtime alone. Desired-generation fingerprint binds lock/target/features,
installer schema/settings; intact trusted receipt avoids file-by-file rehash and
payload rewrites. Explicit verify/repair rehashes; mutable/untrusted trees require
stronger validation. Preserve user data and unaffected installed objects. Basic
native client startup excludes compiler/portal/formal engines and eager providers.

## 8. Complete uv transfer decisions

These decisions transfer mechanisms, not Python PEP 440/508/wheel semantics or
advertised speed ratios. Status in the supplied audit was largely partial/missing;
the following table is an implementation obligation, not completion evidence.

| ID | Adoption/adaptation |
|---|---|
| UV01 | Small admitted native package entrypoint; lazy optional workers/providers |
| UV02 | Normalize inputs once; reuse valid exact lock, including cold commit/digest replay |
| UV03 | Installed-state add/change/remove delta; retain satisfied payloads |
| UV04 | Policy-aware no-op before HTTP/build/solver initialization |
| UV05 | Compatible admitted binary before explicit source-build fallback |
| UV06 | Complete compatible build-cache key/provenance before backend invocation |
| UV07 | Global verified blob/prepared-tree reuse across environments |
| UV08 | Explicit mutable path/editable semantics with correct source fingerprints |
| UV09 | Sparse per-package versions and dependency/target sidecars; no artifact clone for solve |
| UV10 | Mandatory authenticated Simple sidecar digest, checked before parse/cache |
| UV11 | Replace wheel ZIP-range metadata with sidecars; ranges only raw resume/future negotiated format |
| UV12 | Reused scoped pooled binary HTTP client, credential-safe redirects; HTTP/2 optional |
| UV13 | Fresh-cache/conditional revalidation with signed expiry and source identity |
| UV14 | Compressed metadata with compressed/expanded size caps |
| UV15 | Authority/context-keyed shared in-flight completion, failure and cancellation |
| UV16 | Pure solver separate from asynchronous demanded metadata/preparation |
| UV17 | Demand-prioritized bounded metadata look-ahead, memoization and cancellation |
| UV18 | Adaptive conflict prefetch only after hit/waste measurement; cap queued bytes/jobs |
| UV19 | Separate download/build/install/read limits plus shared memory/FD budget |
| UV20 | Raw spool resume validates range/offset/length/validator and final SHA-256 |
| UV21 | Shared total retry/deadline accounting; throttling without nested multiplication |
| UV22 | Explicit registry binding; race only authorized same-content mirrors |
| UV23 | Tested transitive SemVer propagation, learned incompatibilities/backjumping and explanations |
| UV24 | Stable decision order independent of response timing; valid lock preference and explicit update policy |
| UV25 | Conflict-heavy reprioritization after correctness and graph evidence |
| UV26 | Parse/sort versions once; semantic exact/range binary lookup |
| UV27 | Lazy candidate/version/variant expansion rather than full catalog decode |
| UV28 | Memoize dependencies/version data by metadata digest and target/features |
| UV29 | Opt-in multi-target equivalence classes/shared immutable fork state |
| UV30 | Cached parsed models first; bounds/schema-validated compact local representation after profiling |
| UV31 | Bounded read+decode pool, defer stale decoding pending revalidation |
| UV32 | Tiny parse inline; bounded expensive parse offload and total body/output limits |
| UV33 | Normalize once; measured immutable/interned IDs and compact references |
| UV34 | Independent authority-aware metadata/tree/build schema buckets; unrelated snapshots retain artifacts |
| UV35 | Incremental tar/gzip with bounded inter-stage buffers; parallelize across archives |
| UV36 | Atomically publish complete verified prepared tree and receipt |
| UV37 | Per-digest process lease and in-process single-flight; recheck, cancellation, crash recovery |
| UV38 | Durable payload reference or clone→copy; hardlinks only qualified immutable mode |
| UV39 | Environment-mutable launchers/config/receipts outside shared payload; copy before mutation |
| UV40 | Pin durable installed objects; pruning cannot break app/Git lifetime |
| UV41 | Complete source/build input identity including toolchain, submodules and declared environment |
| UV42 | Compatible binary/build lookup before compiler; distinguish host tools and target libraries |
| UV43 | Critical demanded work first, then size-aware tail reduction without starving small metadata/apps |
| UV44 | Profile native release build, allocation/buffer reuse; optional allocator/LTO/SIMD measured independently |

Precision retained from the audit: uv's 300-entry request channel does not bound
all pending fetch futures; Simple also bounds pending bytes/jobs. uv heuristics
around 5/10/20 attempts and 50-item batches are not Simple constants. Its inspected
resume is invocation-local temporary-file fallback, not persistent cross-command
resume. Its content-addressed extracted-wheel cache is preview-gated; ordinary
archive IDs can be random. Simple mandates published archive SHA-256 independently
of optional tree/per-file dedup. uv clone→hardlink→copy defaults and mutable RECORD
exception inform, but do not override, Simple ownership policy. Its 512 KiB parse
offload threshold, four workers and 8 MiB retained-input budget do not bound total
RSS; nor are its 50-download/four-read/CPU-worker defaults Simple tuning evidence.
`SmallString` wraps shared string storage; no inline-small-string claim is made.

Reuse existing storage roots, SHA stream, codec primitives, CAS publication,
single-flight, bounded HTTP and generation/build machinery only after factoring
compiler-independent contracts. Compiler CAS's array/hex/32 MiB envelope is not a
large-package store; do not raise its cap as a substitute for streaming. Existing
POST helpers are not full pooled GET/HEAD/range transport. Thread/HTTP2/CAS source
presence does not prove the active package path uses it.

Defer per-file dedup, persistent cross-command resume, HTTP cache in-place tail
mutation, universal hardware enumeration, allocator libraries and expensive models
until justified; immutable payload + atomic validator sidecar is the initial
cache strategy. Python bytecode/build-discovery requirements do not transfer.

## 9. Resource model, fast paths and measurement

Separate metadata, artifact, read/decode, parse, extraction, materialization and
build pools under aggregate queued-byte/buffer/connection/FD/worker limits. Do not
hold unnecessary permits while waiting on another pool. Constrained profile uses
few streams, one extract/build, no speculation and optional spool-first; standard
starts with modest separate pools and 256 MiB; CI scales only from measured memory,
CPU/disk behavior and shared host-level admission across clients.

Help/version performs no registry/auth/compiler/catalog work. A current generation
and valid policy lease performs zero solve/transfer/decompress/build/rewrite/pointer
replacement. Expired lease refreshes only necessary small policy/trust data. Warm
prepared store avoids download/decompression; cold exact lock never upgrades.
One dependency update retains unrelated objects; ten same-digest callers share one
producer in the stated lock domain. Build-cache hit spawns no compiler. Ordinary
resolved compilation stays offline.

Benchmark correctness-qualified actual bytes first. Controlled static fixtures:
10/100/1000-node graphs; many-version/conflict/fanout graphs; thousands of variants;
many tiny files versus large binaries; separately cold/warm metadata/blob/tree;
no-op and one-update; native Windows/Linux/macOS/cross-volume fallback; constrained
memory; ten processes/worktrees; interrupted transfer/origin failure; banned cached
objects/stale policy. Real network runs are labeled separately. Record exact source,
binary hash/build profile, hardware/OS/filesystem, policy/cache state and reset/warmup
rules. Measure wall p50/p95, CPU/RSS/allocations, subprocesses, requests/bytes, parsed
metadata, solver/backtracks, prefetch hit/waste, hashed/decompressed/copied bytes,
strategy/rewrites, FD peaks and queue wait. Equivalent workloads are required for
cross-tool claims; no uv speed ratio is an achieved Simple result.

Mandatory identity/bounds/hash/target/auth/transaction checks stay enabled. Full
rehash, fuzz/race injection, broad sweeps and formal checks are budgeted diagnostic
or CI work, not compiler bootstrap/package startup work. Record real regressions
with reproducible fixtures and stage counters; never optimize by skipping checks.

## 10. Compiler/tool release integration and bootstrap

Preserve `release/version.sdn`, `release/support.sdn`, `app/release` and runner/
deployment receipts as their existing authorities. Registry consumes admitted
artifacts, not another editable version authority. Reconcile actual SemVer/channel
and required target evidence before admission; historical names/tags are indexed
only from exact inspected bytes/source/evidence, never silently relabeled.

Phase schema: 1 Rust/Cargo seed; 2 compiler built from seed; 3 recorded self-hosted
lineage; 4 release/debug compiler products; Stage 5 tools built/assembled with
digest-bound qualified producer, not a fifth compiler proof. Translate legacy
labels from evidence. Preserve actual `P3B_BIN` tool producer in phase scripts;
do not require final Phase 4 admission before building tools needed by that same
admission. Compatibility epochs and attempt retries are separate dimensions.

Product inventory covers compiler, minimal pkg client, test runner, build runner,
MCP/LSP servers, runtime/stdlib/SDK, optional backends, independently versioned
T32/CMM products, SPipe adapter and actual other owned apps such as Caret. Each
record binds package/kind, entrypoints, source/version authority, host/target/ABI,
payload closure/settings, compatibility and real qualification receipt. Preserve
npm `@simple-lang/mcp-server` and `@simple-lang/lsp-mcp-server`, T32 versions and
external TRACE32 requirements. Modelable platforms are not supported platforms.
MCP requires actual initialize/tools/list and full relocated resource closure.

The published Windows RC.71 legacy bootstrap asset, SHA-256
`805385cfe6000850f00d4a0c9e9d787d59317b0a7c56ec3283882e23146da545`,
contains 68,020 regular files occupying 1,806,153,700 expanded bytes. Source
alone accounts for 65,993 files. Preserve this artifact's legacy identity.
Create a declared compiler runtime payload for the canonical archive and
distribute development sources through their own qualified product closure
instead of importing the full bootstrap tree under the canonical limits.

The independently relocated Phase 4 executable from that release reports
`Simple v1.0.0-rc.1`. It ran Hello from a fresh Git project's committed
`src/` directory. A non-Git launch refused at source admission and a root-level
script in a Git project without admitted source files also refused. The
standalone launch route needs runtime proof before it supplies a portable release
qualification receipt.

Promotion order: freeze source/version/support/attempt; build required targets;
finish payload signing/notarization; pure-pack `.spk` and build/sign ecosystem
adapters; clean-install/relocate/qualify exact final bytes; admit all digests;
upload complete draft; verify remote bytes and existing tag; publish immutable
release; admit registry records/snapshot; generate channels/download rows.
Keep payload and archive digests distinct. No rebuild, repack, overwrite,
`--clobber` or forced retag after admission. Same bytes retry idempotently; different
bytes conflict. Partial drafts remain recoverable/unpublished. Required Windows/MSVC
RC evidence needs real import/aggregation, not a Linux matrix label. RC→stable inner
identity change needs new package admission; channel alias alone may reuse bytes.

Update candidate workers, final release promoter, npm publish, T32 workflow,
release package/GitHub modules, bootstrap resolver, deployment/rollback, MCP scripts
and generated README rows to this single path. Final promotion consumes admitted
artifacts and does not repair verify gaps. npm/VSIX/Deb/RPM/Homebrew/Windows/mobile/
OCI remain explicit qualified external-format adapters with admitted digests.

Avoid bootstrap circularity: publish a minimal per-platform executable carrying
pure unpack/hash/trust capability alongside `.spk`, with pinned pre-execution
verification. Installer scripts may download it through host facilities, never
become alternate solver/packer. Keep source bootstrap/recovery, admitted compiler
and tool digests. Rust seed remains bootstrap-only, no production fallback.

## 11. Optional service and provider migration

Central Simple service adds identity/auth and transactional admission/policy;
public reads/artifacts stay static/CDN. Reuse repaired portal/OS adapters, not their
current unsafe auth/storage. API contracts: static reads; idempotent
`POST /v1/submissions`, status GET, namespace request, admin decision with expected
policy revision, optional scoped direct-upload reservation, internal exact-hash
admission with expected revision, exports/snapshots/diagnostics. Bound requests,
enforce unique identities and exact auth, and use outbox/reconciliation between
transaction store and snapshot publication. npm wire compatibility is separate.

Same portable validation/policy/index/inspection/publication tools run under YAML
or service. Start with a small transactional store only when needed; distributed
database choice follows actual availability/concurrency needs. Capability records
declare read/write/CAS/upload/identity/private-access/audit support; fail unsupported
combinations. Credentials never cross untrusted redirects/provider scopes.

Migration freezes a base; exports stable IDs/ownership/releases/policy/trust/pending
requests; imports/verifies ordered unique records; copies optional artifacts with
same SHA; shadow-compares resolution/locks/policy; publishes trusted new capabilities
and overlapping endpoints; switches mutation authority once via epoch/lease; handles
pending submissions explicitly; rotates roots/links identities authentically; retains
rollback/export/old locations through compatibility window. Before cutover old writer
remains authoritative; afterward failback reconciles accepted mutations and uses a
new higher epoch, never resurrects an expired writer. No dual uncoordinated writers.
DNS alone cannot repair unsupported old-client protocol/root migration capability.

## 12. Acceptance, recovery and implementation sequence

The companion [work-package and acceptance plan](../../03_plan/agent_tasks/simple_registry_package_distribution.md)
is the completion ledger. WP0 authority/defects precedes WP1 pure foundations, WP2
store/install, WP3 native transport, WP4 solver, WP5 governance, WP6 releases, WP7
performance and optional WP8 providers. Parallel modules share one schema/import,
root/cache/version and publish authority; consumer conformance precedes merging.
The companion 2026-12-07 [executable and self-installing SPK implementation proposal](../../03_plan/release/1.0.0/complete_executable_and_self_installing_spk_2026-12-07.md)
details the `spk-executable/1` runtime/loader path, WP6 self-installer adapter,
and v2 SHA-512/ML-DSA-87 trust migration under the same WP0–WP8 ledger.

Rollout gates: real local fixture install; limited official tools with denial
tests; GitHub registration preview; public registry after trust/expiry/recovery/
platform qualification; expanded evidence/performance; optional paid/private/central
profiles. Track CI queue/signing refresh/catalog size/generation/bandwidth/moderation
cost. A single completed lane does not authorize release.

Recovery preserves old active generation on corrupt cache/failed runtime/transaction;
refetches only exact allowed bytes; uses same-digest mirrors or reports unavailable;
refuses strict installs on expiry; leaves previous valid snapshot on partial upload;
reports rejected submissions despite uploaded publisher assets; retains failed
candidate evidence and refuses unsupported targets/source builds. No hidden seed,
silent version substitution, identity rewrite, remote user-data deletion or false PASS.

Bounded TLA+ models cover immutable admission, monotonic snapshot/ban precedence,
per-digest leader/waiter/activation/GC leases and migration epochs/idempotence. State
safety separately from eventual network/signer assumptions; map transitions to
implementation receipts/fault injection. Models do not prove codecs/crypto/OS code.

Existing packaging, release hardening, Windows support, compression parity, native
SMF/SPK docs, README, ownership/submodule inventory and resolver-SFFI audit must link
to these contracts rather than duplicate authority. Add executable specs under
`test/`, generated `.md` manuals under mirrored `doc/06_spec/`, never executable
specs in the documentation tree. No helper/source-string-only test substitutes for
real byte, network, policy, protocol, concurrency or promotion behavior.

## 13. Evidence references and terminology

The supplied audit's Simple sources are pinned beneath
[Simple baseline](https://github.com/ormastes/simple/tree/6a7fa7e1b0e97c7b9c0a0cb1ed665c32151953e4):
`src/app/pkg`, `install`, `spm`, both registry trees; `src/lib/common/compress`,
`archive/zip.spl`, `crypto/sha256.spl`; SimpleOS tar/registry; Rust loader package
format/writer/reader (external compatibility inspection only); release version,
support and `src/app/release`; candidate/release/publish/T32 workflows; bootstrap
phase/deploy/rollback/MCP scripts; verified CAS, single-flight, bounded HTTP;
CLI dispatch and existing package designs. Source existence is not execution proof.

The uv evidence is pinned beneath
[uv baseline](https://github.com/astral-sh/uv/tree/2bb590d95c7df940359a2c094f33751a2e307d52):
native entry/threads; lock operations; installer plan/satisfies/preparer/installer;
environment sync; distribution database/extracted wheel/source/build info; cache/
archive/cache-info; client registry/base/cached/httpcache/retry/rkyv; resolver
requests/index/mod/batch_prefetch/pubgrub priority/candidate/version map; once-map;
configuration concurrency; normalized names/shared strings; extract stream; filesystem
links/wheel installer; allocator/Cargo release profiles; indexes docs and benchmarks.
These cover major mechanisms, not every micro-optimization or future upstream.

Primary interoperability references retained from the supplied contract:
[GitHub Releases](https://docs.github.com/en/repositories/releasing-projects-on-github/about-releases),
[Pages limits](https://docs.github.com/en/pages/getting-started-with-github-pages/github-pages-limits),
[submodules](https://git-scm.com/docs/git-submodule),
[Actions concurrency](https://docs.github.com/en/actions/how-tos/write-workflows/choose-when-workflows-run/control-workflow-concurrency),
[TUF](https://theupdateframework.github.io/specification/latest/),
[GitHub OIDC](https://docs.github.com/en/actions/reference/security/oidc),
[privileged PR security](https://docs.github.com/en/actions/reference/security/securely-using-pull_request_target),
[immutable releases](https://docs.github.com/en/code-security/concepts/supply-chain-security/immutable-releases),
[uv resolver](https://docs.astral.sh/uv/reference/internals/resolver/),
[uv cache](https://docs.astral.sh/uv/concepts/cache/),
[uv sync](https://docs.astral.sh/uv/concepts/projects/sync/),
[uv indexes](https://docs.astral.sh/uv/concepts/indexes/),
[uv settings](https://docs.astral.sh/uv/reference/settings/).
Provider conditions must be rechecked at implementation/deployment; no enduring
quota/free-hosting promise follows from the supplied dated audit.

Registry means governed identity/trust/discovery, not artifact host. Admission
accepts exact bytes/evidence. Archive digest identifies compressed bytes;
prepared-tree key additionally identifies extraction policy; optional canonical
tree digest identifies paths/types/modes/content/links; build-action key identifies
declared producer inputs; generation fingerprint identifies installed state; policy
revision identifies current permission. Yank differs from ban; snapshot differs
from source checkout; Phase differs from Stage 5 tooling and candidate attempt.
