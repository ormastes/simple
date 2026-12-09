# DevHub project operation authority adapter (A3)

Source requirements: completion plan A3 and the existing
REQ-SEC-PHASE0-AUTHORITY / REQ-SEC-PHASE2-SSOD-SSH security authority
contracts. The existing SSOD authority store owns sessions, revocations and
policy revision; the existing PermissionResolver/CapabilityGate owns
authorization and permit issuance. DevHub owns project binding resolution
and domain operation dispatch. It does not create another session/permit
database.

The new adapter is a check over the current authority store, a verified
transport-bound realm/principal/device/session snapshot, an exact project binding from the trusted
resolver, a typed operation and a permit issued by the existing authority.
It rejects wildcard grants and cross-principal, cross-session, cross-realm (including equal local session IDs in separate realms),
cross-project and cross-operation use. It applies session generation, policy
revision and expiry checks and requires durable intent before a mutation.
Its output records attribution but is not a transferable permit.

The future CLI/browser/agent transport must derive the entire caller identity snapshot from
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

## Initial native observation and review

Source `3fcf59c29a3c7ded845719d1ad53ee34df1b511c`, admitted attempt-6
compiler SHA-256 `11634635f66634cc8f8f56a6a5667d63ddc17f98282b99c747e570e225c53464`.
Native entry-closure build exit 0, executable SHA-256
`926dc88a6606afba8632ebeeeab6657c0d3c49284acad4fbf26094d044714a26`,
run exit 0. Build/run log hashes:
`1e7c64369c682c4780e4910bee108413a16ecd4748ecca60041b0e2092bb95bb` /
`76f8fe28862b0353ef7d2da1b535c9af4b400b352cdf086a22b43c7758a17737`.
The initial fixture passed its original cases but Astra identified a missing
caller realm binding and an incomplete operation-name oracle. The revised
adapter carries the full verified caller snapshot and compares it to the
current store record; the native fixture pins all seven operation strings
and includes two independent realms allocating the same session ID.
The original PASS does not qualify the revised source until re-executed.

## Executed revised authority fixture

Source `0ee6dfa5c56f29726335f19fc4a318ef0d188223` with the same admitted
attempt-6 compiler. Native entry-closure build exit 0, executable SHA-256
`a67f222ab63175bdd317684aec74a80959da5d0a190ba9809a1503ff63eecf4c`.
Build/run log SHA-256:
`8301630139924c54e09ecff99899faa1b14704db6ce2d875d7153c10066b3f37` /
`76f8fe28862b0353ef7d2da1b535c9af4b400b352cdf086a22b43c7758a17737`.
Run exit 0. The actual final fixture passed the earlier assertions and
the same-local-session-ID/different-realm denial, wrong-device denial,
and independent seven-operation-name oracle. No assertion performed a
domain effect or authenticated a real transport. Astra's exact source
review of this revised adapter closed the original P1 and P2; no
remaining source findings.

The public numeric fields deliberately preserve the existing SSOD
`policy_revision` / `session_generation` and millisecond clock scalar
contracts. The source carries narrow primitive-API allowances with these
reasons; it does not introduce alternate units or a new authority encoding.

### Operator project bindings

The composition owner loads an entire trusted SDN document through
`devhub_project_binding_resolver_v1` before handing out the resulting
read-only resolver. The operator supplies the bytes through the local
configuration boundary. Parsing bytes alone establishes syntax and mapping
consistency. Selecting an operator file and installing its resolver belong
to the composition owner.

```sdn
{schema: "devhub-project-bindings/1", bindings: [{realm: north, selector: main, projectId: first, repositoryId: repo-first, wikiOwnerId: wiki-first, roomWorkspaceId: space-first}]}
```

The strict SDN decoder rejects malformed UTF-8, duplicate fields and
oversized input. The schema accepts exactly the two document fields and
six row fields above, at most 256 bindings, and at most 262144 input bytes.
IDs contain 1–128 ASCII bytes. Each begins with a letter or digit and may
then include letters, digits, periods, hyphens or underscores. Lookup
preserves spelling and case. An empty registry resolves no projects.

Loading builds an index of realm and selector pairs. Each project has one
selector in its realm. Within their respective domains, each repository,
wiki owner and room workspace belongs to a single registered project. Those
owners receive plain IDs, so their reverse checks span all registered realms.
Duplicate mappings reject the entire document before a reader is returned.

The resolver captures its index and returns a fresh result on each lookup.
It takes the realm and current positive policy revision from the existing
authority store. A selector supplies neither of those values. Equivalent
selector names in two realms can resolve different bindings. The resulting
`DevHubProjectScopeV1` goes to the existing authority gate, which rechecks
the current session, permit and policy revision at operation admission.
The stored domain IDs select owner lookups. Authentication, capabilities,
mount paths, room membership and effect dispatch remain with their owners.

The standalone fixture at `test/fixtures/devhub/project_binding_registry/main.spl`
covers cross-realm selector reuse, multiple projects, policy changes,
copy isolation, invalid fields, conflicting owners and both sides of the
ID, row-count and source-byte limits. A valid empty document padded with
legal whitespace to 262144 bytes resolves no projects. One additional byte
triggers the syntax-bound refusal.

#### Native project binding evidence

The standalone private fixture built and exited 0 at source
`72c8c9d3ad973e0af556028df953bb2df5502345` on Linux x86-64. The admitted
Stage 2 compiler SHA-256 was
`11634635f66634cc8f8f56a6a5667d63ddc17f98282b99c747e570e225c53464`.
Two native workers used `--entry-closure` and the `core-c-bootstrap` runtime.
The executable SHA-256 was
`468d3ca4b84132ea2bb62b93d24ae90c8629d4dbf1ca9300f2a982cd59b471ae`.
It printed `DevHub project bindings resolved exact scoped owners, current policy, duplicate and malformed controls` after the final byte-limit refusal.

Cycle 1 on `01c5d47a799f373e00f2de536a33337d38428b10` stopped before
link because MIR lost a callable signature after unwrapping a function
alias result. Cycle 2 ran the concrete resolver against operator SDN in
memory. This qualifies registry loading and resolution in the private
fixture. Transport authentication and production configuration installation
remain separate integration steps.

Local receipts, argv and the retained native fixture are under
`/home/yoon/dev/simple-completion-a3-project-binding-native-20261209`.
The `evidence.sha256` manifest SHA-256 is
`eb039dd675dc3f9a529a040974adde15594e5cd5c43b1a7c9dc08187dbf89546`.

### Operator project roles and immediate permit issuance

Within the trusted local composition boundary, the operator binds role
definitions and registered principal assignments to one resolved project
scope and its current positive authority revision. A role grants one or
more of the existing typed DevHub operations, or grants none. The owner
accepts up to 64 roles and 256 assignments. Duplicate role definitions,
operations or assignments and unknown roles or principals reject the
configuration before a permit issuer is returned. The captured issuer
has no operation for changing the configured rules. The operator must
advance the authority policy revision when replacing live role permissions.

The named issuer method checks the verified session directly against the
current authority. Its captured role lookup takes only that principal’s ID.
The method also validates the returned permit at the existing project gate
and checks its exact bounded expiry and durability before returning it.

The project issuer builds an existing `PermissionResolver` for the project
with an empty direct-grant store. Each role capability is a typed
`Capability.Custom` containing the literal operation and the exact framed
project resource. At issuance, the owner checks the current authority
store, session, principal, realm, session generation and policy revision.
It builds a `SecurityContext` from the current record with an empty
capability list. The verified caller supplies neither this context nor
a permit or role list. Current project membership selects the roles passed
to `CapabilityGate.admit_operation`, which performs the access decision
and creates the existing `ExecutionPermitV1`.

The permit expires at the earlier of session expiry and five seconds
after the authority clock observation. A read carries `Buffered`. All six
effecting operations carry `DurableIntentBeforeEffect`. The downstream
project gate checks the complete permit at immediate admission, and the
effect owner must acknowledge the actual durable intent before acting.
The generic permit identifier includes the operation and session generation
but omits the resource and expiry. A consumer needs the complete permit for
admission and its own operation identity for idempotency.

The private fixture at `test/fixtures/devhub/project_permit_issuer/main.spl`
uses the existing authority store, role resolver, permit issuer and project
gate. It exercises two realms with equal local session IDs, two projects,
two principals, multiple roles, all operations, mismatched scopes and
sessions, stale policy, near-limit clock arithmetic and revocation.
The fixture supplies local authority records directly. Hosted authentication
and remote transport are separate integration boundaries.

The permit fixture exercises independently constructed, read-only session presentations. The native producer showed that a mutation through a reassigned returned record can reach the value observed by the verifier. In-process isolation of mutable session records remains open with the authority owner. [Native session reassignment evidence](../../../08_tracking/bug/native_session_reassignment_alias_2026_12_09.md)

#### Native project permit issuer evidence

- **Tested source:** `043ef53f527af32ff26c57ebb940e0b8f6473a61` (identical `src/` and `test/` blobs to independently approved candidate `5d8713c3af34512cf8b950ea27e2239867c0895a`, rebased cleanly onto `origin/release/1.0.0`).
- **Admitted Stage 2 producer:** `/home/yoon/dev/simple-completion-m0-build-attempt6/stage3/x86_64-unknown-linux-gnu/stage2-admitted/simple` (SHA-256 `11634635f66634cc8f8f56a6a5667d63ddc17f98282b99c747e570e225c53464`), 2 workers, `--entry-closure --runtime-bundle core-c-bootstrap --strip`.
- **Cycle 6:** build exited `0` (793s, `build.log` SHA-256 `1462f28874db4e709f68918a90ee9b0161f3b622a2fe66f3f215a3ad39e3db21`), probe SHA-256 `a728b5476c90e396edabb94d141f79be29c3fa4723194cc018891fff62f4b92c`, fixture exited `0` (5s, `run.log` SHA-256 `7b8d9d5516350e348966f2946f9069848947a73886aef37140ea2a80ffb6811c`, peak RSS `1,616` KiB). Output confirmed all 20 fixture stages (`alice` through `near_expiry`) and `DevHub project permits issued by CapabilityGate, current scoped RBAC, expiry, durability and denial controls`.
- **Logs:** `/home/yoon/dev/simple-completion-a3-project-permit-native-20261209/cycle6`.
- **Scope:** qualifies the issuer as a trusted internal capability over independently constructed read-only session presentations; in-process mutable-session isolation remains open with the separate authority-store outward-snapshot owner, and hosted authentication/transport remain open.

### SSOD access-token baseline before the issuer extension

At source `c0fec8f16438b8bc2b6875a2e902744553349454`, the transport still
cannot supply the verified session snapshot required by this gate from an
SSOD access token alone. The SSOD issuer signs the access claims `iss`,
`sub`, `aud`, `scope`, `token_use`, `iat` and `exp`. Its mint function
receives the session ID but puts `sid` only in the separately issued ID
token. Neither a session generation nor an opaque handle bound to a session
appears in the access token. The authorization-code, refresh and device
exchanges all call this mint function. [SSOD issuer](../../../../src/lib/nogc_sync_mut/security/ssod/ssod_server_v1.spl)

The shared JWT owner can verify a signature against independently supplied
JWKS and allowed algorithms. The OIDC validator checks ID-token claims.
Neither operation supplies the originating session for this access-token
format. The OAuth utility named `validate_access_token` checks only minimum
string length. The authority store records refresh families and sessions;
its revocation operation increments the identified session's generation.
It has no access-token-to-session lookup. Two sessions can belong to the
same principal, including one that has been revoked. Selecting a row by
subject would lose that distinction.
[JWT verifier](../../../../src/lib/common/jwt/verify.spl) ·
[OIDC validator](../../../../src/lib/nogc_sync_mut/oidc/id_token.spl) ·
[OAuth utility](../../../../src/lib/nogc_sync_mut/oauth/validate.spl) ·
[Authority store](../../../../src/lib/nogc_sync_mut/security/ssod/authority_store_v1.spl)

An ingress implementation depends on an issuer-owned access-token binding
to the exact session and issuance generation, or equivalent authoritative
introspection. The issuer and audience must be independently trusted for
the selected realm and service. The verifier must resolve the current
session in that realm, compare the signed subject and issuance binding,
and enforce token use, validity time, current generation and current
authority policy before handing the store-owned snapshot to this gate.
A serialized session or an accompanying ID token cannot supply the missing
access-token binding.

Qualification requires a private issuer/store fixture with two sessions
for the same principal. The corresponding access tokens must resolve to
their own sessions. Revoking one must deny its still-unexpired token while
preserving the other session. The fixture must also refuse a wrong realm,
audience, signature, token type, expired token and obsolete issuance
generation. The existing gate fixture qualifies only the downstream
project admission boundary. No new ingress or cryptographic implementation
was introduced by this source inspection.

### Issuer-owned access-token binding

The new `SsodServerV1.verify_access_session` method accepts a token, a service
audience supplied by the trusted caller, and the trusted Unix clock in seconds.
The authority owner supplies its issuer, realm and one configured EdDSA signing
key. The result is the current store-owned session. It carries no DevHub
operation or project permit.

The authority store gives each SSOD authorization-code or device session an
opaque ID containing its ordinary local sequence and a fresh 128-bit suffix
from the checked entropy owner. It refuses failed entropy or a collision.
The signed access token binds this full ID, realm, session generation and
policy revision. The verifier requires the exact issuer-generated ID format
and a live matching row. A restarted store can allocate the same local
sequence while its independently issued session has a different ID.
Existing concrete authority-store fields, construction and ordinary session
IDs keep their ABI. The additive `simple_nogc_sync_mut` interface is version
1.30.0 with ABI 1.30. Current-session checks run before consuming a valid code or
rotating an otherwise valid refresh credential. Existing ID and access token
claim strings are JSON-escaped before signing. The new access-token context
refuses tokens minted under earlier claim profiles.

Verification and issuance use the same current registration predicate. The
audience must be nonempty and resolve to a matching registered client. The
fixture deregisters the client after three credentials exist, checks that their
code, device, family and session state survives refusal, restores registration,
and redeems the same credentials.

For each successful grant, the issuer constructs and signs the access token
before consuming the authorization code or approved device code, creating a
refresh family, or rotating the current refresh credential. The producer
checks the actual escaped access payload against the 12,288-byte JSON limit
and the actual signed compact token against the verifier's 16,384-byte wire
limit. Device polling previews an approved grant and the next session in the
same synchronous owner turn. Pending, expired and rate-limited polls keep
their existing transitions. The fixture exercises all three size refusals with
an escaped issuer that keeps the JSON within its bound while the compact token
exceeds its bound. It restores the configured issuer and redeems the same
three credentials.

The verifier checks bounded canonical compact segments, the pinned EdDSA header
and signature, strict UTF-8 and duplicate-free typed claims. It checks issuer,
audience, access purpose, issuance and expiry, realm, opaque issuer session ID,
principal, session generation, policy revision, and current active state.
Expiry uses an exclusive upper bound; the existing 900-second token lifetime
is the maximum. The standalone fixture exercises PKCE, device and refresh
issuance, two sessions for one principal, per-session revocation, a restarted
store with the same signing key and local sequence, and invalid signed
claim controls. A signed token naming a second registered principal against
the first principal's live session ID must fail even when both principals
have active sessions. Source and fixture await native qualification.

The restart check covers access tokens only. Existing authorization codes
and the initial refresh credentials for code and device exchanges still
derive from deterministic inputs and omit the session’s random suffix. Grant
records are in memory. Cross-restart uniqueness and replay protection for
those credentials remain unresolved.

This binding attests what the issuer recorded. In the existing demonstration
HTTP path, `handle_http_request` uses the submitted principal ID for PKCE
authorization. The default executable also supplies deterministic example
signing keys. Authenticated principal enrollment at issuance and trusted
deployment key provisioning remain prerequisites for a real DevHub network
ingress. Neither the fixture nor this change provides those prerequisites.

### SSOD native fixture and broad diagnostics, 2026-12-09

The admitted Stage 2 compiler at SHA-256
`11634635f66634cc8f8f56a6a5667d63ddc17f98282b99c747e570e225c53464`
attempted the private SSOD fixture at source
`47384804a848094f08209fd5c96e151753402aa4`. All four native cycles used
four workers and kept the cache, temporary files and output on tmpfs.

| Cycle | Exit | Observed boundary |
| --- | --- | --- |
| 1 | 1 | SCV admission stopped before lowering because the sparse checkout omitted the tracked Trace32 directory-alias targets. |
| 2 | 1 | The exact alias targets were present. JWT imports required the additional `src/os` source root. Workers produced zero MIR claims. |
| 3 | 1 | The tracked OS source and command argument were present. The previous frozen inventory lacked rows under that newly materialized root. |
| 4 | 1 | A fresh inventory included the OS source. Workers recorded 115 receipts and seven blocked modules. HIR reported the undefined `rsa_sha512_sign_embedded_host` in `src/os/crypto/rsa.spl:56:28`. Link was blocked. |

The release baseline `c0fec8f16438b8bc2b6875a2e902744553349454` contains
the same RSA call. The local run produced no executable and executed zero
SSOD assertions. At that source pin the generic JWT import blocked native qualification on the RSA owner.

The same admitted compiler checked `src/compiler`, `src/lib`, `src/app/mcp`
and `src/app/simple_lsp_mcp` separately on the release baseline and fixture
revision. Each command exited 1 on both. After normalizing the worktree
prefix and content-addressed snapshot path, the diagnostic multisets matched
at 27, 157, 1532 and 531 records respectively. The requested MCP interpreter
spec exited 2 on both revisions with `CORE-E-OPTIONAL-TOOL`. It executed
zero assertions.

The local receipt directory is
`/home/yoon/dev/simple-completion-a3-ssod-native-20261209`.
`native-evidence.sha256` identifies all four native argv, admission, compiler,
source, resource, log and exit records. Its SHA-256 is
`92773dfffad2e9e6499d84640da60e43f9f64dcb8e048a4296b11f7574dffeb8`.
The cycle 4 build log SHA-256 is
`1e9149dd0badc732b4b010d80081137ec564a063ef43d496762110ddbceffb93`.
`broad-evidence.sha256` identifies paired logs, argv, exits and comparisons.
Its SHA-256 is
`c115ce43fcf1359b4b4ced5136f13038b96b3908286a45adb0bc790fdfc37caa`.

### Dedicated EdDSA owner for the access-session fixture

The SSOD issuer and fixture sign through `jwt_sign_eddsa_v1`. The access-session
verifier and the fixture's payload check call `verify_jwt_eddsa_with_jwks_v1`,
which passes the fixed EdDSA allowlist to the shared JWKS verification policy.
SSOD still checks compact framing, typed claims, audience registration and
the live session against the issuer's store. The access payload and signed
wire token are checked before credentials are consumed or rotated.

This source integrates the EdDSA owner merged at
`102f941c3309977fb9c8b30211c729f68b56320f`. The five earlier SSOD attempts
remain recorded above (including Cycle 5's `Result` tuple MIR lowering failure,
resolved in tested source `b1ce7e6ad1d88344957549bf4d9551d638a1419c` via concrete
`IssuerSessionTokensV1` / `IssuerSessionPublishedV1` structs).

#### Native SSOD access-session EdDSA evidence

- **Tested source:** `b1ce7e6ad1d88344957549bf4d9551d638a1419c`.
- **Admitted Stage 2 producer:** `/home/yoon/dev/simple-completion-m0-build-attempt6/stage3/x86_64-unknown-linux-gnu/stage2-admitted/simple` (SHA-256 `11634635f66634cc8f8f56a6a5667d63ddc17f98282b99c747e570e225c53464`), 2 workers, `--entry-closure --runtime-bundle core-c-bootstrap --strip`.
- **Cycle 6:** build exited `0` (313s, `build.log` SHA-256 `a45c363bc1fe01a992a9cbfa8da71c9693630c01bb9518306a7557de7d5ae979`), probe SHA-256 `e5de46bb258c15bc698d1693cb61d76a53fe1cb79c6a2241d1380292eec0cbb8`, fixture exited `0` (`run.log` SHA-256 `72af1f32af6e02b7c067c0c470461ea4be8ea601f0461dc866a8caab77c8ba63`, peak RSS `392,760` KiB). Output confirmed `PASS SSOD issuer-owned access token and live session binding`.
- **Logs:** `/home/yoon/dev/simple-completion-a3-ssod-native-20261209/cycle6`.
- **Scope:** qualifies the local EdDSA issuer-owned access token and live-session binding over the dedicated `ssod` verifier in single-writer synchronous turns; outward mutable-session snapshot isolation stays open with the `authority_outward_snapshot_v1` lane, and hosted HTTP/RPC transport ingress remains open.
