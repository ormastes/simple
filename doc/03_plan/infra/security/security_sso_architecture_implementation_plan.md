# Simple security and SSO architecture and implementation plan

**Date:** 29 November 2026  
**Scope:** Windows, Linux, macOS, FreeBSD, OpenBSD, NetBSD, SimpleOS, iOS and iPadOS, Android, and ordinary web applications  
**Architecture:** Multi-Dimensional Separation of Concerns (MDSOC), with Caret Suite and the orchestrator as the reference applications  
**Status:** Proposed design grounded in a focused source review. Performance budgets are engineering targets, not measurements.  
**Implementation Pin (`release/1.0.0`):** Phase 0 implementation started from `210dfe57bd93a4b1005371c509547535366b5ae2` on `release/1.0.0`.

## 1. Recommended design

Build one shared security domain, one authorization model, and purpose-specific credential services. Compose these differently for desktop hosts, mobile applications, and web clients.

* Desktop and server systems use an optional local broker, tentatively `ssecd`, with native key providers and authenticated local IPC.
* Mobile applications embed the same pure domain and application contracts behind app-scoped OS key providers. They do not depend on an unrestricted resident daemon.
* Browser clients use HTTPS and a backend for frontend (BFF). The browser receives an opaque session cookie; the backend owns OAuth tokens and routes authorized commands.
* An optional private authority, tentatively `ssod`, manages realm identities, device enrollment, credential issuance, trust publication, and federation. A local-only installation does not require it.
* Existing orchestrator execution grants remain the authority for build, agent, container, and administrative effects.
* Caret GUI, TUI, CLI, and A2UI are projections and command clients of the same application service.
* Select algorithms within required assurance and interoperability constraints. Use Ed25519 for suitable software identities, P-256 for qualified hardware identities, accelerated AES-GCM or ChaCha20-Poly1305 for their appropriate data paths, and standard TLS/SSH protocols.
* Keep the compiler and ordinary local builds free of security-service startup when remote/security features are unused.

The four distinct objects are **identity evidence**, **authenticated session**, **credential lease**, and **execution permit**. None implicitly grants the authority represented by the next object.

The names, new API shapes, configuration fields, and phases below are proposals. Existing source names are identified separately.

## 2. Source baseline and reuse

The observed `release/1.0.0` snapshot is `a9ebfcfe43ed1906ceae857ec5453e8f1b1db13a`. The observed `main` snapshot is `e4ce64e689f8aae27769f7ee730befa1664bdb0a`. This plan uses the release snapshot for the source findings below. A branch may advance after this observation; implementation should begin from a newly pinned revision.

|Existing component|Observed behavior|Design consequence|
|-|-|-|
|MDSOC security integration|Defines security layers and compile-time weaving/gate discovery. Its dimension validator checks name/count/order; comments describe additional checks not present in that function.|Extend this machinery and verify active gate coverage. [S01](https://github.com/ormastes/simple/blob/a9ebfcfe43ed1906ceae857ec5453e8f1b1db13a/src/compiler/85.mdsoc/security.spl)|
|Runtime auth advice|Builds context from join-point attributes including user, session, and capability strings.|Attributes declare requirements; verified runtime sessions must supply identity and authority. [S14](https://github.com/ormastes/simple/blob/a9ebfcfe43ed1906ceae857ec5453e8f1b1db13a/src/lib/nogc_sync_mut/security/aspects/auth_advice.spl)|
|Capability matching|Includes symmetric wildcard matching and textual path-prefix checks.|Introduce directional grant containment and enforce filesystem scope through retained resource handles. [S15](https://github.com/ormastes/simple/blob/a9ebfcfe43ed1906ceae857ec5453e8f1b1db13a/src/lib/nogc_sync_mut/security/enforcement/capability.spl)|
|Task context|Already has task context storage and scoped entry helpers, alongside a legacy global path.|Strengthen runtime task ownership and cleanup rather than add another context mechanism. [S16](https://github.com/ormastes/simple/blob/a9ebfcfe43ed1906ceae857ec5453e8f1b1db13a/src/lib/nogc_sync_mut/security/auth/context_propagation.spl)|
|Protected identity stores|Linux and Windows have retained-owner storage paths; the generic non-Windows route enters a Linux backend that rejects unsupported hosts.|Preserve retained ownership; implement macOS/BSD/SimpleOS providers explicitly. [S06](https://github.com/ormastes/simple/blob/a9ebfcfe43ed1906ceae857ec5453e8f1b1db13a/src/lib/nogc_sync_mut/io/host_identity_store_windows_v1.spl)[S22](https://github.com/ormastes/simple/blob/a9ebfcfe43ed1906ceae857ec5453e8f1b1db13a/src/lib/nogc_sync_mut/io/host_identity_store_v1.spl)|
|Windows projection|Generic transport path/preflight refuses projection, while a separate paired projection path exists. Namespace durability is reported separately.|Trace and qualify the actual SSH launch path; do not infer end-to-end support from file presence. [S07](https://github.com/ormastes/simple/blob/a9ebfcfe43ed1906ceae857ec5453e8f1b1db13a/src/lib/nogc_sync_mut/io/host_identity_store_windows_v1.spl)|
|SSH transport V1|Pins host trust and disables agent use and forwarding.|Retain V1 behavior; add a versioned, explicit broker mode. [S04](https://github.com/ormastes/simple/blob/a9ebfcfe43ed1906ceae857ec5453e8f1b1db13a/src/app/orchestrator/server_ssh_transport_v1.spl)|
|Identity key codec|Handles bounded unencrypted Ed25519 OpenSSH private files and purpose-specific signing domains.|Reuse codecs and domain boundaries; protected storage is distinct from encrypted custody. [S05](https://github.com/ormastes/simple/blob/a9ebfcfe43ed1906ceae857ec5453e8f1b1db13a/src/app/orchestrator/host_identity_key_v1.spl)|
|Grant issuer|Uses separate issuer/approver roles and verifies against an installed policy snapshot.|SSO feeds principal/session evidence into this authority model. [S09](https://github.com/ormastes/simple/blob/a9ebfcfe43ed1906ceae857ec5453e8f1b1db13a/src/lib/nogc_sync_mut/io/local_authority_policy_v1.spl)|
|V6 host service|Requires the loopback bind argument `127.0.0.1:0`.|Keep it local; cross-host SSH or TLS needs a separately qualified adapter. [S08](https://github.com/ormastes/simple/blob/a9ebfcfe43ed1906ceae857ec5453e8f1b1db13a/src/app/orchestrator/host_authenticated_service_v6.spl)|
|Generic credential store|Reads environment/plaintext SDN and passes raw secret text to callbacks.|Compatibility utility, not the protected-key boundary. [S03](https://github.com/ormastes/simple/blob/a9ebfcfe43ed1906ceae857ec5453e8f1b1db13a/src/lib/nogc_sync_mut/security/auth/credential_store.spl)|
|JWT verification|The shared signature verifier returns `false`; the OIDC validator calls it.|Federation is currently fail-closed on this path. Complete signature and claim validation before enabling it. [S02](https://github.com/ormastes/simple/blob/a9ebfcfe43ed1906ceae857ec5453e8f1b1db13a/src/lib/nogc_sync_mut/oidc/id_token.spl)|
|Common crypto|Contains portable primitives and a dynamic/static ChaCha seam. AES-GCM is explicitly a scalar known-answer-test target.|Reuse ownership and interfaces; qualify the production backend actually selected. [S11](https://github.com/ormastes/simple/blob/a9ebfcfe43ed1906ceae857ec5453e8f1b1db13a/src/lib/common/crypto/dyn_facade.spl)[S18](https://github.com/ormastes/simple/tree/a9ebfcfe43ed1906ceae857ec5453e8f1b1db13a/src/lib/common/crypto)|
|Ed25519|Uses fixed-window arithmetic and explicit best-effort wiping of several secret intermediates.|Optimize measured bottlenecks without claiming complete zeroization or native constant-time behavior from source alone. [S13](https://github.com/ormastes/simple/blob/a9ebfcfe43ed1906ceae857ec5453e8f1b1db13a/src/lib/common/crypto/ed25519.spl)|

These are bounded source findings, not an end-to-end runtime qualification.

## 3. Requirements and trust boundaries

### Functional requirements

Support local-only use, private LAN use without a mandatory public identity provider, and optional external OIDC federation. Cover interactive humans, enrolled devices, hosts, services, build workers, and constrained LLM agents.

A user may authenticate once to an identity authority and then obtain separate sessions or leases for Caret, CLI, web, and mobile applications. Each client still has its own audience, scope, lifetime, and token custody.

SSO must not imply that an internal identity can authenticate to unrelated commercial LLM providers. Existing provider-specific login flows remain separate unless those providers support the relevant federation.

### Security requirements

Protect against credential theft from files, network impersonation, token/certificate substitution, replay, confused-deputy use, scope escalation, stale authorization, and compromised untrusted extensions or agents.

State the achieved protection explicitly:

* Encrypted-at-rest software keys protect stored bytes when locked. They do not by themselves isolate live hostile processes running as the same user.
* Hardware nonexportability can protect key extraction while a compromised authorized client may still request operations.
* Kernel peer credentials identify an OS principal; stronger application isolation needs an enforced sandbox/service boundary or appropriate platform code identity.
* A signed policy identifies an authorized policy publisher. Its loader must also protect freshness, rollback, and the integrity of the local source.

### Availability requirements

Separate online-only administration from explicitly permitted offline operations. Define a maximum acceptable age for trust and revocation data. An offline machine cannot promise immediate knowledge of centralized revocation.

Use bounded queues, deadlines, cancellation, and retained cleanup ownership. A cancellation must not silently erase knowledge of a partially published credential or remote operation.

## 4. MDSOC architecture

### 4.1 Dimensions

|Dimension|Values or examples|Enforcement point|
|-|-|-|
|Layer|Pure contracts, domain decisions, application services, effect providers, app composition|Import rules, compile/link closure checks|
|Feature|Identity, authentication, authorization, credentials, trust, sessions, audit|Owned exports and explicit ports|
|Entity|Human, device, host, workload, agent, realm|Semantic types and policy selectors|
|Platform|Windows, Linux, macOS, individual BSDs, SimpleOS, iOS, Android, browser|Provider capability contracts|
|Protocol|Local IPC, SSH, OIDC/OAuth, WebAuthn, TLS, optional DPoP|Typed protocol adapters|
|Assurance|Software protection, hardware key custody, user verification, application isolation|Admission requirements and provider evidence|
|Runtime|Sync/async, GC/no-GC, static/dynamic linkage|Thin facades over shared semantics|
|Deployment|Local workstation, LAN authority, headless worker, mobile app, web BFF|Composition manifests|

Do not create one implementation for every combination of dimensions. A feature has one semantic owner; dimensions select adapters and constraints.

Keep the existing compiler security dimension labels—`crypto`, `enforcement`, `validation`, `auth`, `audit`—during migration. The new feature and target dimensions are orthogonal to that ordering. A layer dependency order is not an authentication workflow. [S01](https://github.com/ormastes/simple/blob/a9ebfcfe43ed1906ceae857ec5453e8f1b1db13a/src/compiler/85.mdsoc/security.spl)

### 4.2 Dependency direction

~~~mermaid
flowchart TD
    A["Caret and orchestrator composition"] --> K["Security application kernel"]
    K --> D["Pure domain and policy"]
    K --> P["Provider ports"]
    D --> C["Typed contracts"]
    P --> C
    O["OS and protocol adapters"] --> P
    M["MDSOC compiler integration"] --> C
    M --> G["Generated admission wrappers"]
    G --> K
~~~

The application kernel imports ports, not OS implementations. Adapters implement the ports. Composition roots select and bind them.

Move small runtime gate descriptors out of compiler-owned join-point types into pure contracts. Deployed brokers and mobile applications should not link the compiler merely to enforce an operation.

### 4.3 Ownership in the existing tree

Proposed placement follows existing repository roots:

|Root|Responsibility|
|-|-|
|`src/lib/common/contracts/security/`|IDs, evidence, intents, permits, leases, error types, wire-version descriptors|
|`src/lib/common/security/`|Pure identity mapping, policy compilation/evaluation, state transitions, canonicalization|
|`src/lib/common/crypto/`|Existing primitive/reference code and typed low-level crypto contracts|
|`src/lib/nogc_sync_mut/security/`|Existing enforcement, credential custody, audit, and provider orchestration|
|`src/lib/gc_async_mut/security/`|Async integration and compatibility facades; share semantic implementation|
|Existing `io` and SOSIX owners|Retained files, IPC credentials, process handles, clock, entropy, secure-memory primitives|
|`src/compiler/85.mdsoc/`|Static concern classification, import checks, gate generation and coverage|
|`src/app/orchestrator/`|Composition and protocol behavior specific to orchestration|
|`src/app/llm_caret/`|UI state, login coordination, permission projections, user commands|

Use incremental extraction and re-exports rather than a repository-wide relocation. Reusable key codecs should eventually move out of an application module while retaining compatibility imports.

### 4.4 Static AOP and mandatory runtime gates

Compile static admission calls at privileged semantic effects: sign, issue credential, open protected file, connect to target, launch workload, approve grant, mutate trust, and revoke session.

All generated calls and explicit gate APIs invoke the same authorization kernel. The kernel consumes verified context and an immutable policy revision. It returns either a structured denial or a permit bound to an operation, resource, session generation, policy generation, and expiry.

Required improvements:

1. Classify nested feature modules and reject unclassified privileged exports in protected capsules.
2. Verify dependency direction, cycles, enabled enforcement, and active manifest/rule consistency.
3. Ensure a denial actually controls execution, including FFI and dynamically loaded entries.
4. Generate requirements from static metadata; never derive authenticated identity from user-controlled attributes.
5. Attach a verified gate descriptor to dynamic exports and validate it at module admission.
6. Resolve most concern routing at compile/seal time; avoid a global runtime aspect scanner.
7. Check the permit against the actual resource handle at the final effect boundary.

Existing helpers provide useful seams, but their presence alone does not prove these properties. [S01](https://github.com/ormastes/simple/blob/a9ebfcfe43ed1906ceae857ec5453e8f1b1db13a/src/lib/nogc_sync_mut/security/aspects/auth_advice.spl)[S15](https://github.com/ormastes/simple/blob/a9ebfcfe43ed1906ceae857ec5453e8f1b1db13a/src/lib/nogc_sync_mut/security/enforcement/capability.spl)

## 5. Identity, authority, and semantic types

### 5.1 Identity model

Define internal immutable IDs for `RealmId`, `PrincipalId`, `DeviceId`, `HostId`, `WorkloadId`, `ClientId`, and `SessionId`.

External OIDC identities are keyed by the exact issuer and subject. Pairwise subjects may differ between clients/sectors, so account linking must be an explicit verified action. Email and display names do not supply stable identity. [R05](https://openid.net/specs/openid-connect-core-1_0.html)

Maintain separate keys for device enrollment, SSH user authentication, SSH host identity, TLS workload identity, grant issuance, approval, OIDC signing, and trust-bundle publication.

A passkey authenticates a person to a relying party. A device key identifies an enrolled app/device instance. Hardware attestation is a separate evidence item. Synced passkeys do not automatically establish a unique physical machine identity. [R06](https://www.w3.org/TR/webauthn-3/)

### 5.2 Typed transition boundaries

~~~mermaid
flowchart TD
    U["Unverified input"] --> V["Protocol verification"]
    V --> E["Verified identity evidence"]
    E --> S["Authenticated session"]
    S --> P["Policy admission"]
    P --> L["Credential lease"]
    P --> X["Execution permit"]
    L --> T["Authenticated transport"]
    T --> H["Host admission"]
    X --> H
    H --> F["Bounded effect"]
~~~

Only owning modules construct verified evidence, sessions, or permits. Deserialization produces unverified input. A UI status object cannot be converted into authority.

Represent durations, trusted UTC, monotonic deadlines, algorithm identifiers, nonces, fingerprints, policy revisions, and revocation epochs with semantic types. Validate bytes/text at protocol and HAL boundaries; keep validated types inside the core.

### 5.3 Proposed public contracts

The following expresses intended interfaces, not validated executable SPL syntax.

~~~text
AuthenticationService.begin(LoginIntent, ClientBinding)
    -> LoginTransaction

AuthenticationService.complete(LoginTransaction, CallbackEvidence)
    -> Outcome<AuthenticatedSession, AuthenticationFailure>

CredentialService.acquire(SessionRef, CredentialIntent)
    -> Outcome<CredentialLease, Denial>

SshConnectionService.connect(SshLease, VerifiedHostIdentity)
    -> Outcome<ManagedConnection, ConnectionFailure>

AuthorizationKernel.admit(VerifiedContext, OperationIntent, PolicySnapshot)
    -> Outcome<ExecutionPermit, Denial>

ExecutionService.dispatch(ExecutionPermit, ResolvedResource)
    -> OperationReceipt

KeyProvider.open(KeySpecification, ProviderRequirements)
    -> Outcome<BoundKey, ProviderFailure>

TrustService.apply(VerifiedTrustBundle, ExpectedRevision)
    -> TrustPublicationReceipt
~~~

Internally, crypto providers need low-level signing methods. Externally, expose purpose-specific operations such as SSH authentication, device challenge response, or grant signing. Do not expose arbitrary secret callbacks or general private-key export.

Cross-process handles are unguessable capabilities bound to the service incarnation and authenticated caller. An array index or caller-supplied task ID is not an authorization token.

### 5.4 Directional authorization

Use `grant.covers(request)`. A grant for one resource cannot satisfy a request for every resource. Validate delegation as attenuation: child authority, lifetime, resources, and delegation depth cannot exceed the parent.

Keep roles, granted capabilities, required capabilities, and UI permission descriptions as different types. Resolve conflicts in one deterministic policy compiler; explicit deny and required obligations cannot be bypassed by a second convenience API.

## 6. Fast algorithm and implementation profiles

### 6.1 Selection rule

Select in this order:

1. Required protocol and wire compatibility.
2. Required key residence, application isolation, and user verification.
3. Qualified implementations available on the current provider.
4. Approved algorithm policy.
5. Measured performance for the operation and message size.

A latency preference cannot lower assurance. Selection occurs when opening a provider/session and is recorded in its receipt; it is not renegotiated through untrusted request fields.

|Purpose|Proposed baseline|Selection notes|
|-|-|-|
|Software identity and existing Simple signatures|Ed25519|Preserve current wire behavior and strict verification semantics|
|Hardware-protected durable identity|ECDSA P-256|Broad practical platform baseline; discover actual capabilities|
|Classical ephemeral key agreement|X25519 or protocol-required P-256|Use the transport implementation's supported groups|
|TLS|TLS 1.3; qualified hybrid group when available|Respect compatibility and mandatory-PQ policies|
|SSH|Qualified OpenSSH modern negotiation|Preserve supported hybrid KEX rather than forcing classical-only settings|
|Bulk encryption|Accelerated AES-GCM or ChaCha20-Poly1305|Benchmark actual provider; keep nonce and key limits|
|New interoperable hashes/MAC/KDF|SHA-256, HMAC-SHA-256, HKDF-SHA-256 where appropriate|Preserve protocol-specified SHA-384/SHA-512 and established encodings|
|Build-content/cache hashing|BLAKE3 where the format permits|Version algorithm IDs; retain existing SHA-256 contracts|
|Password protection|Argon2id at unlock/password change|Deliberately memory/time consuming; no KDF per ordinary read|
|Browser login|WebAuthn and OIDC|These are protocols mediated by browser/platform APIs|

Ed25519 has compact fixed-size key/signature representations. P-256 is particularly useful because Apple's documented Secure Enclave path and Android StrongBox support it. This does not mean P-256 or Ed25519 is universally faster. [R07](https://developer.apple.com/documentation/security/protecting-keys-with-the-secure-enclave)[R09](https://developer.android.com/privacy-and-security/keystore)

ChaCha20-Poly1305 is a useful software alternative where AES acceleration is absent. Hardware capabilities and implementation details still decide the winner. [R10](https://www.rfc-editor.org/rfc/rfc8439.html)

### 6.2 Preserve protocol distinctions

IETF ChaCha20-Poly1305 and OpenSSH's cipher construction are not interchangeable. A device signing algorithm does not dictate TLS key exchange. Ed25519, Ed25519ph, and Ed25519ctx are distinct modes. Existing domain prefixes and canonical signed bytes remain stable unless the protocol is versioned.

Current Simple grant formats and public-key parsing have Ed25519-specific assumptions. Introduce P-256 device enrollment independently. If execution-grant algorithms become configurable, version the signature envelope, deploy readers first, then change issuers. Never reinterpret an existing 32-byte field as an algorithm-neutral key.

### 6.3 Qualification of existing implementations

Use the existing common crypto tree and loader seam. The inspected AES-GCM reference code explicitly omits fast externs/SIMD and contains secret-dependent table accesses. A constant-time tag comparison does not establish constant-time encryption. Use a qualified hardware-instruction backend or reviewed constant-time software path for production secret operations. [S11](https://github.com/ormastes/simple/blob/a9ebfcfe43ed1906ceae857ec5453e8f1b1db13a/src/lib/common/crypto/aes_gcm.spl)

The Ed25519 implementation already has a fixed-window structure and best-effort temporary wiping. Candidate optimizations include reviewed fixed-base precomputation, reduced array conversions, and cached validation of immutable public keys. Preserve signature-specific checks and exact accepted-input semantics. Measure generated code on each supported backend. [S13](https://github.com/ormastes/simple/blob/a9ebfcfe43ed1906ceae857ec5453e8f1b1db13a/src/lib/common/crypto/ed25519.spl)

Extend the dynamic facade to report provider identity, failure, and assurance. Its current static fallback after dynamic failure is unsuitable when policy requires a particular protected key or validated module. [S12](https://github.com/ormastes/simple/blob/a9ebfcfe43ed1906ceae857ec5453e8f1b1db13a/src/lib/common/crypto/dyn_facade.spl)

Prefer thin OS/native adapters where they provide qualified operations. Pure Simple remains valuable for portable/reference implementations, protocol logic, and SimpleOS, with explicit qualification gates.

### 6.4 Post-quantum and compliance profiles

RFC 10024, published August 2026, standardizes TLS 1.3 hybrid groups including X25519MLKEM768. OpenSSH documents hybrid ML-KEM/X25519 support in modern releases. Enable these through qualified providers when both endpoints support them; mandatory-PQ policy must fail instead of downgrade. Larger handshake messages belong in mobile/WAN benchmarks. Hybrid key exchange does not make classical CA signatures post-quantum secure. [R11](https://www.openssh.org/pq.html)

A compliance profile selects a validated module, version, operational environment, and approved mode. FIPS 186-5 includes EdDSA; algorithm selection alone does not establish module validation. [R13](https://csrc.nist.gov/Projects/cryptographic-module-validation-program/validated-modules)

Such a profile separately selects its permitted KDF and algorithms; it does not automatically inherit every portable default. Use protocol-specific HKDF context labels for derived key purposes, and keep signing and key-agreement keys separate. [R36](https://www.rfc-editor.org/rfc/rfc5869.html)

## 7. Platform providers and deployment

### 7.1 Capability contract

A provider reports algorithm/purpose support, key residence, export policy, user-verification requirement, app-isolation evidence, attestation support, availability while locked/backgrounded, concurrency limits, cancellation behavior, and durability properties.

Distinguish key storage from signing. Storing software key bytes in a keychain is different from signing with a nonexportable hardware key.

Local capability reports guide local policy. A remote authority that requires attestation must verify the appropriate evidence; a remote client boolean is insufficient.

### 7.2 Platform matrix

|Target|Recommended composition|Key custody and IPC|Qualification focus|
|-|-|-|-|
|Windows|Per-user broker; separate restricted service where machine/application separation is required|CNG key handles; TPM provider when required; DPAPI may wrap cache/vault data; named pipe with explicit DACL and logon/session checks|Authenticate server and caller, reject remote pipe access, check actual provider capabilities, qualify SSH projection and retained-file durability|
|Linux|User broker or headless service|Native Unix socket credentials; optional Secret Service for desktop unlock; encrypted vault/TPM/provider for headless use|Same-UID threat model, service/sandbox separation, retained handles, fork and namespace behavior|
|macOS|Launch-managed broker or app service|Keychain/Data Protection Keychain; Secure Enclave P-256 where available; authenticated XPC or explicitly qualified IPC|Entitlements/code identity, locked-state behavior, app/service identity, Intel/Apple-silicon coverage|
|FreeBSD|Native service/provider|Native peer identity, protected vault, optional qualified external key provider|Retained IO and Capsicum integration|
|OpenBSD|Native service/provider|Native peer identity and protected vault|Separate pledge/unveil policy and native retained IO|
|NetBSD|Independently qualified native adapter|Native peer identity and storage implementation appropriate to supported releases|Release/ABI verification; do not inherit Linux, FreeBSD, or OpenBSD claims|
|SimpleOS|Capability-addressed security service|OS key objects, capability IPC, entropy/clock/storage contracts|Qualify each HAL contract before enabling the corresponding assurance profile|
|iOS/iPadOS|App-scoped service|Keychain and optional Secure Enclave P-256; system authentication session|Suspension, lock, entitlement sharing, revalidation on resume; no general daemon assumption|
|Android|App-scoped service; explicit shared Binder service only when needed|Android Keystore; optional TEE/StrongBox; verified caller identity and signature permissions for shared IPC|Hardware level, background limits, user-auth requirements, queueing and lifecycle|
|Ordinary browser|Same-origin BFF and HTTPS/WSS gateway|WebAuthn credentials; opaque HttpOnly cookie; OAuth tokens held server-side|Origin/RP checks, CSRF, XSS, browser lifecycle, gateway admission|

Windows CNG, DPAPI, and named-pipe documentation support distinct key-storage and caller-access mechanisms; DPAPI user protection alone is not hostile-app isolation. Linux Secret Service explicitly does not mandate application access control. [R15](https://learn.microsoft.com/en-us/windows/win32/api/dpapi/nf-dpapi-cryptprotectdata)[R17](https://www.man7.org/linux/man-pages/man7/unix.7.html)[R19](https://specifications.freedesktop.org/secret-service/latest-single/)

Apple's documented Secure Enclave API requires in-enclave key creation and supports P-256. iOS normally suspends background applications. Android exposes security levels and warns that StrongBox is slower and more constrained. These facts drive the separate mobile composition. [R08](https://developer.android.com/privacy-and-security/keystore)[R20](https://developer.apple.com/documentation/uikit/extending-your-app-s-background-execution-time)

FreeBSD Capsicum and OpenBSD pledge/unveil are different primitives with different integration work. [R21](https://man.openbsd.org/pledge.2)[R23](https://man.openbsd.org/unveil.2)

### 7.3 SimpleOS contracts

The first SimpleOS provider must expose:

* Cryptographically secure entropy with explicit readiness/failure.
* Unforgeable task/service identity and capability IPC.
* Restricted key objects and purpose-bound operations.
* Protected storage with crash-consistent publication receipts.
* Monotonic lifetime measurement, trusted UTC status, and reboot incarnation.
* Lock, suspend, revocation, and cancellation events.
* Resource handles with actual confinement.
* Bounded asynchronous completion and cleanup.

A missing capability returns `UnsupportedRequirement`. It must not become a zero seed, a predictable nonce, a silently unprotected file, or fabricated hardware assurance.

Mobile devices can perform app-scoped operations and control remote hosts. General unattended build-host/CA duties remain desktop/server/SimpleOS deployment roles unless a separately qualified platform mode supports them.

For a shared Android Binder service, capture and verify caller identity inside the active transaction before queueing work or clearing the calling identity. Bind queued work to that verified caller and permitted scope; a worker thread's identity or caller-supplied package name cannot replace it.

## 8. Local custody and vault design

### 8.1 Key hierarchy and envelope

Use a random vault master key. Wrap it with a qualified platform protection mechanism or a password-derived key. Store only public metadata, ciphertext, wrapped keys, versioned suite IDs, and bounded KDF parameters.

Authenticate the envelope header, record identity, purpose, realm, format version, and revision as associated data. Use a reviewed AEAD envelope design with a documented nonce allocation and per-key usage limit. Single-writer transactions, crash recovery, clone/snapshot handling, and key rotation must prevent nonce reuse; fail when safe allocation cannot be established.

AEAD authenticates a record but does not alone detect restoration of an older valid vault. Anti-rollback assurance requires an external trusted revision, hardware monotonic support, or an explicitly weaker offline profile.

### 8.2 Password handling

Argon2id is intentionally expensive. A calibration starting point is RFC 9106's memory-constrained profile: `m = 64 MiB`, `t = 3`, `p = 4`, a fresh random 16-byte salt, and a 32-byte output. Benchmark on minimum devices and choose a documented security floor. Apply hard bounds before allocating from untrusted file parameters. [R24](https://www.rfc-editor.org/rfc/rfc9106.html)

Derive on unlock or password change, unwrap the master key, and use normal authenticated encryption during the bounded unlocked session. Never silently reduce KDF strength under memory pressure.

### 8.3 Memory and lifecycle

Use owned secret buffers, controlled copying, and platform secure-memory facilities where available. Exclude secrets from diagnostics, crash reports, clipboard, A2UI, URLs, and audit payloads.

Report zeroization as achieved evidence at the applicable boundary. Source-level wiping does not prove that compiler/runtime copies vanished. Hardware handles avoid some plaintext exposure but do not eliminate misuse through an authorized compromised process.

A locked provider may return `UserInteractionRequired`. A cancelled operation retains cleanup ownership until the provider confirms completion/custody transfer.

### 8.4 Migration

Keep legacy credentials as an explicit compatibility/import source. New protected identities do not auto-discover secrets from environment variables or arbitrary plaintext SDN.

Migration validates the imported identity, publishes encrypted/provider-backed custody, verifies recovery, and records a receipt. Removal of legacy plaintext is a separately deliberate step; ordinary deletion cannot promise secure erasure of backups or copy-on-write storage.

When a hardware provider requires keys generated internally, migration generates a new key and re-enrolls/reissues its identity credentials. It does not claim that an existing software key has been imported into nonexportable hardware.

## 9. Trust bootstrap and private authority

### 9.1 Bootstrap

An administrator installs or verifies an authority descriptor containing realm ID, issuer URL, TLS trust, policy-verification keys, actual SSH CA public keys, version, and validity.

Enrollment performs these steps:

1. Authenticate to the already trusted authority.
2. Generate a device/app key with the required provider.
3. Request an enrollment transaction.
4. Sign a fresh challenge bound to the realm, transaction, authenticated principal, requested role, and key fingerprint.
5. Apply enrollment policy and any required approval.
6. Publish a registration/certificate receipt and trust revision.
7. Confirm the local provider and authority agree on the public identity.

A downloaded public key or pending registration is not possession proof or administrative authorization.

Private deployments need an HTTPS identity endpoint trusted by their clients, with stable DNS/RP naming. Use an installed private trust configuration or a suitable publicly trusted certificate. Avoid trust bypasses for internal networks.

Qualify TLS trust separately for the native application and the system authentication browser. An application's private trust configuration does not configure the browser. Private-LAN SSO needs a browser-trusted endpoint or a supported device/browser trust-enrollment mechanism; otherwise login remains unavailable.

### 9.2 SSH trust

Distribute the actual user-CA and host-CA public keys. OpenSSH certificates do not form X.509-style CA chains. An offline management key may sign a Simple trust bundle listing the online SSH CA keys; that is a separate publication protocol. [R25](https://fuchsia.googlesource.com/third_party/openssh-portable/+/refs/tags/V_10_0_P1/PROTOCOL.certkeys)

Keep user CA, host CA, OIDC signing, trust management, and execution grant keys separate. Restrict an online issuer's account, provider, allowed certificate classes, principal templates, and maximum lifetime.

### 9.3 Authority state

Store principal links, device registrations, public keys, serials, sessions, policy revisions, revocation epochs, and audit receipts. Keep signing material in its key provider.

Start with a single writer and durable transactions for a small LAN. If replicated authorities are introduced, serialize refresh-token consumption, enrollment challenges, policy generation, and revocations through a strongly consistent authority store. Do not treat an eventually consistent cache as the source of authority.

## 10. SSO across desktop, mobile, and web

### 10.1 Common federation core

Use OIDC for user authentication and OAuth for delegated API access. Configure issuer, endpoints/JWKS policy, accepted algorithms, client IDs, audiences, redirect URIs, and claim mapping from trusted operator configuration.

Implement complete JWT and OIDC verification: trusted issuer/key provenance, algorithm/key-type consistency, signature, audience and applicable authorized-party checks, strict required time claims, and the initiating transaction's nonce. Reject malformed or conflicting claims. ID tokens are not general API bearer credentials. [R05](https://www.rfc-editor.org/rfc/rfc8725.html)

Cache issuer metadata and JWKS by trusted issuer and key purpose. Bound unknown-key refreshes and network retries. Never fetch arbitrary token-provided key URLs.

### 10.2 Desktop and headless flow

Desktop login uses the system browser, a short-lived loopback listener where appropriate, S256 PKCE, and a transaction-bound callback. Native applications are public clients; an embedded shared secret is not confidential-client authentication. [R01](https://www.rfc-editor.org/rfc/rfc7636.html)

A headless CLI may use Device Authorization when the authority supports it. Show the correct verification domain and code, respect polling intervals and cancellation, and avoid presenting approval as routine background work. [R03](https://www.rfc-editor.org/rfc/rfc8628.html)

Authentication creates a session. Credential requests then pass through policy admission and produce protocol-specific leases.

### 10.3 Mobile flow

Apple applications use `ASWebAuthenticationSession`. Android uses a supported authentication browser surface such as Auth Tab or Custom Tabs. Prefer verified claimed HTTPS/app links where supported; validate exact registered callbacks and the initiating transaction. [R27](https://developer.chrome.com/docs/android/custom-tabs/guide-auth-tab)

Use per-app OAuth client registrations and app-scoped token custody. Sharing the IdP's browser login session can reduce prompts; copying one refresh token among unrelated apps is not the SSO design.

Lifecycle states include `Suspended`, `Locked`, `UserInteractionRequired`, `ProviderUnavailable`, `Expired`, and `Revoked`. On resume, recheck authority expiry, provider availability, and policy/session generations before dispatch.

Treat reinstall, device migration, restored backups, and provider-key invalidation as distinct recovery events. Restored ciphertext is usable only when its original protection and device binding remain valid. Missing or invalidated keys require reauthentication and, where applicable, device re-enrollment. Never silently replace hardware custody with a software key or inherit the old device's assurance.

### 10.4 Web flow

For Caret web, use a same-origin BFF. The BFF completes OAuth, owns access/refresh tokens, and exposes a session API to the browser. RFC 10017, published August 2026, recommends the BFF architecture for sensitive/business applications. [R04](https://www.rfc-editor.org/rfc/rfc10017.html)

Proposed Caret behavior:

1. The browser invokes the BFF's login endpoint. The BFF creates a short-lived transaction bound to that browser session, generates state, an OIDC nonce, and S256 PKCE material, and redirects to the configured authority.
2. The authority authenticates the user, optionally with a passkey.
3. The BFF validates transaction state, issuer, and registered callback; exchanges the one-time code with its client authentication and PKCE verifier; validates the tokens; and consumes the transaction.
4. The BFF creates a new random opaque server-side session.
5. The browser sends its host-only Secure/HttpOnly session cookie.
6. Every state-changing command carries CSRF protection and reaches the shared authorization service.
7. The gateway obtains a workload credential/permit appropriate to that user and target; it does not accept a browser-supplied principal header as proof.
8. WebSocket upgrades validate the session and allowed origin, with bounded authorization on subsequent command messages.

Use appropriate SameSite rules. A dedicated short-lived callback transaction may need different cookie behavior from the established Strict session; test cross-site redirects without weakening the main session.

Use CSP and control script supply chains. HttpOnly prevents JavaScript from reading the cookie, but malicious same-origin code may still make authorized requests. Sensitive actions therefore need operation-level policy and, when required, fresh user verification.

Avoid long-lived tokens in localStorage. A browser-only OAuth profile can exist when a BFF cannot be deployed, but its token exposure and refresh constraints must be explicit.

### 10.5 WebAuthn and SSO across sites

Validate challenge, expected origin, RP ID, user presence/verification, credential binding, and relevant backup state. Maintain recovery through multiple authenticators or deliberate account recovery. Backup eligibility is not hardware attestation. [R06](https://www.w3.org/TR/webauthn-3/)

Use top-level redirects to an identity domain for SSO across independent applications. Each application maintains its own session; do not depend on third-party cookies or share a wildcard-domain application cookie.

Ordinary browsers use HTTPS/WSS gateways rather than a native SSH-agent socket or raw SSH transport. Privileged installed web environments such as Chromium IWAs have separate capabilities and should be an optional target, outside the portable browser baseline. [R29](https://developer.chrome.com/docs/iwa/direct-sockets)

### 10.6 Refresh and token binding

Use short-lived access tokens. Public-client refresh tokens require sender constraining or rotation with replay detection. Implement rotation atomically, with one in-flight refresh per session and explicit handling of crashes after token exchange. [R30](https://www.rfc-editor.org/rfc/rfc9700.html)

DPoP is an optional adapter with a dedicated key. It binds tokens to key possession; it does not replace TLS, authorize an operation by itself, or sign the complete HTTP body. Its per-request signing cost needs a separate budget. [R31](https://www.rfc-editor.org/rfc/rfc9449.html)

## 11. SSH, native services, and workload execution

### 11.1 Versioned SSH modes

|Mode|Behavior|
|-|-|
|Existing static V1|Existing explicit identity path, pinned host trust, no ambient agent|
|Broker-owned SSH|Broker/trusted launcher owns connection establishment and verifies the target host|
|Constrained agent|Explicit socket, exact key/certificate selector, qualified OpenSSH destination/session binding|
|Future native TLS|Separate qualified protocol adapter; never enabled by changing the local V6 bind address|

Do not let environment variables silently choose a different key source. Keep forwarding disabled by default and distinguish interactive terminal privileges from gateway/build privileges.

A claimed hostname is not sufficient agent destination enforcement. OpenSSH restrictions rely on cryptographic session binding and cooperating implementations. If that binding is unavailable, refuse the constrained-agent mode or use the broker-owned connection mode. [R32](https://www.openssh.org/agent-restrict.html)

A certificate may contain principals and recognized restrictions. Custom noncritical extensions can be ignored by generic SSH servers. Workspace and build-operation permissions must be enforced by Simple's gateway and execution verifier. [R25](https://fuchsia.googlesource.com/third_party/openssh-portable/+/refs/tags/V_10_0_P1/PROTOCOL.certkeys)

### 11.2 Workload authorization

The gateway derives the caller from a verified SSH principal, validated mTLS client identity, or validated OAuth/session credential. Server-authenticated TLS alone does not identify the caller. Host admission binds the execution grant to that caller or an explicitly verified delegation chain, and checks its host/audience, session or workload identity, approval requirements, environment digest, workspace/resource handles, operation, limits, and current generation.

The BFF's service credential identifies the BFF. Acting for a user additionally requires explicit, verified delegation; forwarding a user-ID header is insufficient.

LLM agents receive workload-specific authority bounded by host, project, task, tool/operation, lifetime, and resource budget. They do not inherit the user's unrestricted agent socket, CA keys, or a reusable administrative bearer token.

Containers are execution/isolation objects, not proof of identity. The host launches them only after admission, then provides scoped credentials via protected handles or a narrowly authorized broker endpoint.

### 11.3 Lease lifetimes

Initial policy defaults below are proposals, adjustable by deployment:

|Object|Starting default|Renewal and restrictions|
|-|-|-|
|Human authenticated session|8 hours, with idle policy|Sensitive operations may require fresher evidence|
|Interactive SSH certificate|1 hour|Renewable within the parent session; terminal privileges explicit|
|Agent/tool credential|15 minutes|Task-specific, attenuated, and revocable|
|Administrative permit|Single operation, up to 5 minutes|Fresh verification/approval as policy requires|
|Host certificate|7 days|Renew early; host identity lifecycle separate|
|Cached offline build authority|Up to 1 hour|Only for explicitly permitted operations and freshness bounds|

Actual validity is bounded by every relevant parent constraint, including session, grant, key validity, policy, approval, and revocation freshness. Renewal cannot silently broaden authority.

## 12. Session, revocation, concurrency, and recovery

### 12.1 Three revocation mechanisms

|Event|Local action|Remote action|
|-|-|-|
|Lock/logout|Revoke broker leases, clear eligible keys, advance session generation|Notify authority and close managed sessions according to policy|
|Credential/device revocation|Invalidate relevant caches|Publish signed revocation/trust revision or KRL|
|Active connection cutoff|Close managed transport/lease|Gateway or host terminates the corresponding session|
|Job cancellation|Record cancellation intent|Host applies explicit job policy and reports outcome|

OpenSSH KRLs affect public-key authentication and should be atomically published. Expiration/KRL changes do not by themselves recall an already authenticated connection. Session termination and long-running job handling are separate controls. [R33](https://man.openbsd.org/sshd_config)

User logout need not automatically kill every intentionally detached build. The grant must state whether the workload may outlive the human session, its maximum lease, and which revocations terminate it. No implicit infinite continuation.

### 12.2 Runtime context and generations

Bind security context to runtime-owned tasks. On child-task creation, explicitly attenuate authority. Clear it on completion, error, cancellation, and task reuse. Thread-local storage may optimize lookups but cannot define semantics for migrating coroutines.

Policy snapshots are immutable. Use atomic revision swaps and caches keyed by the relevant generation. A permit's effect boundary rechecks session/policy validity or commits against a defined generation guard.

For an irreversible or long-running effect, define its authorization linearization point and subsequent cancellation/lease rules. Rechecking only a UI handler at the beginning of a long asynchronous sequence is insufficient.

### 12.3 Durable operations

Use operation IDs and intent digests for idempotent enrollment, credential issuance, and remote dispatch. Retries report the same operation when appropriate; they do not create duplicate grants/jobs.

Serialize credential refresh per session and update the refresh family atomically. Losing the response after a one-time token rotation needs an explicit recover-or-reauthenticate outcome, not indiscriminate retry.

Use monotonic time for local elapsed lifetime, trustworthy UTC for external credential validity, and a service/boot incarnation to prevent stale handles surviving restart. Revalidate after suspend and clock discontinuity.

A crash must not resurrect an ephemeral lease from an unauthenticated cache file.

### 12.4 Audit

Record event type, principal/client, target, operation, policy/session revision, decision, provider protection level, correlation, and outcome. Redact secrets and sensitive payloads.

Use a bounded append pipeline with hash/MAC chaining and signed checkpoints where useful. A local chain alone cannot prove completeness against a compromised writer; external checkpoint anchoring provides stronger evidence.

Make audit durability an obligation: administrative issuance may require a durable intent before execution, while lower-risk reads may allow buffered logging. Batch flushes without silently changing the required guarantee.

## 13. Performance design

### 13.1 Routine operation path

The intended warm path is:

1. Read an immutable session snapshot.
2. Check expiry, generation, and revocation freshness.
3. Evaluate indexed local policy.
4. Use a matching scoped lease/connection.
5. Satisfy admission obligations, including any required durable audit intent, then dispatch with a typed permit.
6. Record the outcome using the operation's required audit durability.

A valid cached operation should not trigger browser login, central identity lookup, password hashing, provider discovery, or a new hardware signature unless the protocol or assurance profile requires it.

Hardware identities can authenticate a short-lived software session key when policy permits. That delegation carries smaller authority/lifetime and is explicitly reported as software session custody. A profile requiring every signature to remain hardware-backed cannot take this shortcut.

### 13.2 Data structures and caches

|Area|Proposed implementation|Required binding|
|-|-|-|
|Sessions and leases|Bounded indexed tables with generation-tagged handles|Caller, realm, session incarnation|
|Policy|Compiled operation IDs/bitsets plus bounded resource selectors|Policy revision and namespace|
|Parsed public keys|Immutable verified-key objects|Exact bytes, algorithm, validation rules/version|
|Verification cache|Bounded entries|Exact artifact digest, trusted issuer/realm, key revision, algorithm, signed purpose/domain, validation-rule version, and expected-claim context|
|Connection pool|Per-security-context pool|Principal, device, target identity, scope, assurance, transport, policy/session generation|
|Refresh|Single in-flight task per refresh family|Client, session, audience/scope and key binding|
|Expiry|Bounded timer structure|Monotonic deadline and boot incarnation|
|Negative cache|Short bounded entries|Prevent unknown-key/issuer miss storms without hiding real rotation|

Use keyed/bounded maps for attacker-controlled keys. Avoid full policy scans or reparsing large SDN on every operation. No cache extends a credential's validity.

Every verification-cache use still checks current expiry, revocation freshness, and policy/session generation. Cache cryptographic work separately from changing authorization decisions.

### 13.3 Crypto and transport optimization

Select CPU acceleration once per provider instance. Keep short buffers bounded, reduce copies at the secure boundary, and precompute only immutable public material.

Benchmark fixed-base Ed25519 optimization and validated-public-key caching before changing arithmetic. Do not remove canonicality/subgroup checks or enable unreviewed batch verification to improve a benchmark.

Use TLS resumption and partitioned SSH multiplexing where qualified. Do not allow replayable TLS 0-RTT for enrollment, credential issuance, revocation, login mutation, or command dispatch. [R34](https://www.rfc-editor.org/rfc/rfc8446.html)

BLAKE3's official implementation supports SIMD and optional parallel processing. Evaluate it for large content hashes, not as an automatic replacement for every tiny protocol digest. [R35](https://github.com/BLAKE3-team/BLAKE3)

GPU offload is outside the initial security path: the proposed optimization focus is bounded CPU/provider operations and reduced round trips. Any future bulk verification offload requires its own measurement, trust, and secret-residence analysis.

### 13.4 Initial performance budgets

These are proposed investigation thresholds for a representative warm desktop, not supported-platform guarantees:

|Metric|Initial goal|
|-|-|
|Unused security feature|No broker/network/key-provider initialization on compiler/local-build path|
|In-process cached authorization|p95 under 100 microseconds, excluding IO/crypto|
|Warm local broker round trip|p95 under 1 millisecond, excluding hardware/user interaction|
|Repeated authorized build dispatch|No central SSO request while bounded authority remains valid|
|Password unlock|Deliberately tuned latency; starting product range 250–750 ms on supported devices|
|Mobile hardware operations|Separate provider/queue/user-verification distributions, no desktop latency promise|

Record p50/p95/p99, CPU/ISA, OS version, provider build, protection level, payload size, concurrency, allocations, peak memory, and battery/thermal behavior.

Measure cold and warm startup, 64-byte through 1-MiB AEAD inputs, public-key operations, full/resumed handshakes, classical/hybrid KEX, cache hits/misses, refresh storms, negative cases, and mobile resume.

Include x86-64, Arm64, and qualified SimpleOS targets. Use the Spark and AMD AI Max hosts as end-to-end examples, with actual hardware/software versions recorded during implementation.

## 14. Caret experience and configuration

### 14.1 Shared application service

Caret GUI, TUI, CLI, and A2UI invoke the same login, unlock, inspect, approve, revoke, and connect commands. They present realm, account, device, achieved key protection, lease target/scope, expiry, and required action.

Render metadata as metadata. A saved “authenticated” flag or permission snapshot is not proof that a current session or permit exists.

A2UI and LLM clients receive bounded public projections and action IDs. User confirmation for a privileged operation displays the concrete host, action, workspace, and scope. It returns an approval intent to the authority; the UI cannot mint a grant locally.

### 14.2 SDN policy

Use SDN for operator configuration. Protocols such as OIDC/JWT and WebAuthn retain their standardized JSON/CBOR formats.

The following lists proposed semantic configuration fields rather than asserting that the current parser accepts this syntax:

~~~text
security
  realm
  enabled_features
  architecture_roots
  required_gate_coverage

  assurance_profiles
    local_software
    hardware_identity
    verified_admin
    offline_build

  crypto
    approved_algorithms
    provider_requirements
    permitted_fallbacks
    hybrid_kex_policy

  sso
    trusted_issuers
    clients_and_redirects
    claim_mappings
    refresh_policy

  credentials
    ssh_modes
    maximum_lifetimes
    host_and_principal_rules

  policy
    operation_scopes
    delegation_limits
    offline_freshness
    audit_obligations
~~~

Source policy supplies mandatory minima; deployment configuration may tighten them through defined merge rules. Workspace files cannot weaken the host's trust roots, disable mandatory gates, or request a more privileged provider.

Compile configuration to a typed, immutable policy snapshot and a public diagnostic projection. Show the selected provider and why alternatives were rejected.

## 15. Implementation plan

### Phase 0 — Establish one authority model

**Work:** pin the implementation revision; inventory active security manifests and weave paths; define semantic types and directional containment; split requirements from verified identity; reconcile gate/resolver APIs; strengthen task context; specify wire-version and durability rules.

**Exit:** negative tests demonstrate that forged metadata, broad requested wildcards, stale contexts, and missing gates cannot authorize privileged effects.

### Phase 1 — Local custody and qualified providers

**Work:** provider capability registry; purpose-specific key operations; encrypted-vault envelope; Linux/Windows/macOS adapters; optional qualified accelerated crypto; error/cancellation contracts; preserve static SSH V1.

**Exit:** each advertised profile reports achieved protection, rejects unsupported requirements, and survives lock, crash, and cleanup scenarios without secret export or silent downgrade.

### Phase 2 — Private authority and SSH integration

**Work:** trusted authority descriptors; enrollment proof; separate CA roles; certificate issuance; signed trust/KRL publication; broker-owned SSH; constrained-agent interoperability where qualified; execution-grant binding.

**Exit:** two or more desktop host platforms interoperate with wrong-host, wrong-principal, stale-trust, replay, and active-session-revocation tests.

### Phase 3 — Web and mobile SSO

**Work:** complete JWT/JWKS and OIDC validation; PKCE transactions; BFF/session API; WebAuthn; iOS and Android lifecycle/key providers; per-client refresh families; explicit identity linking.

**Exit:** login, step-up, refresh, logout, multi-tab/multi-app concurrency, background/resume, and browser attack cases pass against the same server authorization kernel.

### Phase 4 — BSD and SimpleOS completion

**Work:** FreeBSD first, then individually qualified OpenBSD/NetBSD adapters; capability-based SimpleOS service; entropy/time/storage/IPC evidence; headless and offline profiles.

**Exit:** each platform passes the common conformance suite plus its native boundary and durability tests. Missing hardware capability remains an explicit unsupported profile.

### Phase 5 — Performance and release qualification

**Work:** representative benchmarks; crypto/backend code-generation review; load/renewal testing; versioned migration; recovery exercises; optional native mTLS and mandatory-PQ profiles where qualified.

**Exit:** publish measured provider/platform support, supported wire versions, achieved assurance, performance distributions, and outstanding exclusions.

### Parallel delivery lanes

|Lane|Owns|Dependency|
|-|-|-|
|Domain/compiler|Types, policy compiler, MDSOC gates, task context|Establish contracts first|
|Providers|OS custody, IPC, retained IO, accelerated crypto|Consume stable provider contracts|
|Protocols/authority|OIDC, WebAuthn, SSH issuance, trust and revocation|Consume identity/session/permit contracts|
|Clients/qualification|Caret, mobile, BFF, integration scenarios and benchmarks|Build against typed service interfaces|

Avoid parallel implementations of policy, token validation, or key storage inside individual clients.

### Migration order

Deploy new readers/validators before new issuers. Keep V1 profiles intact and introduce explicit V2 modes. Migrate reusable codecs with compatibility re-exports. Reconcile one active policy source before removing legacy helpers. Preserve publication and cleanup receipts across wrappers.

## 16. Acceptance and verification plan

|Area|Required scenarios|
|-|-|
|MDSOC closure|Nested-module bypass, missing gate, disabled weave, dynamic export bypass, unsafe FFI edge, deny ignored by caller|
|Context|Forged user attributes, caller-chosen task ID, task reuse, coroutine migration, cancellation leak, anonymous default|
|Policy|Directional wildcard tests, attenuation, role/capability distinction, old policy generation, expired approval|
|Filesystem|Symlink and traversal escape, case/Unicode/path differences, renamed ancestor, stale handle, partial publication|
|Crypto|Known-answer vectors, malformed lengths, strict signature acceptance, nonce/rekey limits, backend disagreement, failure downgrade|
|Custody|Wrong OS caller, same-user hostile-app scenario, unavailable hardware, lock during signing, secret leakage, wipe evidence|
|Enrollment|Wrong authority, replay, swapped public key, pending registration mistaken for approval, challenge expiration|
|OIDC/OAuth|Wrong issuer/audience/nonce, algorithm confusion, malformed times, unknown-key storm, callback/code replay, refresh race|
|WebAuthn|Wrong origin/RP/challenge, missing required verification, backup-policy mismatch, recovery/account-link errors|
|Browser|CSRF, sibling-origin requests, WebSocket origin/session validation, XSS impact, callback cookie behavior, multi-tab logout|
|SSH|Wrong host pin/CA/principal, ignored extensions, forged destination label, incompatible agent, forwarding, KRL and active session|
|Mobile|Background, suspension, process death, network loss, locked provider, user cancellation, resume after revocation|
|Workloads|Agent scope escalation, reused human connection, wrong environment digest, detached-job lease/cancellation|
|Recovery|Crash at each durable transition, duplicate request, snapshot rollback, clock jump, stale handles after restart|
|Performance|Cold/warm, queue saturation, cache miss, expiry/revocation storms, constrained network, battery and thermal effects|

Use existing SSpec/test infrastructure, standard protocol vectors, fuzzing of bounded parsers, and real cross-platform integration. Source tests that mirror implementation do not establish boundary behavior.

Release claims must be per provider and platform: a software-protected profile may ship before a hardware-required profile, but its public description must match the achieved protection.

## 17. Decision record

Adopt these decisions as the starting implementation contract:

1. One canonical policy kernel and typed application API.
2. Compile-time MDSOC routing plus mandatory runtime effect admission.
3. Existing security layers preserved; new features/targets represented orthogonally.
4. Separate user, device, host, workload, issuer, and approver identities.
5. Ed25519 software and qualified P-256 hardware profiles, selected by capability and policy.
6. Existing crypto ownership reused; production speed and side-channel properties qualified separately.
7. Optional desktop broker, app-scoped mobile service, and BFF-based browser client.
8. Standard OIDC/WebAuthn/SSH/TLS protocols with versioned Simple contracts.
9. Explicit trust bootstrap, bounded offline authority, and separate active-session revocation.
10. Performance gains primarily from indexed local admission, scoped connection reuse, single-flight renewal, and lazy providers.

## 18. Sources

Repository links below are pinned to the reviewed release snapshot. Standards and platform documentation were checked on 29 November 2026. Sources establish existing behavior or protocol/platform constraints; the proposed types, lifetimes, budgets, module placement, and rollout are design decisions.

### Repository

* [S01](https://github.com/ormastes/simple/blob/a9ebfcfe43ed1906ceae857ec5453e8f1b1db13a/src/compiler/85.mdsoc/security.spl) — MDSOC security integration
* [S02](https://github.com/ormastes/simple/blob/a9ebfcfe43ed1906ceae857ec5453e8f1b1db13a/src/lib/common/jwt/verify.spl) — JWT signature verifier
* [S03](https://github.com/ormastes/simple/blob/a9ebfcfe43ed1906ceae857ec5453e8f1b1db13a/src/lib/nogc_sync_mut/security/auth/credential_store.spl) — Generic credential store
* [S04](https://github.com/ormastes/simple/blob/a9ebfcfe43ed1906ceae857ec5453e8f1b1db13a/src/app/orchestrator/server_ssh_transport_v1.spl) — SSH transport V1
* [S05](https://github.com/ormastes/simple/blob/a9ebfcfe43ed1906ceae857ec5453e8f1b1db13a/src/app/orchestrator/host_identity_key_v1.spl) — Identity key codec and purpose-bound signing
* [S06](https://github.com/ormastes/simple/blob/a9ebfcfe43ed1906ceae857ec5453e8f1b1db13a/src/lib/nogc_sync_mut/io/host_identity_store_linux_v1.spl) — Linux protected identity store
* [S07](https://github.com/ormastes/simple/blob/a9ebfcfe43ed1906ceae857ec5453e8f1b1db13a/src/lib/nogc_sync_mut/io/host_identity_store_windows_v1.spl) — Windows protected identity store
* [S08](https://github.com/ormastes/simple/blob/a9ebfcfe43ed1906ceae857ec5453e8f1b1db13a/src/app/orchestrator/host_authenticated_service_v6.spl) — Authenticated local host service V6
* [S09](https://github.com/ormastes/simple/blob/a9ebfcfe43ed1906ceae857ec5453e8f1b1db13a/src/app/orchestrator/controller_authority_issue_v1.spl) — Controller grant and approval issuance
* [S10](https://github.com/ormastes/simple/blob/a9ebfcfe43ed1906ceae857ec5453e8f1b1db13a/src/lib/nogc_sync_mut/io/local_authority_policy_v1.spl) — Installed local authority policy
* [S11](https://github.com/ormastes/simple/blob/a9ebfcfe43ed1906ceae857ec5453e8f1b1db13a/src/lib/common/crypto/aes_gcm.spl) — Common AES-GCM implementation
* [S12](https://github.com/ormastes/simple/blob/a9ebfcfe43ed1906ceae857ec5453e8f1b1db13a/src/lib/common/crypto/dyn_facade.spl) — Dynamic crypto facade
* [S13](https://github.com/ormastes/simple/blob/a9ebfcfe43ed1906ceae857ec5453e8f1b1db13a/src/lib/common/crypto/ed25519.spl) — Common Ed25519 implementation
* [S14](https://github.com/ormastes/simple/blob/a9ebfcfe43ed1906ceae857ec5453e8f1b1db13a/src/lib/nogc_sync_mut/security/aspects/auth_advice.spl) — Runtime authentication advice
* [S15](https://github.com/ormastes/simple/blob/a9ebfcfe43ed1906ceae857ec5453e8f1b1db13a/src/lib/nogc_sync_mut/security/enforcement/capability.spl) — Capability semantics and filesystem wrappers
* [S16](https://github.com/ormastes/simple/blob/a9ebfcfe43ed1906ceae857ec5453e8f1b1db13a/src/lib/nogc_sync_mut/security/auth/context_propagation.spl) — Task and legacy context propagation
* [S17](https://github.com/ormastes/simple/blob/a9ebfcfe43ed1906ceae857ec5453e8f1b1db13a/src/lib/nogc_sync_mut/oidc/id_token.spl) — OIDC ID token validator
* [S18](https://github.com/ormastes/simple/tree/a9ebfcfe43ed1906ceae857ec5453e8f1b1db13a/src/lib/common/crypto) — Common crypto directory
* [S22](https://github.com/ormastes/simple/blob/a9ebfcfe43ed1906ceae857ec5453e8f1b1db13a/src/lib/nogc_sync_mut/io/host_identity_store_v1.spl) — Identity store platform wrapper

### Standards and platform documentation

* [R01](https://www.rfc-editor.org/rfc/rfc8252.html) — RFC 8252 — OAuth for native apps
* [R02](https://www.rfc-editor.org/rfc/rfc7636.html) — RFC 7636 — PKCE
* [R03](https://www.rfc-editor.org/rfc/rfc8628.html) — RFC 8628 — Device Authorization
* [R04](https://www.rfc-editor.org/rfc/rfc10017.html) — RFC 10017 — OAuth for browser applications
* [R05](https://openid.net/specs/openid-connect-core-1_0.html) — OpenID Connect Core 1.0
* [R06](https://www.w3.org/TR/webauthn-3/) — W3C WebAuthn Level 3
* [R07](https://www.rfc-editor.org/rfc/rfc8032.html) — RFC 8032 — EdDSA
* [R08](https://developer.apple.com/documentation/security/protecting-keys-with-the-secure-enclave) — Apple Secure Enclave key protection
* [R09](https://developer.android.com/privacy-and-security/keystore) — Android Keystore
* [R10](https://www.rfc-editor.org/rfc/rfc8439.html) — RFC 8439 — ChaCha20-Poly1305
* [R11](https://www.rfc-editor.org/rfc/rfc10024.html) — RFC 10024 — TLS hybrid key agreement
* [R12](https://www.openssh.org/pq.html) — OpenSSH post-quantum guidance
* [R13](https://csrc.nist.gov/News/2023/nist-releases-fips-186-5-and-sp-800-186) — NIST FIPS 186-5 announcement
* [R14](https://csrc.nist.gov/Projects/cryptographic-module-validation-program/validated-modules) — NIST cryptographic module validation
* [R15](https://learn.microsoft.com/en-us/windows/win32/seccertenroll/cng-key-storage-providers) — Windows CNG key storage providers
* [R16](https://learn.microsoft.com/en-us/windows/win32/api/dpapi/nf-dpapi-cryptprotectdata) — Windows DPAPI
* [R17](https://learn.microsoft.com/en-us/windows/win32/ipc/named-pipe-security-and-access-rights) — Windows named-pipe security
* [R18](https://www.man7.org/linux/man-pages/man7/unix.7.html) — Linux Unix socket credentials
* [R19](https://specifications.freedesktop.org/secret-service/latest-single/) — Secret Service specification
* [R20](https://developer.apple.com/documentation/uikit/extending-your-app-s-background-execution-time) — Apple background execution
* [R21](https://man.freebsd.org/cgi/man.cgi?query=capsicum&sektion=4) — FreeBSD Capsicum
* [R22](https://man.openbsd.org/pledge.2) — OpenBSD pledge
* [R23](https://man.openbsd.org/unveil.2) — OpenBSD unveil
* [R24](https://www.rfc-editor.org/rfc/rfc9106.html) — RFC 9106 — Argon2
* [R25](https://fuchsia.googlesource.com/third_party/openssh-portable/+/refs/tags/V_10_0_P1/PROTOCOL.certkeys) — OpenSSH certificate format
* [R26](https://www.rfc-editor.org/rfc/rfc8725.html) — RFC 8725 — JWT best practices
* [R27](https://developer.apple.com/documentation/authenticationservices/aswebauthenticationsession) — Apple web authentication sessions
* [R28](https://developer.chrome.com/docs/android/custom-tabs/guide-auth-tab) — Android Auth Tab
* [R29](https://developer.chrome.com/docs/iwa/direct-sockets) — Chromium IWA Direct Sockets and ordinary web limitations
* [R30](https://www.rfc-editor.org/rfc/rfc9700.html) — RFC 9700 — OAuth security
* [R31](https://www.rfc-editor.org/rfc/rfc9449.html) — RFC 9449 — DPoP
* [R32](https://www.openssh.org/agent-restrict.html) — OpenSSH agent destination restrictions
* [R33](https://man.openbsd.org/sshd_config) — OpenSSH server configuration and revocation
* [R34](https://www.rfc-editor.org/rfc/rfc8446.html) — RFC 8446 — TLS 1.3
* [R35](https://github.com/BLAKE3-team/BLAKE3) — Official BLAKE3 implementation
* [R36](https://www.rfc-editor.org/rfc/rfc5869.html) — RFC 5869 — HKDF
