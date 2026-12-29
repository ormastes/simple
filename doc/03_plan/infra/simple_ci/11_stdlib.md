# Pure Simple standard library and evidence contracts

**Proposed API and implementation plan · 28 December 2026**  
[Report index](00_report.md) · [Minimum workflow](03_minimum.md) · [Repository boundaries](01_repositories.md)

## Refresh 2026-12-28 (release/1.0.0 @ 2224c8a5)

Observed links keep their `76003171` pin. The chosen baseline is release `2224c8a5`.

- Native SSH work now starts from the release client. It already owns `TcpStream` but imports SimpleOS modules (`src/os/apps/ssh_client/connection/ssh_connection.spl:12-16,58`).
- `ssh_sffi.spl` is not a working path: none of its 23 `rt_ssh_*`/`rt_sftp_*` externs has a definition in `src/runtime`, `src/compiler_rust/runtime/src` or `src/compiler_rust/compiler/src` (`src/lib/nogc_sync_mut/io/ssh_sffi.spl:16-19`).
- Unknown-field rejection is new CI-layer work. The strict decoder rejects duplicates only (`src/lib/common/sdn/strict_v1.spl:275,419`).
- SDK1 adds native Ed25519 timing and a constant-time review before any key is used (`doc/03_plan/infra/security/security_sso_qualification_report_v1.md:55,69`).
- Proposed surfaces now name explicit tiers, because the resolver takes the first family that matches (`src/compiler_rust/compiler/src/module_resolver/mod.rs:26`). The KMS client is new; `std.security.kms_provider` is what exists (`src/lib/nogc_sync_mut/security/mod.spl:8`).
- CI records extend the existing pipeline path: `CheckPlanV1` references `PipelineV1`, and `ExecutionReceiptV1` wraps the runner's receipts (`src/lib/common/contracts/orchestration/ci_v1.spl:36`, `src/app/ci/pipeline_runner.spl:80`).

All seven capabilities receive reusable Simple SDK interfaces. Small value types and offline verification belong in the standard library. Device and network clients load only when selected. Server startup, databases, production policies, deployment credentials and operational administration stay in the products. A compiler install must keep working without a daemon, network, credentials or TPM.

## Public surfaces and ownership

Names below are proposed import paths. Resolve existing aliases and exports before adding new ones. A facade may re-export an existing implementation. Give each type one definition and one serialization owner.

Import every surface by tier, as [the TPM plan](../simple_ci_components/06_tpm_stdlib.md) does. The seed resolver takes the first family that matches, `nogc_sync_mut` or `nogc_async_mut` before `common`, and reports no duplicate. A bare `std.security.*`, `std.container` or `std.orchestration` import can therefore bind to the wrong family. When one surface spans directories, do not reuse a module file name across them, and give only one of them a package marker.

| SDK surface | Proposed callable operations | Private implementation and consuming product |
|---|---|---|
| `std.common.scv.*`, `std.nogc_sync_mut.scv.*` | Capture snapshot, enumerate missing objects, admit, restore, verify tree | Shared manifest and closure types. Reuse the compiler's local capture adapter and SCV client. Gateway owns admission storage. |
| `std.common.ci.*` (with `std.common.ci.verify`), `std.nogc_sync_mut.ci.*` | Submit, read status, fetch evidence, decode, validate bindings, verify historical proof, assess eligibility | Pure records and verification in the SDK. SCI owns policy resolution, leases and publication. |
| `std.common.security.ssso.*`, `std.nogc_sync_mut.security.ssso.*` | Begin login, complete challenge, lease, revoke, inspect trust, validate permit | Existing security contracts and broker client. Authority and enrollment state stay in `ssod`. A running broker depends on the ID0 daemon in [the SSSO plan](../simple_ci_components/09_ssso.md); `ssecd` has no listener today. |
| `std.common.security.kms.*`, `std.nogc_sync_mut.security.kms.*` | Submit approved evidence, query a pending decision, resolve pinned public key version | New restricted client with typed responses. It does not wrap the existing public `std.security.kms_provider`; see [the KMS plan](../simple_ci_components/10_kms.md). Generic provider operations are for the signer product only. |
| `std.common.security.tpm2.*`, `std.nogc_sync_mut.security.tpm2.*` | Probe, open, quote, verify quote, close and qualified local signing | Bounded device codecs and optional platform session owners. The broker owns handles. |
| `std.nogc_sync_mut.container.*`, `std.nogc_async_mut.container.*` | Inspect capabilities, prepare contained job, launch, observe, seal and dispose | Reuse runtime and SOSIX providers. Enforce access to privileged operations through a supervisor. Align with the open `container_app_provider_import_bypass_2026-11-13` TODO, which moves `pipeline_runner.spl` onto this facade. |
| `std.common.contracts.orchestration.*`, `std.nogc_sync_mut.orchestration.*` | Reserve, bind grant, dispatch, renew, cancel, inspect assignment, settle | Existing SDK orchestration owners, including `src/lib/common/contracts/orchestration/ci_v1.spl` for pipelines and jobs, plus a client adapter. No second job or pipeline type and no second CI scheduler. Product owns scheduler and inventory state. |

Add cross-product records under `src/lib/common/contracts/ci/`, validation under `src/lib/common/ci/` and narrow export modules following the active SDK's standard layout. Keep blocking I/O owners in `src/lib/nogc_sync_mut/` and bounded service integration in `src/lib/nogc_async_mut/`. Reuse platform bindings through SOSIX or a reviewed OS/device SFFI. Do not import `src/app`, compiler driver or SimpleOS app modules into the standard library. Extract reusable leaves downwards and adapt their former callers.

Compile in dependency order. Start with bytes, bounds, time values, strict SDN and vetted crypto. Add immutable identifiers and records, pure validators, then platform providers, then clients. Compose services last. Inject clocks, verifiers, key references and stores through explicit interfaces. Prevent process-wide mutable trust and implicitly initialized sessions.

## Existing contracts to extend

The release [distributed contracts](https://github.com/ormastes/simple/blob/76003171f3fdf45ce708aab0aff2dc8dda1fa105/src/lib/common/contracts/distributed_control_v2.spl) define `ExecutionEnvironmentV2`, `ExecutionGrantV2` and `OperationEnvelopeV2`. Keep their existing validator, wire encoding and semantics. The [V2 codec](https://github.com/ormastes/simple/blob/76003171f3fdf45ce708aab0aff2dc8dda1fa105/src/lib/common/contracts/distributed_control_codec_v2.spl) bounds records at 65,536 bytes. Preserve host, target, runtime, SDK, ABI, isolation and toolchain separately. Require agreement between the existing values and the CI wrapper at every boundary. A malformed V2 object cannot acquire authority by being wrapped.

One CI execution path applies. [`ci_v1.spl`](https://github.com/ormastes/simple/blob/2224c8a5193016deaadd177a6196498c888e0f89/src/lib/common/contracts/orchestration/ci_v1.spl) already defines `PipelineV1`, `JobV1`, `PipelineJobV1`, `OrderedJobV1` and `expand_pipeline`, and [`pipeline_runner.spl`](https://github.com/ormastes/simple/blob/2224c8a5193016deaadd177a6196498c888e0f89/src/app/ci/pipeline_runner.spl) already runs them and writes unsigned `JobReceiptV1` and `RunReceiptV1` records. Extend these. On 2026-12-28 `pipeline_runner_spec` passed 7 of 8; the `native-container` lane is the open one ([record](../../../08_tracking/bug/interp_file_atomic_write_mode_unbound_2026-12-28.md)). Because the standard library must not import `src/app`, the adapter that builds an `ExecutionReceiptV1` from those receipts stays on the application side.

Use a strict, versioned CI record profile over the existing [strict SDN decoder](https://github.com/ormastes/simple/blob/76003171f3fdf45ce708aab0aff2dc8dda1fa105/src/lib/common/sdn/strict_v1.spl) and [canonical encoder](https://github.com/ormastes/simple/blob/76003171f3fdf45ce708aab0aff2dc8dda1fa105/src/lib/common/sdn/encode.spl). Reuse [SHA-256](https://github.com/ormastes/simple/blob/76003171f3fdf45ce708aab0aff2dc8dda1fa105/src/lib/common/crypto/sha256.spl) for content identity and a qualified signature implementation such as the [Simple Ed25519 facade](https://github.com/ormastes/simple/blob/76003171f3fdf45ce708aab0aff2dc8dda1fa105/src/lib/common/crypto/ed25519.spl) for an explicitly approved profile. Validate native interoperability, key protection and production suitability before enabling a provider. Keep fast non-cryptographic cache indexes private to lookup.

The decoder is generic SDN. It enforces source, depth and node limits and rejects duplicate keys and columns, but it has no record schema and does not reject unknown fields. The CI record layer must add that in SDK1: declare the allowed keys of every record and nested object and refuse any other. The [orchestration resource contract](https://github.com/ormastes/simple/blob/2224c8a5193016deaadd177a6196498c888e0f89/src/lib/common/contracts/orchestration/resource_v1.spl) already does this with `only_known`; reuse or extract that pattern. Acceptance: one unknown field at each nesting level of each record type yields a typed rejection. SDK2 clients and K0 depend on it.

## Record graph

| Canonical object | Required content and owner |
|---|---|
| `CiSourceSnapshotV1` | Named with the `Ci` prefix because `SourceSnapshotV1` is already defined three times (`src/lib/common/source/contracts.spl:4`, `src/lib/common/source_change/contracts_v1.spl:47`, `src/compiler/10.frontend/source_view.spl:80`). SCV binds repository ID, source kind, immutable base or revision, file selection policy, effective tree digest and change manifest where applicable. `source_digest` identifies the canonical snapshot. |
| `CheckPlanV1` | Signed policy wrapper. It is unsigned only in advisory MIN-A; central mode rejects an unsigned plan. It references an existing `PipelineV1` (`ci_v1.spl`) by digest and does not redefine jobs. SCI binds profile, required and advisory check sets, fixtures, control cases, exact harness and toolchain, expected outputs, shard count and policy. |
| `TaskGrantV1` | SCI binds realm, project, candidate, source and plan digests, job, attempt, runner and runner key, boot identity, lease epoch, mode, nonce, issuance and expiry, permit digest, environment and V2 grant. Include resource limits, immutable image and revocation generation. |
| `ExecutionReceiptV1` | Signed, grant-bound envelope derived from the local unsigned `JobReceiptV1`/`RunReceiptV1` (`src/app/ci/pipeline_runner.spl:80,94`). Supervisor binds grant digest and assignment, actual runner/boot, mode, isolation, image, executable identity, protected case observations, start and completion, resource usage, typed exit, sealed log and artifact manifest digests. |
| `SettlementV1` | Orchestrator signs the current assignment, grant digest, receipt digest, controller generation, terminal state and accepted time after fencing checks. One accepted terminal record per attempt. |
| `CIResultV1` | KMS binds source, candidate, grant, receipt, settlement, evidence and plan digests, job, attempt, runner, mode, result, policy, signer host and instance, result key ID/version, purpose, signed time and audit ID. |
| `GateDecisionV1` | SCI binds tested revision, expected base, current policy, required set, all accepted job result digests, reason, evaluation time, authority and publication destination. Store in the protected decision journal. |

In these records, `runner_id` is a wire field name that carries the already registered `worker_id` (`worker_auto_registration_v1.spl`), not a second identity. `lease_epoch` means the per-attempt CI lease only. The pane `lease_epoch` (`host_agent_pane_v4.spl`) and the placement-memory `lease_epoch` are unrelated and are never compared with it.

Compute each digest over the exact versioned body bytes. Keep the digest outside the object it identifies. Sign an envelope that authenticates type, purpose and canonical body with the selected key. Keep signer identity, key generation and algorithm profile inside the authenticated data and compare against installed trust. The receipt signs the grant binding. A completion quote separately covers the receipt digest and fresh challenge. Settlement and result references follow in order. Store original signatures and any external proof alongside the body. An audit completion record references the final envelope digest and provider operation ID, avoiding a self-reference.

In 1A or 1B, an offline local controller issues a distinct advisory grant under its local identity and maintains a local assignment journal. The local supervisor and broker record the same execution facts. Use a separately typed `LocalResultV1` signed for the corresponding advisory purpose. Label it advisory everywhere. Mark absent central identities explicitly. No local key can produce a centrally trusted settlement or result. A later authorized central run starts with a fresh grant for the admitted source.

## Encoding and verification rules

1. Use valid UTF-8, exact field names, stable order, bounded integer ranges and explicit UTC time units. Use integer milliseconds for wire times and durations, preserving monotonic measurements separately. Reject floats, duplicate or unknown fields, malformed text, implicit coercions, omitted required fields and noncanonical inputs. Encode digests as lower-case hex with a schema-defined algorithm. Sort set-valued fields by a defined byte key and reject duplicates. Preserve order where meaningful.
2. Use a length-bounded frame with a four-byte unsigned big-endian length followed by the exact record bytes. Start with a 65,536-byte control record ceiling, nesting limit 16 and validated per-field bounds. Supply larger closures through authorized digest references and a separate bounded transfer. Apply limits before allocating or traversing. Confirm strict decoding and byte-identical re-encoding before verification.
3. Assign a distinct versioned payload type per purpose. Use the [DSSE pre-authentication encoding](https://github.com/dsse-lf/dsse/blob/master/protocol.md) for the signed type and exact payload bytes. Pin permissible key purposes and algorithms outside the message. The native transport may carry the typed proof as SDN. Claim DSSE envelope interoperability only after a separate standard envelope round trip. Reject version substitution and ambiguous routing.
4. Resolve identity and trust from the installed verifier configuration. Verify signatures, exact input references, project, attempt and epoch, validity window, authorized signer purpose, coverage and closure. Return separate results for historical integrity, policy eligibility and test outcome. An authentic failure cannot become a pass. A stale trust view can support dated verification but blocks a live gate.
5. For external supply-chain consumers, export a versioned [in-toto Statement](https://github.com/in-toto/attestation/blob/main/spec/v1/statement.md) with artifact subjects and an appropriate predicate. Use [SLSA provenance](https://slsa.dev/spec/v1.2/build-provenance) for build provenance and a distinct test predicate for test results. Sign the exported bytes with their authorized purpose. Record the native evidence digest. Changing serialization requires a new signature.

## Native SSH work

### What exists

The release client is under `src/os/apps/ssh_client`: [`connection/ssh_connection.spl`](https://github.com/ormastes/simple/blob/2224c8a5193016deaadd177a6196498c888e0f89/src/os/apps/ssh_client/connection/ssh_connection.spl), [`connection/packet_stream.spl`](https://github.com/ormastes/simple/blob/2224c8a5193016deaadd177a6196498c888e0f89/src/os/apps/ssh_client/connection/packet_stream.spl) and [`connection/channel_state.spl`](https://github.com/ormastes/simple/blob/2224c8a5193016deaadd177a6196498c888e0f89/src/os/apps/ssh_client/connection/channel_state.spl), plus auth, KEX, channel, known-hosts, user-key and SFTP modules. It negotiates `curve25519-sha256`, `ssh-ed25519` and `aes256-gcm@openssh.com` only (`ssh_connection.spl:612-613`) and starts a client rekey at soft limits (`ssh_connection.spl:685-687`). Start from these files. `ssh_client_session.spl` exists only on `main` and is not the base.

`src/lib/nogc_sync_mut/io/ssh_sffi.spl` names a Rust and libssh2 stack, but its externs have no definitions in the runtime sources. It is not an existing working path. Source availability does not demonstrate a qualified host transport.

### What blocks reuse

| Coupling | Where |
|---|---|
| Socket ownership | `ssh_connection.spl:58,190` and `packet_stream.spl:15,40` hold a hosted `TcpStream` |
| SimpleOS server modules | `ssh_connection.spl:12-16`, `packet_stream.spl:8-9` import `os.apps.sshd.*` |
| Kernel log | `src/os/apps/sshd/ssh_transport.spl:8` imports `os.kernel.log.klog_api` |
| SimpleOS crypto | `ssh_cipher_live.spl:5` and `ssh_kex_core.spl:7-8` import `os.crypto.*` |
| Runtime AEAD boundary | `ssh_cipher_live.spl:9-13` declares `rt_*` AES-GCM externs |

### Work

1. Cut the SimpleOS imports. Inject logging; use `std` crypto or extract the leaf into `std`.
2. Move the shared packet, KEX, AEAD, session, key verification and channel code below `src/os`. The standard library must not import `src/os` or `src/app`. Keep the codec and state code free of sockets. SDK0 sets the module names.
3. Qualify the client on a Linux host over the existing hosted `TcpStream`: bounded partial I/O, deadlines, server pinning, public-key client authentication, rekey, clean shutdown and fixed command transport.
4. Build the hosted server side. The current `sshd` cannot serve a hosted session and has no forced command; see [the KMS plan](../simple_ci_components/10_kms.md). This blocks K1. Keep host key and client proof handles outside the packet state. Do not add general shell capability to the signer binary.
5. List the AEAD externs in the non-Simple boundary inventory, or replace them, and verify they link in the native build.

`src/os` is `phase1_frozen` for `simple-os` (`config/check/frozen_migrated_sources.sdn:20`). The new shared library lands in `simple`; changes to the SimpleOS callers follow the freeze routing. Owner decision, 2026-12-29: the library lands in `simple` first. The SimpleOS callers then move to it in `simple-os`, and that change removes the old protocol copy.

Test both directions against independent implementations in a controlled conformance environment. Include truncated packets, bad signatures, incorrect server pins, unsupported negotiation, unavailable algorithms, fragmented traffic, channel exhaustion, reconnect and forced key rotation. Use [SSH transport](https://www.rfc-editor.org/rfc/rfc4253.html) and [channel protocol](https://www.rfc-editor.org/rfc/rfc4254.html) as baselines with current approved algorithms. Require security review of the extracted code before enabling key access.

## Pure Simple release gate

| Stage | Deliverable | Verification |
|---|---|---|
| SDK0 | Module ownership, exports and dependency inventory | Build from a clean SDK. No cycle, external service, TPM or secret required on import. SDK0 and in-repo golden fixtures must be green before the R1 repositories are created ([repository plan](01_repositories.md)). |
| SDK1 | Records, error codes, golden fixtures, unknown-field rejection and the Ed25519 gate | In-repo golden fixtures agree before R1. Cross-binary agreement of independent CLI, gateway and controller on bytes, digests and outcomes for positive, negative and boundary inputs completes in the first R1 PR. Native Ed25519 sign and verify are measured and constant-time behaviour is reviewed before any key is used. |
| SDK2 | SSSO, SCV, Orchestrator, container and KMS clients | SSSO client qualification needs the ID0 daemon. Exercise service restarts, denied operations, cancellation and lost replies through installed consumers. The KMS client uses an isolated test transport here; real SSH is qualified in SDK3. |
| SDK3 | Native SSH and optional TPM adapters | Demonstrate real socket interoperability and separate hardware qualification. Reject unqualified capabilities before dispatch. SSH blocks K1. The TPM adapters do not block K1 or MIN-C. |
| SDK4 | SDK release and compatibility | Test the previous supported reader, new writer and an independent downstream build. Measure imports, binary size, RSS, codec throughput and allocations per request. |

The Ed25519 gate is the [K0 gate](../simple_ci_components/10_kms.md) and is run once for both plans. The timing half is done ([S0 result](../simple_ci_components/10_kms.md#s0-measurement-2026-12-28)); the constant-time review found that [SHA-512 left seed words in memory](../../../08_tracking/bug/native_sha512_boxes_secret_words_unwiped_2026-12-29.md), which is fixed. A person still has to review the signing code. The targets are warm p95 under 100 ms central and 2 ms local, and one signature fits the local one ([result](../simple_ci_components/10_kms.md#after-the-2026-12-29-speedup)).

All shipped control logic, serialization, authorization, verification, test supervision and transport policy use compiled Simple. Permit narrow OS, entropy, networking, filesystem, kernel isolation and device interfaces. Keep a reviewed inventory of every non-Simple boundary with its purpose and platform. In the strict profile, inspect linked dependencies and trace actual process launches on a clean host. Exclude shell runners, Python verification, Rust helper processes, libssh2, Docker, Podman, OpenSSH executables and TPM command utilities from the production path. External test oracles and a provider's declarative CI event configuration remain outside that path. Keep foreign toolchain workloads explicitly labeled and independently scoped.
