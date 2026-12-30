# KMS and the SSH-only CI signing service

**Proposed full implementation · 28 December 2026**  
[Report index](../simple_ci/00_report.md) · [Minimum workflow](../simple_ci/03_minimum.md) · [SSSO](../simple_ci_components/09_ssso.md) · [SDK](../simple_ci/11_stdlib.md)

## Refresh 2026-12-28 (release/1.0.0 @ 2224c8a5)

Observed links keep their `76003171` pin. The chosen baseline is release `2224c8a5`.

- The KMS client (`std.nogc_sync_mut.security.kms`) and verify library (`std.common.ci.verify`) are proposed. The existing modules are `std.security.kms_provider` and `std.security.kms_vendor_adapters` (`src/lib/nogc_sync_mut/security/mod.spl:8-9`).
- K0 starts with a native Ed25519 timing and constant-time gate. The timing is done ([below](#s0-measurement-2026-12-28)); the constant-time review is not.
- Forced-command `sci-sign-v1` is new server work in K1. No forced-command handling was found under `src/os/apps/sshd`; exec accepts a caller-chosen command (`ssh_session_channel.spl:426`).
- K1 also needs a Linux-hosted SSH server. By source reading, the current `sshd` cannot serve a hosted session (`src/os/kernel/net/rt_net_socket_facade.spl:184-206`).
- The K2 ledger uses Simple's embedded database engine, with its durability qualified first (`src/lib/nogc_sync_mut/database/pure_sql/_PureDatabase/pure_database.spl:327-333`).
- Central mode now has a stated prerequisite order, and evidence is advisory until then. One blocker is the `python3` launcher in `src/lib/nogc_sync_mut/sosix/linux/containment_v1.spl`.

The central result key belongs to the signing service. A worker can report a completed attempt. Only the authorized SCI controller can request a central decision through the fixed SSH operation. The signer derives the exact result from verified evidence, signs the canonical bytes and records which host and key performed the operation.

## Existing assets and product boundary

The release [hosted KMS provider](https://github.com/ormastes/simple/blob/76003171f3fdf45ce708aab0aff2dc8dda1fa105/src/lib/nogc_sync_mut/security/kms_provider.spl) packages opaque handles and hosted token operations. [Vendor adapters](https://github.com/ormastes/simple/blob/76003171f3fdf45ce708aab0aff2dc8dda1fa105/src/lib/nogc_sync_mut/security/kms_vendor_adapters.spl) build requests for named providers. These are useful transport seams. Their presence does not establish a live CI result signer. Keep simulated responses out of production builds. Preserve the [manual provider gates](https://github.com/ormastes/simple/blob/76003171f3fdf45ce708aab0aff2dc8dda1fa105/doc/07_guide/infra/security/live_kms_security_gates.md) and [opt-in workflow](https://github.com/ormastes/simple/blob/76003171f3fdf45ce708aab0aff2dc8dda1fa105/.github/workflows/live-kms-security.yml). Add CI-specific interoperation tests with separate restricted test credentials.

Place `src/app/ci_signer`, `src/app/kms_admin` and private policy, ledger and key-use modules in proposed `ormastes/simple-security`. Add a proposed public `std.nogc_sync_mut.security.kms` client and a proposed `std.common.ci.verify` library; neither exists today. Import explicit tiers, as [the SDK plan](../simple_ci/11_stdlib.md) requires. Bind the signing daemon to its own account, network policy and durable storage. Restrict administrative provisioning to a separate operator path. Neither the calling principal nor the CI job may change provider, policy, algorithm or key purpose.

### Relation to `kms_provider`

[`std.security.kms_provider`](https://github.com/ormastes/simple/blob/2224c8a5193016deaadd177a6196498c888e0f89/src/lib/nogc_sync_mut/security/kms_provider.spl) exists and is publicly exported. It signs any caller payload (`sign_payload(key_id, payload)`) and checks `simulated_responses` before real transport in the same class. The proposed `std.nogc_sync_mut.security.kms` client must not wrap or re-export it. It sends only the fixed `Submit` and `Lookup` requests. The signer may reuse the provider and vendor adapters as a private transport seam in K3. A production build of that path without simulated responses is new work, tested by proving that a registered simulated response cannot be reached.

Open question: should `kms_provider` stay a public export once the restricted client exists?

## Transport and physical placement

```mermaid
sequenceDiagram
    participant C as SCI controller
    participant S as Signing host
    participant L as Audit ledger
    participant K as Key provider
    C->>S: Pinned SSH, fixed sci-sign-v1 request
    S->>S: Verify grant, receipt, settlement and policy
    S->>L: Commit unique intent with exact message
    S->>K: Use purpose-scoped key handle
    K-->>S: Signature and provider reference
    S->>S: Verify signature against enrolled public key
    S->>L: Commit result and audit evidence
    L-->>S: Durable acknowledgement
    S-->>C: Signed result and audit reference
    C->>C: Verify and evaluate current gate
```

The SSH client private key stays with SCI. The SSH host key identifies the signing endpoint. The CI result key sits in protected signer-owned storage or behind a qualified provider. Use separate identities for each purpose. Start with a local provider on the isolated signing host. A hosted KMS introduces a second authenticated outbound provider transport inside the signing boundary. Disable it where deployment policy requires all key operations to remain on that host.

Allow only SCI's enrolled service identity and source network. Compare the server identity to the protected trust bundle. Open a dedicated SSH session channel with the exact `sci-sign-v1` operation and one bounded framed request. Disallow interactive shells, unrecognized commands, terminal allocation, user environment, file transfer, tunneling and all forwarding. Apply connection, channel, frame, idle and total time limits. Revalidate service identity and trust on every request. Close pooled connections at the earliest credential expiry, revocation, pin change or policy limit. Use [SSH connection semantics](https://www.rfc-editor.org/rfc/rfc4254.html) and [OpenSSH restrictions](https://man.openbsd.org/sshd_config) as interoperability references for the native implementation.

### Current SSH server and the work K1 adds

The existing server is [`src/os/apps/sshd`](https://github.com/ormastes/simple/blob/2224c8a5193016deaadd177a6196498c888e0f89/src/os/apps/sshd/sshd.spl), a SimpleOS app. It has an exec channel. No forced-command support was found. User entries hold a password and raw authorized key blobs, with no per-key options (`ssh_auth.spl:128-135`).

Hosted Linux status, from reading the source (not run):

- The listener has a hosted branch that binds with `rt_io_tcp_bind` (`sshd.spl`, `@else` of the transport selection).
- Session reads and writes go through [the socket facade](https://github.com/ormastes/simple/blob/2224c8a5193016deaadd177a6196498c888e0f89/src/os/kernel/net/rt_net_socket_facade.spl). On hosted builds it looks the descriptor up in its own table, which an `rt_io_tcp_*` accept does not fill, and its transport calls are `rt_boot_tcp_*`. Outside Simple sources, definitions were found only in the riscv64 freestanding runtime.
- So a Linux-hosted signer cannot use this server as it is. The open [bug record](../../../08_tracking/bug/ssh_daemon_baremetal_only_and_duplication_2026-08-05.md) describes the earlier bind failure and predates the hosted listener branch.

K1 therefore needs new work: the shared protocol extraction in [the SDK plan](../simple_ci/11_stdlib.md), a hosted server session driver, and a restricted endpoint that maps the enrolled SCI key to `sci-sign-v1` only. `src/os` is `phase1_frozen` for `simple-os` (`config/check/frozen_migrated_sources.sdn:20`), so SimpleOS-side edits follow that routing. The signer must not import SimpleOS modules.

K1 negative tests must show refusal of: password authentication, an unenrolled key, `shell`, `pty-req`, `env`, any exec string other than `sci-sign-v1`, `sci-sign-v1` with extra arguments, the `sftp` subsystem and scp, forwarding and tunnel requests, a second exec on one channel, and an oversized or truncated frame. Each refusal must be shown to cause no key operation.

## Request contract

| Operation under the fixed command | Accepted input | Output |
|---|---|---|
| `Submit` | Protocol version, caller-scoped request ID, signed task grant, signed runner receipt, signed settlement, approved evidence manifest references and required proofs | Existing outcome, committed signed result, pending state or typed denial |
| `Lookup` | Same authenticated service, project, request ID and original request digest | Original authorized state and result if committed |

Use an immutable input bundle already replicated to signer-controlled readable storage when the evidence exceeds the control frame. Authorize the object by tenant, size and digest, resolve only configured stores, and validate closure before use. Reject caller-selected URLs, unbounded downloads, paths, raw signing bytes, arbitrary digest requests and caller-specified key handles. A caller may retry a submitted decision. It cannot ask the key to sign a different message under the same identity.

### Independent validation before key use

1. Authenticate the controller, realm, audience, deployment generation and SSH principal. Load the installed project policy and signed trust state. Reject stale, retired or revoked authority. Confirm that the task permit was authorized for this action.
2. Verify the task issuer, authorized plan, mode, immutable source, candidate, time bounds, worker assignment, key purpose and granted resources. Require `central`. Compare the harness, image and policy digests against protected records.
3. Verify the runner envelope and the independent settlement issuer. Check attempt, epoch, actual host, boot identity, grant binding and signed receipt digest. Require evidence of a timely, unique terminal settlement. Verify freshness, cancellation and current eligibility via the local authenticated state feed. If that state cannot be established, hold the request.
4. Verify optional TPM evidence where required. Check protected case IDs, assertion outcomes, declared outputs and evidence closure. Recompute the recorded outcome from the protected rules. A genuine failing test is signable as failure. An unverifiable report is a denial.
5. Select the active allowed provider and public key version. Construct `CIResultV1` with the normalized outcome, immutable references, runner identity, local signer identity, key purpose, policy, time and preallocated audit ID. Confirm trust again before committing the signed result. Record refusals with safe reasons.

## Durability, host accountability and crash recovery

Store the ledger with Simple's embedded database engine ([PureDatabase](https://github.com/ormastes/simple/blob/2224c8a5193016deaadd177a6196498c888e0f89/src/lib/nogc_sync_mut/database/pure_sql/_PureDatabase/pure_database.spl)), never external SQLite. It has UNIQUE constraints, a commit lock and a write-ahead log that is synced on append. K2 must qualify this before the ledger counts as durable: kill the process and cut power at each write step, fill the disk, fail a sync, reopen with a stale handle and a damaged log, restore a backup, and check that no acknowledged commit is lost. The ledger relies on that commit lock, so check whether a lockless-by-default exception and owner are already recorded for it, and record them if not. The independent audit replica is new work and does not follow from the engine.

Index by project, caller and request ID plus a separate unique authorization tuple of project, job, attempt and purpose. A second request ID for the same logical operation resolves to its recorded outcome or conflicts. Persist exact request and payload digests. An accepted intent fixes the key version, signature profile, signing host, audit ID and signed timestamp. Maintain a single fenced writer or a storage transaction enforcing uniqueness across replicas. Store private signed bytes, signature and evidence in immutable objects with enforced retention.

| Failure point | Required response |
|---|---|
| Before intent commits | A retry starts from validation. No provider request can precede a committed intent. |
| Provider call possibly executed | Mark uncertain. Query a provider-supported operation ID or reconcile its audited outcome. With no safe recovery, hold for operator reconciliation. A new execution attempt needs a new grant. |
| Signature returned, audit unavailable | Keep the result inaccessible and pending. Recover the stored response or reconcile the provider before completing the ledger. |
| Audit committed, SSH response lost | `Lookup` returns the original bytes with the audit reference. Do not issue a new key operation. |
| Key revoked or host fails over mid-operation | Fence the previous writer. Preserve the original intent. Revalidate before returning an eligible decision. A different signer cannot impersonate the recorded host. |

Guarantee one committed outcome per authorization tuple. External device calls can have uncertain physical execution counts. Audit each provider attempt separately. Retain the authenticated SCI service and SSH identity, local signer service ID, stable host ID, boot identity, SSH host fingerprint, result key version, provider type, provider request ID when exposed, payload digest, receipt and grant digests, reason, client correlation and durable sequence. Record provider response IDs in the audit completion event because they arise after signing. Where a remote provider hides physical hardware identity, record the service, region and key reference with the hardware field marked unavailable.

Replicate audit events to an independently administered append-only store. Require the configured durable acknowledgement before success. Checkpoint and verify continuity during recovery. A reviewer can look up an execution host, signing host or key version, retrieve the exact signed bytes and independently verify them. Restrict raw evidence by tenant and audit access to it.

## Provider and release plan

| Phase | Implementation | Required qualification |
|---|---|---|
| K0 | First the Ed25519 gate below. Then native request codec, public verification and isolated test provider | Native sign and verify timings, constant-time review, golden records, cross-purpose substitution, altered bytes, wrong project, unknown key and malformed inputs. Test keys cannot satisfy a deployed profile. |
| K1 | Installed native SSH service (needs SDK3 SSH and the new forced-command endpoint) and sealed software key on a dedicated signing host | The negative tests above, SCI-only access, host pinning, no forwarding, key isolation, genuine failed result, signed success and refusal audit. Software custody gets an explicit policy class. |
| K2 | Durable recovery, embedded-engine ledger qualification and independent audit replica | Inject crashes at every transition, lose the acknowledgement, replay changed payloads, restore an old backup and exercise rotation. No conflicting committed result or silent audit gap. |
| K3 | Hardware or hosted adapters by deployment | Live sign and independent verify over identical bytes. Validate key version, message versus prehash semantics, signature encoding, authentication, timeouts and unavailable-provider refusal. |
| K4 | Separate release approval and artifact authorization | Bind the human-approved destination and artifact digest. CI result keys cannot sign release requests. Rehearse compromise, revocation, rerun and rollback. |

Central mode on Linux depends on this order: isolation axes ([containers](07_container.md)), removal of the embedded `python3` launcher from `src/lib/nogc_sync_mut/sosix/linux/containment_v1.spl`, the per-attempt lease ([orchestrator](08_orchestrator.md)), the `ssecd` broker, token exchange and permit route ([SSSO](09_ssso.md)), then the extracted hosted SSH and fixed-command server ([SDK](../simple_ci/11_stdlib.md) and K1 here). Until central mode exists, CI evidence is advisory, unsigned or 1A-signed, and labelled so.

A strict Pure Simple installation excludes vendor SDKs and user-space foreign provider libraries. Expose an adapter requiring those dependencies only as an optional separately labeled integration. Promote each provider on independent evidence. Generate new keys at the custody boundary, deploy public trust first, activate by policy generation and retire the old purpose for new operations. Preserve historical verification and revocation records. During recovery prefer a new key generation to exporting a non-exportable key.

### K0 Ed25519 gate

Do this first. Until it passes, use published test vectors only and provision no signing key.

1. Name the implementation the signer will use. The candidate is `std.common.crypto.ed25519`; `sshd` currently uses `os.crypto.ed25519`, which also has a runtime signing path.
2. Build native AOT and measure sign and verify separately, cold and warm, p50 and p95, recording binary and host.
3. Review constant-time behaviour and secret zeroization in the compiled output. Source comments describe constant-time operations, but the [qualification report](../security/security_sso_qualification_report_v1.md) says no native audit has run.
4. Compare the result with the 100 ms central and 2 ms local p95 targets. If it misses, decide on the backend or custody before K1.

## Performance without relaxing policy

Reuse authenticated SSH transports with fresh channels. Prefetch immutable evidence and trust updates, stream hashing during storage, deduplicate identical concurrent requests and sign one complete manifest per authorized attempt. Verify each required shard individually. Group durable writes only if every response waits for the same required commit and independent acknowledgement. Keep a per-tenant admission limit and a bounded provider queue. A busy provider returns a typed retry delay.

Measure cold connection setup, channel setup, authorization, evidence reads, provider queue, actual key use, durable acknowledgement and client verification separately. Test idle and saturated service, rotation, reconnect and forced replication delay. Use the [minimum benchmark](../simple_ci/03_minimum.md) budget for the end-to-end signing path. Report the observed bottleneck and provider class. For a provider that cannot meet the target, publish the measured service class and add eligible capacity or optimize transport. Retain policy checks and key custody.

### S0 measurement (2026-12-28)

`test/05_perf/security/ed25519_native_timing.spl`, built with `native-build --release` by rc-1.0.0-rc.87 (linux-x86_64) from source `44df2b00f9d`, on a Xeon E5-2683 v4 at 2.10 GHz, load 3 to 5. 200 samples of a 32-byte message per run; three runs agreed within 6%.

| Operation | p50 | p95 | max |
|---|---|---|---|
| Sign | 4.8 ms | 5.4 to 5.7 ms | 6.9 ms |
| Verify | 19.8 ms | 20.8 to 21.1 ms | 28.6 ms |

- Central: one signature and one verification take about 27 ms at p95, inside the 100 ms budget before network, evidence and audit.
- Local: one signature alone exceeded 2 ms. It no longer does; see the next section.
- Verification costs four times a signature, so a gate that checks several shards pays about 20 ms for each.
- Only `std.common.crypto.ed25519` was measured, not `os.crypto.ed25519`. The first call was not timed separately, and the constant-time review has not run.

Earlier records: about 20 ms for a signed token, native on aarch64 with rc.78 under heavy load ([record](../../../08_tracking/bug/ed25519_sign_leaves_39000_objects_2026-12-24.md)), and 17,641 ms for two interpreted sign and verify cycles (section 3 of the [qualification report](../security/security_sso_qualification_report_v1.md)).

### After the 2026-12-29 speedup

Same program, compiler and host as above, old and new runs taken the same night at load 4 to 6. The old code gave sign p50 5.3 to 5.5 ms and verify p50 21.8 to 22.6 ms in those runs.

| Operation | p50 | p95 | max |
|---|---|---|---|
| Sign | 1.2 ms | 1.3 to 1.7 ms | 2.3 ms |
| Verify | 13.5 ms | 14.9 ms | 18.5 ms |

- Field carries divided by a module value, which compiled to 21 `div` instructions in each multiply. They are shifts now. Division time can depend on the operand, so this also removes a possible timing leak.
- Signing uses a precomputed table of base-point multiples (`ed25519_base_table.spl`) and a dedicated square. Each lookup reads all 16 entries.
- 300 keys and signatures match an independent library. All 32 table entries match a separate calculation.
- Review on 2026-12-29 (source, and compiled x86_64 code): the new signing code has no secret-dependent branch, index or divide. A person has not reviewed it.
- The review found that SHA-512 left private seed words on the heap after signing. This is fixed: a scan of process memory after signing finds no copy that signing made of the seed, the keys or the nonce; the caller still has to wipe its own seed ([record](../../../08_tracking/bug/native_sha512_boxes_secret_words_unwiped_2026-12-29.md)). Checked on x86_64 Linux only.
- The 2 ms local target is met by the signature alone. The rest of the broker operation has not been measured.
