# Optional TPM 2.0 library for Simple

**Proposed full implementation · 28 December 2026**  
[Report index](../simple_ci/00_report.md) · [Minimum workflow](../simple_ci/03_minimum.md) · [Shared contracts](../simple_ci/11_stdlib.md)

## Refresh 2026-12-28 (release/1.0.0 @ 2224c8a5)

- There is no broker daemon to hold TPM handles. `ssecd` is a status/providers CLI with no listener (`src/app/ssecd/main.spl:24-25,43-54`). The daemon is new work in [09 ID0](09_ssso.md); it blocks the broker-held parts of gate 2, and gate 4.
- The P-256 verifier takes the message bytes and hashes them itself. It needs a 91-byte SPKI key and a 64-byte `r||s` signature (`src/lib/common/crypto/ecdsa_p256.spl:16,53-64`).
- The `tpm2/` split needs explicit tier imports and unique module names. The seed resolver takes the first family hit, `nogc_sync_mut` before `common`, and reports no duplicate (`src/compiler_rust/compiler/src/module_resolver/resolution.rs:405-431`, `src/compiler_rust/compiler/src/module_resolver/mod.rs:26`).
- The reuse of an "existing bounded-byte representation" is dropped: no such shared type was found under `src/lib/common`, so that layer is defined in `tpm2/` (`src/lib/common/security/`).

## Scope and trust

Implement a reusable `std.security.tpm2` facility with typed wire codecs, command workflows, and policy-facing evidence in Simple. Keep platform calls behind existing or narrowly scoped SFFI boundaries. Importing the library performs no I/O. The controller's task authorization, trusted-runner gate, and KMS signing path in [03_minimum.md](../simple_ci/03_minimum.md) remain the CI authority. Local software evidence (1A) and local TPM evidence (1B) are advisory. A TPM quote supports enrolled-worker identity and measured boot under a verifier policy. It cannot establish that a test passed or that a privileged workstation owner followed the CI workflow.

The CI controller alone uses the SSH connection to the KMS. Keep the KMS device key and KMS-controlled CI signing keys separate from runner keys and enrollment keys. The TPM library offers no KMS transport or CI signing method to the workload. A managed runner may adopt TPM enrollment and quote checks as additional policy inputs when its own execution and evidence path is independently trusted.

## Current repository and ownership

The public release snapshot inspected is [76003171f3fdf45ce708aab0aff2dc8dda1fa105](https://github.com/ormastes/simple/commit/76003171f3fdf45ce708aab0aff2dc8dda1fa105). The inspected default branch was [78d25402a210915734e5de95eb9716e36477f660](https://github.com/ormastes/simple/commit/78d25402a210915734e5de95eb9716e36477f660). Release has purpose-bound [provider contracts](https://github.com/ormastes/simple/blob/76003171f3fdf45ce708aab0aff2dc8dda1fa105/src/lib/common/contracts/security/provider_v1.spl), Linux and Windows capability factories, and a [registry](https://github.com/ormastes/simple/blob/76003171f3fdf45ce708aab0aff2dc8dda1fa105/src/lib/nogc_sync_mut/security/providers/registry_v1.spl) whose inspected signing dispatch uses software Ed25519. [`ssecd`](https://github.com/ormastes/simple/blob/76003171f3fdf45ce708aab0aff2dc8dda1fa105/src/app/ssecd/main.spl) initializes the Linux and Windows TPM capability inputs to false. The [qualification report](https://github.com/ormastes/simple/blob/76003171f3fdf45ce708aab0aff2dc8dda1fa105/doc/03_plan/infra/security/security_sso_qualification_report_v1.md#L62) leaves live Linux TPM and Windows PCP hardware unqualified. These are integration points and baseline evidence. The chosen baseline is release `2224c8a5193016deaadd177a6196498c888e0f89`; the links keep the observed snapshot, and no cited path changed between them. All work targets release/1.0.0 and lands by PR.

| Proposed location | Owner and behavior |
|---|---|
| `src/lib/common/security/tpm2/` | Shared constants, bounded wire read/write, `TPM2B` and typed command structures, status decoding, and platform-free quote validation. Define the bounded byte types here unless a suitable shared type is found. |
| `src/lib/nogc_sync_mut/security/tpm2/` | Hardware session owner, typed commands, enrollment and key lifecycle, and platform adapter selection. Keep host handles and policy-selected device paths private. |
| `src/lib/nogc_sync_mut/security/providers/` and `src/app/ssecd/` | Integrate qualified key dispatch and capability reporting with the existing broker service library and the new `ssecd` daemon ([09 ID0](09_ssso.md)). Preserve the current software provider behavior. |
| `test/01_unit/lib/security/tpm2/` and `test/02_integration/security/tpm2/` | Codec, fake transport, interoperability, broker isolation, and platform acceptance. Use the existing test runner and explicit evidence for unsupported hardware. |

Import these modules by tier: `std.common.security.tpm2.*` and `std.nogc_sync_mut.security.tpm2.*`. Do not reuse a module file name across the two directories, and as a precaution give only one of them a package marker. A bare `std.security.tpm2` import would find the `nogc_sync_mut` copy first. Open question: what the self-hosted loader does with a duplicate path.

Read the [TCG TPM 2.0 Library](https://www.trustedcomputinggroup.org/resources/documents/tpm-library-specification) and [published errata](https://www.trustedcomputinggroup.org/resources/documents/errata-for-tpm-library-specification-2-0). Pin the revision used for Parts 1–3 and track errata with fixtures. Marshal in big-endian TCG wire order with fixed limits, exact length checks, explicit session/no-session response parsing, and bounds before arithmetic or allocation. Preserve raw TPM status for diagnostics. Reuse vetted SHA-256, HMAC, RNG, secure memory, and signature helpers such as the existing [P-256 verifier](https://github.com/ormastes/simple/blob/76003171f3fdf45ce708aab0aff2dc8dda1fa105/src/lib/common/crypto/ecdsa_p256.spl). That verifier takes the message bytes, not a digest, so pass it the exact marshaled attestation. The codec must convert the TPM public area to 91-byte SPKI and the TPM signature to 64-byte `r||s`. Key generation and signing stay inside the TPM or the qualified platform provider.

## Platform and transport contract

Provide typed `probe`, `capabilities`, `open`, `quote`, `close` and, after qualification, constrained device-key operations. Keep raw command submission internal. A session owns a transport context and one command queue. Set command and response limits to the minimum of audited library ceilings, transport bounds, and valid device-reported capabilities. Distinguish absent, unsupported, emulator, present but unqualified, and qualified capability evidence. Verify hardware non-exportability and attestation as separate capabilities.

Use a capability snapshot with supported commands, algorithms, PCR banks, negotiated sizes, and device incarnation. Open returns an owner-bound session and typed `Result` errors. `quote` takes an opaque enrolled AK reference plus a policy-selected PCR set and challenge, and yields a bounded attestation structure containing the raw signed bytes, decoded metadata, and signature. Keep transport-local handles out of durable records. Persist public material, key Name, parent identity and TPM-protected object blobs only when required by the chosen provider. Protect the broker's enrollment and object store with an access policy that the new broker daemon defines and enforces, and verify identities on every load.

| Target | Transport and readiness |
|---|---|
| Linux | Dedicated broker-owned read/write file descriptor for `/dev/tpmrm0`, opened close-on-exec under an explicit device ACL. Reuse a suitable bounded descriptor primitive, or add a narrow device exchange binding if the existing path/file helpers lack the semantics. Submit a whole TPM command and consume its matching response on the same descriptor. Do not expose this descriptor to jobs. Raw `/dev/tpm0` is outside the initial managed profile. [Linux TPM driver](https://kernel.googlesource.com/pub/scm/linux/kernel/git/torvalds/linux/+/refs/heads/master/drivers/char/tpm/) |
| Windows | Create a TPM 2.0 TBS context, submit with `Tbsip_Submit_Command`, close with `Tbsip_Context_Close`, and expose TBS errors independently of TPM return codes. Use PCP/CNG separately for managed key custody if required by platform provisioning. Report OS-blocked commands distinctly. [TBS](https://learn.microsoft.com/en-us/windows/win32/api/_tbs/) · [TPM key attestation](https://learn.microsoft.com/en-us/windows-server/identity/ad-ds/manage/component-updates/tpm-key-attestation) |
| QEMU and swtpm | First exercise the same Linux path in a Linux guest backed by per-run swtpm state. Mark every emulator enrollment ineligible for physical-device policy. [QEMU TPM device](https://www.qemu.org/docs/master/specs/tpm.html) |
| macOS, BSD, SimpleOS | Report unsupported until a TPM transport is qualified. Treat Apple Secure Enclave as its existing distinct provider. Later qualify BSD per OS and wire SimpleOS through its security HAL with QEMU before physical targets. [Apple Secure Enclave](https://support.apple.com/guide/security/sec59b0b31ff/web) |

## Commands, enrollment, and proof

Start with `GetCapability`, `ReadPublic`, `PCR_Read`, and `Quote` with an explicitly provisioned attestation key (AK). Add `CreatePrimary`, `Create`, `Load`, `FlushContext`, `Certify` and purpose-bound signing behind an administrator-owned provisioning workflow and platform allowlist. Qualify credential activation with a trusted endorsement key chain or approved fleet enrollment ceremony before assigning a hardware policy tier. Verify key Names and attributes, bind the device public key to the AK if a separate receipt key is used, and keep key IDs and enrollment generation in the controller registry. Use approved provisioning tooling until the authorization-session implementation passes independent interoperability tests. Leave destructive hierarchy commands and persistent handle administration outside the standard CI API.

Start the verifier profile with ECDSA P-256/SHA-256 where the fleet supports it. Add other approved TPM signature profiles only with explicit policy and compatibility tests. Qualify `StartAuthSession`, response authentication, nonce updates, and parameter protection under the TCG session rules before enabling operations that carry protected parameters. Use vetted primitives for the selected suite and fixed interoperability fixtures from the reference stack. A missing qualified session path keeps that operation unavailable. Keep plaintext credentials on the broker side of the boundary and exclude them from logs, attachments, and software fallback.

The controller derives quote `qualifyingData` from a verifier-generated, single-use challenge and a canonical, domain-separated context using the proposed CI encoding. Bind `job_id`, `attempt_id`, `runner_id`, `runner_key_id`, `lease_epoch`, `grant_digest` from `TaskGrantV1`, and `receipt_digest` from `ExecutionReceiptV1` when quoting at completion. A pre-execution quote binds the grant and challenge since the receipt does not yet exist. The verifier looks up the enrolled AK, validates the signature over the exact marshaled attestation, verifies the type, magic and challenge, checks the requested PCR selection and digest, and compares the measurements with the approved policy and measured-boot event log where required. Version the PCR set by platform and boot profile, and test an approved firmware update before changing its baseline. Keep TPM evidence outside the canonical receipt body it references to avoid a circular digest. Verify key revocation and consume challenges atomically with accepted evidence. [IETF RATS](https://www.rfc-editor.org/rfc/rfc9334.html) · [TPM quote and event verification](https://datatracker.ietf.org/doc/rfc9683/)

Own transient handles and sessions in the broker and flush them on completion, early error, and cancellation. Close the context once on device loss, invalidate all handles for that incarnation, and reopen explicitly. Scrub session and authorization buffers. Separate transport failure, policy denial, malformed frame, TBS error, TPM authorization failure, lockout, and transient retry status. Retry only documented recoverable TPM statuses with a deadline. Treat interrupted state-changing requests as having an uncertain outcome and reconcile before reissuing them. Reuse contexts and immutable capability metadata per device incarnation. Serialize commands per context, use bounded reusable buffers, and measure quote/open/verify P50 and P95, allocation, and cleanup under contention. Issue one quote per approved challenge and keep test-case observations in the execution receipt.

## Operation placement

```mermaid
sequenceDiagram
    participant V as Policy verifier
    participant B as Host broker
    participant T as TPM device
    participant R as Evidence store
    V->>B: Fresh challenge and approved PCR selection
    B->>B: Bind challenge to granted attempt and receipt
    B->>T: Quote with enrolled AK handle
    T-->>B: Signed platform evidence
    B->>V: Original quote and measurement references
    V->>V: Verify enrollment, freshness and measurements
    V->>R: Record appraisal and consumed challenge
```

The host broker in this diagram is the new `ssecd` daemon from [09 ID0](09_ssso.md). It does not exist today.

The attestation key stays in the TPM. A local 1B signing key has a separate purpose. Expose a broker operation that takes an eligible local observation, constructs `LocalResultV1` and signs its typed payload. A caller cannot submit arbitrary data for device signing. Keep device evidence and execution evidence separately inspectable.

## Delivery gates

1. **Portable codec.** Compare fixtures with tpm2-tools and a reference implementation. Test truncated, oversized, malformed, unsupported-algorithm, and invalid-session responses. Prove the parser and import path never submit device I/O by themselves. Test that the tier-explicit imports load the intended module on both the seed and the self-hosted binary, and that no module name exists in both `tpm2/` directories. This gate does not need the broker daemon.
2. **Linux and emulator.** Execute probe, enrollment fixture, quote verification and cleanup on swtpm/QEMU. Reject stale challenge, wrong grant or receipt digest, incorrect PCR, altered evidence, revoked key, and canceled lease. Exercise device absence, permission denial, restart, descriptor cleanup, and bounded parallel work. The broker-owned descriptor, restart and isolation cases need the [09 ID0](09_ssso.md) daemon; until then they are not passed.
3. **Physical qualification.** Evaluate one discrete TPM and one firmware TPM on Linux plus Windows TBS/PCP on dedicated hardware before advertising each backend's verified features. Record OS, TPM manufacturer and firmware, exact fixture, transport, and run artifact. Exercise enrollment, rotation, revocation, and hardware-absent behavior.
4. **CI policy rollout.** Integrate TPM proof as a controller policy option for enrolled managed workers. Prove that local or emulator success cannot satisfy the central gate, jobs cannot access device or KMS credentials, and unavailable required TPM proof fails the applicable policy. Preserve central verification on explicitly configured profiles that do not require TPM evidence.
