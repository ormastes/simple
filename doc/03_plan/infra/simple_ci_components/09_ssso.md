# SSSO identity, enrollment and delegation

**Proposed full implementation · 28 December 2026**  
[Report index](../simple_ci/00_report.md) · [Minimum workflow](../simple_ci/03_minimum.md) · [KMS](10_kms.md) · [SDK](../simple_ci/11_stdlib.md)

## Refresh 2026-12-28 (release/1.0.0 @ 2224c8a5)

- `ssecd` is a status/providers CLI, not a daemon (`src/app/ssecd/main.spl:24-25,43-54`). A broker daemon with verified IPC is new work in ID0. It blocks ID1, ID4 and [06](06_tpm_stdlib.md) gates 2 and 4.
- `ssod` has no RFC 8693 token exchange, and no route for enrollment begin/complete or permit checks (`src/lib/nogc_sync_mut/security/ssod/ssod_server_v1.spl:193-195`). These are new work in ID1 and ID2.
- `authority_store_v1` has no migration journal. State is an embedded SQL image with an append-only save log and a format upgrade path (`src/lib/nogc_sync_mut/security/ssod/authority_db_v1.spl:1-18,106-141`).
- That store does not detect a restored older state directory (`authority_db_v1.spl:17`), so restore protection is new work in ID3.
- Refresh rotation exists. A replayed token revokes the whole session, not only one family (`src/lib/nogc_sync_mut/security/ssod/authority_store_v1.spl:670-704`). Open question: is the check-and-replace safe if `ssod` ever handles requests concurrently?
- `KeyPurpose` has enrollment, SSH, grant and trust-bundle purposes, but none for worker or controller roles, CA signing, execution receipts, settlement or result signing (`src/lib/common/contracts/security/provider_v1.spl:31-40`); those are new work.
- `simple.ci-host-attest/v2` host keys stay advisory and are not migrated (`config/check/ci_trusted_hosts.sdn:16-19`); see Enrollment step 3.

SSSO authenticates people and services, enrolls host credentials, and issues limited access for specific operations. SCI selects required tests and authorizes a task. The runner attests to observed execution. KMS independently decides whether it can sign a result. Separate these privileges even when two services run on the same machine.

## Reuse and qualification

| Pinned release source | Integration work |
|---|---|
| [ssod](https://github.com/ormastes/simple/blob/76003171f3fdf45ce708aab0aff2dc8dda1fa105/src/app/ssod/main.spl) and [ssecd](https://github.com/ormastes/simple/blob/76003171f3fdf45ce708aab0aff2dc8dda1fa105/src/app/ssecd/main.spl) | Keep the `ssod` daemon and the `ssecd` entry point. `ssecd` only prints status and providers today; build its daemon (ID0). Then test both installed daemons with sealed storage, distinct service accounts and explicit lifecycle configuration. |
| [Authority contracts](https://github.com/ormastes/simple/blob/76003171f3fdf45ce708aab0aff2dc8dda1fa105/src/lib/common/contracts/security/authority_v1.spl) and [broker service](https://github.com/ormastes/simple/blob/76003171f3fdf45ce708aab0aff2dc8dda1fa105/src/lib/nogc_sync_mut/security/broker/ssecd_service_v1.spl) | Preserve typed authorities, caller incarnation, single-flight refresh, expiry and session generation. Add CI-specific scopes and validation tests. The broker service is a library; nothing serves it over IPC yet. |
| [Server](https://github.com/ormastes/simple/blob/76003171f3fdf45ce708aab0aff2dc8dda1fa105/src/lib/nogc_sync_mut/security/ssod/ssod_server_v1.spl), [access validation](https://github.com/ormastes/simple/blob/76003171f3fdf45ce708aab0aff2dc8dda1fa105/src/lib/nogc_sync_mut/security/ssod/access_session_v1.spl) and [state store](https://github.com/ormastes/simple/blob/76003171f3fdf45ce708aab0aff2dc8dda1fa105/src/lib/nogc_sync_mut/security/ssod/authority_store_v1.spl) | Exercise discovery, PKCE, device flow, refresh rotation and current-state checks through real endpoints. `/oauth2/token` accepts authorization-code, refresh-token and device-code grants only. Keep the existing identity database: an embedded SQL image with an append-only save log and a format-version upgrade path. |
| [Enrollment](https://github.com/ormastes/simple/blob/76003171f3fdf45ce708aab0aff2dc8dda1fa105/src/lib/nogc_sync_mut/security/ssod/enrollment_service_v1.spl), [SSH CA](https://github.com/ormastes/simple/blob/76003171f3fdf45ce708aab0aff2dc8dda1fa105/src/lib/nogc_sync_mut/security/ssod/ssh_ca_service_v1.spl) and [SSH broker](https://github.com/ormastes/simple/blob/76003171f3fdf45ce708aab0aff2dc8dda1fa105/src/lib/nogc_sync_mut/security/ssod/ssh_broker_v2.spl) | Extend the principal templates (`ssh_ca_service_v1` already enforces one) and signed trust distribution for worker, controller and signer roles; reuse the existing grant and trust-bundle purposes and add the missing ones. Enrollment and certificate functions are libraries; over HTTP there is only enrollment approval and the trust bundle. Add the missing routes, and verify certificate and revocation support on the selected native client and server. |

The chosen baseline is release `2224c8a5193016deaadd177a6196498c888e0f89`; the links keep the observed snapshot `76003171`, and no cited path changed between them. All work targets release/1.0.0 and lands by PR.

The [earlier qualification report](https://github.com/ormastes/simple/blob/76003171f3fdf45ce708aab0aff2dc8dda1fa105/doc/03_plan/infra/security/security_sso_qualification_report_v1.md) records work in a particular host and execution environment. Qualify native binaries, secret providers and actual CI operations separately. A protocol implementation in source establishes a starting point. Production enablement requires the tests below.

## Boundaries and API

Expose a small `std.security.ssso` client (short name; import by tier, see [11](../simple_ci/11_stdlib.md)) with typed operations to begin login, complete a challenge, inspect an active session, request or release scoped access, read signed trust, revoke a session and check a permit. Reuse existing authority types. Keep database mutation and issuer keys private to `ssod`. Place local provider handles, verified IPC identity and session renewal in `ssecd`. Check the client helpers in `src/lib/nogc_sync_mut/security/sso/` (PKCE, device flow, DPoP, refresh manager) for reuse. Keep policy deployment and enrollment approval in the administration product. Ship app composition from the proposed `simple-security` repository after compatibility tests; it was not present on 2026-12-28, so query again before creating it. Share only the SDK and source repository with KMS.

| Existing type | Meaning for SCI | Example rejection |
|---|---|---|
| `IdentityEvidenceV1` | Validated proof about an issuer and subject, an enrolled service or a device | A display name or matching email from another issuer |
| `AuthenticatedSessionV1` | Bounded principal session with realm, authentication context, generation and expiry | Stale session after logout, restore or rotation |
| `CredentialLeaseV1` | Audience-specific access for a limited resource, operation, lifetime and verified caller | Reusing an object upload lease to request signing |
| `ExecutionPermitV1` | Authorization for a policy-approved operation within fixed bounds | Substituting a runner, target, source or action outside the permit |

SCI binds a validated permit reference and digest into its independently signed `TaskGrantV1`. An application cannot cast a login identity or lease into a permit. The task grant is a narrowly scoped dispatch record. For queued jobs, explicitly transfer ownership to an authorized service with an admission record or expire work with the delegating session. Never silently keep a personal token alive for background work.

## Role and credential matrix

| Actor | Permitted operation | Custody boundary |
|---|---|---|
| Developer | Submit a snapshot, read own authorized evidence, request cancellation | Browser or local broker retains the login session. |
| Agent delegated by developer | Request checks on selected repositories and inspect redacted diagnostics within a budget | Short-lived broker handle bound to agent identity, parent session and caller process. |
| SCV gateway | Admit and read only authorized objects and accepted source mappings | Dedicated service credential. Issue object access for specific digests. |
| SCI controller | Obtain a task permit, issue a grant and invoke the fixed signing protocol | Separate task key and SSH client identity kept in controller-controlled storage. |
| Orchestrator | Reserve an enrolled worker, fence leases and attest settlement | Distinct settlement key and controller generation. |
| Runner supervisor | Fetch assigned inputs, upload outputs and sign observed execution | Host-specific receipt key inaccessible from the workload. |
| Signing host | Authenticate the SSH endpoint and authorize a result operation locally | Distinct SSH host identity and KMS result key or provider handle. |
| Release reviewer | Approve a displayed repository, artifact, destination and validity window | Fresh human authentication and a single-use approval tied to that transaction. |

No agent identity may change a trust root, choose a signer, certify a new worker, issue approvals or publish a protected check. Execute the broker outside the container with OS-enforced access. A shared user ID alone may let another process imitate the user. Where verified process isolation is unavailable, use separate service accounts and deny high-trust operations from that environment.

## Delegation for an agent request

```mermaid
sequenceDiagram
    participant A as Local agent
    participant B as Local broker
    participant I as SSSO authority
    participant C as SCI controller
    A->>B: Request loader check for admitted source
    B->>B: Validate OS caller and parent delegation
    B->>I: Exchange for scoped access
    I-->>B: Submit-only lease for SCI
    B->>C: Submit source reference under lease
    C->>I: Check current execution authorization
    I-->>C: Bounded permit or denial
    C-->>B: Job identity or rejection reason
    B-->>A: Redacted status and evidence reference
```

Three steps here have no server side today. The local broker needs the new daemon (ID0). "Exchange for scoped access" needs a new RFC 8693 token-exchange grant in `ssod` (ID1). "Check current execution authorization" needs a new permit route (ID2). `ExecutionPermitV1` is already built locally in `src/lib/nogc_sync_mut/security/enforcement/gate.spl` and `src/lib/nogc_sync_mut/security/workload/admission_v1.spl`; reuse that logic where it fits.

## Enrollment, login and renewal

1. Provision the realm ID, pinned trust root, authority endpoints and first administration policy through an authenticated installation. Record the initial trust generation and recovery contacts. Keep offline root operations separate from the online issuing services.
2. Register people by explicit issuer and subject. Use authorization code with S256 PKCE for interactive login. Validate redirect identity, issuer, audience, state and nonce where applicable. For headless login, use the bounded device flow with an out-of-band human confirmation and expiry. Issue a constrained agent delegation only after authenticating the parent.
3. Generate service credentials on their owning hosts. Require a fresh authority challenge bound to the public key, realm, owner, purpose and role. Verify proof of possession, approval and any required TPM measurements. Record the device ID, key version, boot state, permitted classes and capability qualification. A host name is a label. The begin/complete functions exist in `enrollment_service_v1`; their network routes are new (ID1).

   Existing `simple.ci-host-attest/v2` identities do not meet this step. They are rows added to `config/check/ci_trusted_hosts.sdn` by PR, with an Ed25519 key held in the host user's files, and both current rows set `require_ci_salt` to false. `scripts/check/ci-host-attest.shs` signs local check results with no authority challenge or role purpose. Today `.github/workflows/ci-host-attest-verify.yml:80-101` turns a valid attestation into a `skip_checks` decision record; no other workflow was found that reads it. Keep these keys as advisory local evidence for that workflow. Under SCI such an attestation never satisfies the central gate. Do not import them into SSSO or grant a permit, receipt or signing role from them. Each worker enrolls again with a new purpose-bound key.
4. Issue the shortest practical credentials for each audience. For the first SSH deployment, use pinned service and host public keys under signed trust. Add certificate principals and revocation lists only after both endpoints pass interoperability tests. A user SSH credential never gains the SCI signing principal.
5. Refresh once per session family with atomic generation replacement. A replayed refresh token revokes the whole session and its families, as `rotate_refresh_token` does today, and triggers review. The server saves the change before it answers. Bind service leases to policy and trust epochs. Limit validity by the parent authority, explicit deadline and revocation freshness.
6. Replicate signed, increasing trust generations with separate purposes for user CA, host CA, task issuance, receipt, settlement, result signing and release. Reject a rollback, unexplained gap or expired trust snapshot. Terminate affected connections on revocation, invalidate cached permits and re-evaluate pending work at signing and publication.

Use [OAuth security best practices](https://www.rfc-editor.org/rfc/rfc9700.html), [JWT validation guidance](https://www.rfc-editor.org/rfc/rfc8725.html) and [device authorization](https://www.rfc-editor.org/rfc/rfc8628.html) for conformance. Use purpose-specific validation profiles and a configured issuer/key set. Keep raw tokens out of logs, repositories, environment exports and command lines.

## Delivery and proof

| Stage | Deliverable | Acceptance tests |
|---|---|---|
| ID0 | SDK facade, authority and broker installed separately. **New:** `ssecd` daemon that listens on local IPC, reads kernel peer credentials and serves the broker library | A real second process connects; a caller with the wrong OS identity, or with none, is refused. `verify_linux_ipc_caller` gets its values from the socket, not from the request. Ordinary builds perform no broker I/O. Invalid issuer, audience, nonce, session type, caller incarnation and expiry are rejected. |
| ID1 | One realm, agent delegation and service enrollment. **New:** RFC 8693 token exchange, enrollment begin/complete routes, missing role and signing purposes | Exchange a parent session for a narrower agent lease; refuse a wider scope or audience, an ended parent and a different actor. Enroll over the network with proof of possession. Run the role matrix as positive and negative SSpec fixtures. Replay a challenge and try using another process's broker handle. Both fail. |
| ID2 | Signed trust feed, service pinning and permit exchange. **New:** permit route in `ssod` | Refuse a permit for a revoked session, wrong resource or old policy revision. Rotate runner and signer credentials while a job waits. Reject old epochs on a reused connection. Verify historical evidence under its dated trust record. |
| ID3 | Federated login, human release approval and recovery. **New:** detection of a restored older state directory or cut save log | Exercise revoked sessions, concurrent refresh, lost broker, approval reuse, changed artifact, stale trust and database restoration. No restored credential regains privilege. |
| ID4 | Multi-host and platform qualification | Test native secure storage, IPC identity, service restart and credential loss on every supported host. Disable unqualified capabilities by platform. |

What the new work blocks: the ID0 daemon blocks ID1, ID4 and [06](06_tpm_stdlib.md) gates 2 and 4. ID1 token exchange blocks agent delegation in ID2 and later; ID1 enrollment routes and purposes block ID2 credential rotation and 06 gate 4. The ID2 permit route blocks any SCI grant that relies on an `ssod` permit. ID3 restore detection blocks the ID3 exit and production enablement.

Audit realm, principal and delegate, session and lease identifiers, resource, action, decision, policy generation, issuer and correlation ID. Keep personal identity mapping in the private realm. Export pseudonymous identities in public evidence. On compromise, suspend issuance, raise the trust generation, revoke affected keys and leases, drain impacted workers, rotate through an independently authenticated route and rerun affected jobs. Reconcile the audit history before resuming service.

Measure native login and renewal separately from warmed permit checks. Test 1, 32 and 128 clients sharing and varying session families. Track p50/p95/p99, refresh fan-out, memory per active lease and revocation propagation. Target at most one active refresh per family and no protected decision after the configured freshness deadline. During an outage permit offline development only under its explicit advisory policy.
