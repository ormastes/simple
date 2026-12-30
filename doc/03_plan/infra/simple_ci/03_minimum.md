# Minimum implementation for signed local CI execution

**Cross-component architecture, interfaces and acceptance tests · 28 December 2026**  
[Report index](00_report.md) · [Repositories](01_repositories.md) · [Wire and library details](11_stdlib.md)

## Refresh 2026-12-28 (release/1.0.0 @ 2224c8a5)

- Delivery is now two ordered slices: MIN-A (advisory, one host) and MIN-C (central). MIN-A extends the existing CI path; there is no second job type or scheduler (`src/lib/common/contracts/orchestration/ci_v1.spl:3-6`, `src/app/ci/pipeline_runner.spl:572`).
- The runner is not enough as it stands. It passes no source or working directory to a job, fixes the timeout at 60 s and passes a job on exit 0 (`src/app/ci/pipeline_runner.spl:232-250`). The `app.ci` package exports only the setup dashboard (`src/app/ci/__init__.spl:1-2`).
- `central` stays the default, but it now fails with a typed capability error until MIN-C exists. `ssecd` has a broker library but no listener (`src/app/ssecd/main.spl:43-54`).
- MIN-C on Linux waits for new isolation and for removal of the embedded Python launcher (`src/lib/nogc_sync_mut/sosix/linux/containment_v1.spl:238-294,451-454`).
- `pipeline_runner_spec` on 2026-12-28 passed 7 of 8. The `native-container` example does not run in the interpreter until a missing binding is released ([record](../../../08_tracking/bug/interp_file_atomic_write_mode_unbound_2026-12-28.md)). The previous record was FAIL 6/8 (`doc/03_plan/agent_tasks/orchestrator_native_qual_diag_20261204.md:279`).
- Native Ed25519 is measured: sign p95 1.7 ms, verify p95 14.9 ms ([result](../simple_ci_components/10_kms.md#after-the-2026-12-29-speedup)).

Deliver one installed Linux x86-64 workflow that accepts a local candidate, reproduces a known loader failure, executes the fixed candidate, and records evidence that can be checked offline. It arrives in two slices. MIN-C adds independently verifiable signed evidence: a reviewer must be able to recover the exact input bytes, protected test, execution host and signing host from a job ID. All names introduced below are proposed contracts. This document defines the shared minimum for every app and library.

## Delivery slices

MIN-A comes first. MIN-C starts to count only when its prerequisites pass. MIN-A matches CI0 and CI1, and MIN-C matches CI2, in [05](../simple_ci_components/05_sci.md).

### MIN-A · advisory

**First tasks**, before any other MIN-A work:

1. Re-run `test/02_integration/app/ci/pipeline_runner_spec.spl` on the current release build (last record: FAIL 6/8, 2026-12-04). Fix or file each failure. One recorded failure is on the `native-container` lane, so the result decides which `runtime_class` the loader profile can use.
2. Measure native Ed25519 sign and verify. Do not rely on any latency target before this. It is the single SDK1 and K0 gate in [11](11_stdlib.md) and [10](../simple_ci_components/10_kms.md), not an extra one.

**Flow** on one Linux host:

1. Capture the tree as `CiSourceSnapshotV1` ([04 P0](../simple_ci_components/04_scv.md)).
2. Load the protected loader plan from an installed store outside candidate control. It is an existing `PipelineV1` plus its Job templates, referenced by `CheckPlanV1`. The plan digest covers both. MIN-A has no signer for the plan, so its protection is the installed store plus that digest.
3. Run it through `run_pipeline` in `src/app/ci/pipeline_runner.spl`.
4. Record local evidence from the `JobReceiptV1` and `RunReceiptV1` values. It is unsigned, or a `LocalResultV1` signed in mode 1A ([11](11_stdlib.md)).
5. Check it with the offline verifier.

New work in MIN-A, because the current runner does not do it. All four rows block MIN-A done:

| New work | Acceptance |
|---|---|
| `sci` command that calls `run_pipeline` | The installed command runs the loader profile end to end. |
| Give each job the captured snapshot read-only, and a per-job timeout | One changed source byte blocks launch. A job that needs more than 60 s is not cut off. |
| Harness-owned verdict | Exit 0 with a missing or wrong assertion does not pass. |
| Local journal and evidence bound to source and plan digests | A restart after launch never reruns silently. Evidence for one revision does not verify for another. |

The `native-process` lane is an ordinary host process with no isolation. The Podman lane uses bridge networking. Neither seals output. Label every MIN-A screen, record and export **advisory**. Unsigned evidence shows internal consistency only; anyone who can write the files can replace it. MIN-A has no central grant, receipt, settlement or result.

### MIN-C · central

Two enrolled hosts, signed grant, receipt, settlement, restricted SSH signing and audit. These prerequisites apply on Linux. They can be built in parallel; they are integrated and accepted in this order:

| Order | Prerequisite | Delivered by |
|---|---|---|
| 1 | Isolation axes, with the inside-job deny tests | [07](../simple_ci_components/07_container.md) slice C0.5 |
| 2 | Removal of the embedded `python3` launcher from `sosix/linux/containment_v1.spl`. Acceptance: containment tests pass on a host without `python3` | [07](../simple_ci_components/07_container.md), with C0.5 |
| 3 | Per-attempt lease, after runner enrollment | [08](../simple_ci_components/08_orchestrator.md) slices O1a, then O1b |
| 4 | `ssecd` broker daemon, token exchange, then the permit route | [09](../simple_ci_components/09_ssso.md) phases ID0, ID1, then the ID2 permit route |
| 5 | Extracted hosted SSH, then the fixed-command server and signing service | [11](11_stdlib.md) the SSH part of SDK3, then [10](../simple_ci_components/10_kms.md) K1 |

Connecting these also needs the sealed Linux run ([07](../simple_ci_components/07_container.md) C1 and C2), the grant handoff ([08](../simple_ci_components/08_orchestrator.md) O2) and the durable signing ledger ([10](../simple_ci_components/10_kms.md) K2).

## 1. Default and secondary modes

| Mode | Execution, custody and authorization | Permitted use |
|---|---|---|
| `central` · default | An enrolled supervisor on the selected local or LAN host launches a fresh Simple container. SCI sends an authenticated, restricted SSH request to a separate signer. The signing host holds the result key or a protected KMS handle. | Required checks only when the runner class, isolation, credentials, test plan, policy and evidence meet the protected branch requirements. Release additionally requires scoped approval. |
| `local-software` · 1A | A separate broker account observes the local run and signs the manifest with a local software key. The mode name selects the local path. The evidence is 1A only when the broker signs it. | Offline and development diagnostics. Signature and audit are preserved as local evidence. |
| `local-tpm` · 1B | The same broker uses a hardware-backed local key through the optional TPM library. | Advisory hardware-backed evidence. The host still supplies the observations. |

`central` is the default as a design decision. Until MIN-C exists, a request for it, including a command with no `--mode`, fails at once with a typed capability error that names the missing capability. It creates no job and never falls back to a local mode.

In MIN-A, `local-software` evidence is unsigned unless a separate broker account is installed. Unsigned evidence is not 1A and must never carry the 1A label; it says it is unsigned. MIN-A is complete without a signature. The broker that 1A needs has no daemon today ([09](../simple_ci_components/09_ssso.md) ID0); whether 1A signing waits for ID0 or uses a smaller broker is open. 1B belongs to neither slice. It waits for the [TPM library](../simple_ci_components/06_tpm_stdlib.md).

Select 1A or 1B explicitly. Once MIN-C exists, a central outage leaves the job pending or rejected under its deadline. A missing TPM fails a requested 1B run with a capability error. Every mode has distinct key purposes and trust policies. A local run may request a fresh central execution from its snapshot.

**Threat boundary.** The LLM, user scripts, candidate code, comments and generated reports may submit work and influence job data. They have no authority to choose the trusted policy, enroll a host, pick a central key, publish a check, mark their own tests passed or approve a release. A managed worker supervisor, host OS, approved harness, SCI controller, identity authority and signer are part of the trust base. An ordinary container shares the host kernel. A hostile host administrator can misrepresent execution even with read-only mounts or a TPM. If administrator compromise is in scope, require a fresh run on a separately administered, eligible worker before accepting the gate. Run untrusted external code in a dedicated qualified VM-backed pool or reject that job class until the pool is ready. [SLSA build isolation](https://slsa.dev/spec/v1.2/build-requirements) · [OWASP agent controls](https://cheatsheetseries.owasp.org/cheatsheets/AI_Agent_Security_Cheat_Sheet.html)

## 2. Operation and key placement

The diagram shows the MIN-C flow. MIN-A has no SSSO, Orchestrator, grant, signing host or audit store.

```mermaid
flowchart TD
  A["Developer or agent submits local candidate"]
  B["SCV freezes exact tree and stores objects"]
  C["SSSO authenticates and scopes the principal"]
  D["SCI plans checks and holds grant and SSH client key handles"]
  E["Orchestrator reserves an enrolled runner and lease"]
  subgraph W["Selected execution host"]
    F["Supervisor validates grant and holds runner identity key"]
    G["Simple container runs protected checks with private scratch"]
    H["Supervisor reads sealed output and signs execution receipt"]
    F --> G --> H
  end
  A --> B
  B --> D
  C --> D
  D -->|"reserve"| E
  E -->|"assignment and epoch"| D
  D -->|"signed grant via Orchestrator"| F
  H -->|"authenticated evidence via Orchestrator"| I["SCI verifies the run"]
  I -->|"restricted SSH"| J["Signing host checks evidence and uses result key"]
  J --> K["Independent audit store commits signing record"]
  K --> L["SCI verifies and publishes the decision"]
```

**Key delivery.** Distribute public verification keys through a pinned, versioned trust bundle. Send a one-use task grant containing a fresh nonce, assigned runner, lease epoch, scope, deadline and input digests. Where object access is required, give the supervisor a short-lived, audience-bound read lease for the selected objects and an attempt-scoped upload lease. Keys for task approval, SSH client authentication, SSH host identity, runner evidence, final CI attestation and release authorization are separate. A server sending a key to a worker means sending public verification material or a scoped credential. All long-lived private signing keys stay with their enrolled owners.

Use SSH exclusively for SCI's central signing request. The worker and agent cannot open the signer session. An existing authenticated Orchestrator transport may carry dispatch and results under another service identity. A signer-side public trust snapshot, local policy and an authenticated revocation feed supply independent checks. No arbitrary remote command, generic signature endpoint, forwarded agent, interactive terminal or caller-defined file path belongs in this protocol.

## 3. Minimum implementation by owner

| Component | Reused | New work | Slice | Acceptance evidence |
|---|---|---|---|---|
| [SCV](../simple_ci_components/04_scv.md) | SCV client and local capture | `CiSourceSnapshotV1`, persisted bytes, accepted intake and revision mapping; offline SDK client. The client sits in frozen `src/app/scv`, so its changes go to Caret Suite. | A: local capture. C: gateway admission | Rehydrate in a second location and match the digest. Alter one included byte and block launch. |
| [SCI](../simple_ci_components/05_sci.md) | `PipelineV1`, `JobV1`, `expand_pipeline`, `run_pipeline` and its receipts | CLI, `CheckPlanV1`, protected plan store, verifier and the runner changes listed for MIN-A. Controller service, durable attempts and a shadow branch check. | A: CLI, plan, verifier. C: controller, branch check | One job progresses from input through signed result and replay. Stale work never publishes to the latest SHA. |
| [SSSO](../simple_ci_components/09_ssso.md) | `ssod`, the `ssecd` entry point and broker library | `ssecd` daemon, token exchange, enrollment routes and lease scopes (ID0, ID1). | C | An agent can request a loader profile. Its token cannot issue a grant, enroll a key or authorize publication. |
| [KMS and signing service](../simple_ci_components/10_kms.md) | SSH protocol code and crypto facades | Fixed-command SSH server, `sci-sign-v1` operation, signer-owned qualified key and durable decision ledger (K0 to K2). | C (the Ed25519 measurement is in A) | Replaying identical evidence returns the original result. Altered or revoked evidence is refused and logged. |
| [TPM standard library](../simple_ci_components/06_tpm_stdlib.md) | Purpose-bound provider contracts | Capability discovery, bounded commands and enrolled quote verification. Restricted signing for 1B qualified separately. | Neither. Needed for 1B or a quote policy | Emulator receipts indicate emulation. Require real-device signing and verification before enabling 1B on a platform. Machine support is optional for central mode unless required by policy. |
| [Simple Container](../simple_ci_components/07_container.md) | Pure container runtime, cgroup limits and write confinement | Isolation axes, `python3` launcher removal, sealed output handoff (C0.5 to C2). | C | A child cannot write the source, access host credentials, survive teardown or change the sealed result. |
| [Orchestrator](../simple_ci_components/08_orchestrator.md) | Worker registration, heartbeat and capacity owner | Runner enrollment extension (O1a), per-attempt lease with renewal and fencing (O1b), grant handoff and recovery (O2). | C | One live runner completes the slice. A second runner proves assignment and stale-epoch handling before enabling fleet placement. |
| [Shared SDK](11_stdlib.md) | Strict SDN decoder, encoder, SHA-256 and Ed25519 facades | Strict record codecs with unknown-field rejection, typed errors, public verifier, hosted SSH transport and interfaces to BuildRunner, SSpec and audit. | A: records, verifier. C: transport | Independent CLI, service and installed-consumer binaries agree byte for byte and reject malformed cross-version inputs. |

The acceptance column describes the full component. A slice delivers only its part.

Use the existing native BuildRunner and SSpec harness pinned outside candidate control. The test supervisor owns the test list and verdict calculation. For the first loader fixture it controls the input, executable identity, expected diagnostic or behavior, timeout and observed output. A JUnit file, exit zero or a log claiming success is insufficient evidence. Hold the harness and expected assertions constant across both runs. In MIN-A the harness-owned verdict is new work. Running the payload through BuildRunner in the pure container runtime is MIN-C work ([07](../simple_ci_components/07_container.md) C1).

## 4. Lifecycle and signed objects

The diagram and steps show the MIN-C flow. MIN-A uses step 1 for local trees, runs the plan as in step 3 without isolation or a sealed output, and records unsigned or 1A evidence. It has no reservation, central grant, receipt signature or settlement, and publishes no decision.

```mermaid
flowchart TD
  A["Admitted snapshot"] --> B["Reserved and granted"]
  B --> C["Running"]
  C --> D["Sealed output and runner receipt"]
  D --> E["Evidence verified"]
  E --> F["Signing pending"]
  F --> G["Signed and audit committed"]
  G --> H["Gate evaluated"]
  C -->|"lost contact"| I["Reconcile assignment"]
  I -->|"matching receipt"| D
  I -->|"lease fenced"| J["Unresolved or retry as new attempt"]
  E -->|"conflict or revocation"| K["Reject and record"]
```

1. Resolve the installed policy, repository ID and candidate. For a dirty tree, SCV supplies the base, captured tree and patch identities. Mark it preflight. A merge check takes the exact merge candidate and current base from the configured forge. Bind the host, target and actual execution runtime independently.
2. Ask Orchestrator to reserve a matching host. Bind its registered ID and key to a fresh `job_id`, `attempt_id` and `lease_epoch`. SCI signs `TaskGrantV1` after admission. `runner_id` is the wire name for the already registered `worker_id`, not a second identity. `lease_epoch` means only this per-attempt CI lease. A repeated grant on the same runner returns the recorded attempt state. Reassignment requires fencing the old epoch and issuing a fresh attempt.
3. Materialize the immutable inputs and run. Write only to an empty attempt-local writable layer, scratch and output. Close all writers, terminate descendants, revoke write access, seal a snapshot, and reopen it read-only for the collector. Reject redirects, unexpected devices, special files, undeclared outputs and quota violations. Record stdout and stderr as bounded data. Compute hashes over actual bytes while storing immutable objects.
4. The supervisor creates `ExecutionReceiptV1` with the grant binding and signs it with the runner identity. It is the signed, grant-bound envelope derived from the local unsigned `JobReceiptV1` and `RunReceiptV1` records. Orchestrator relays the original bytes. SCI verifies enrollment, scope, lease settlement, protected assertions, expected outputs and storage closure. The accepted receipt must correspond to the current, unrevoked grant and assignment.
5. SCI sends the grant, sealed receipt, signed settlement and policy references over the restricted SSH channel. The signer validates each binding against installed trust and policy, constructs `CIResultV1` and commits the signature and audit record durably before returning. SCI checks the returned statement and signature against expected fields and authorized signer generation. A verified failure remains a failure. Invalid evidence produces a denial record.
6. Publish a decision only for the exact revision and policy that still apply. Retry publication via an idempotent outbox. Link the signed evidence to SCV and the Bug/TODO database. Require separate authorization for publication of an SDK artifact and bind that approval to its destination and digest.

A job may comprise multiple planned shards. Treat each execution as a distinct job under a shared run ID. Verify the expected shard set before aggregation. Never infer a missing outcome from other successes. Store the prior receipt even if a later change supersedes the run.

## 5. Host accountability

The full ledger below is MIN-C. A MIN-A journal keeps the source, plan, host, command, result and output fields, and marks central grant, runner key and signer fields as absent. A signed 1A run records its local grant and key.

| Audited event | Fields retained in the private ledger |
|---|---|
| Admission and grant | Requesting user and agent identity, delegated scope, repository, candidate and exact source digest, policy revision, case IDs, worker class, limits, grant issuer, job/attempt and expiry |
| Launch and finish | Selected and actual runner ID, enrolled runner key ID, boot incarnation, lease epoch, container ID, provider, target, image/toolchain/harness digests, approved executable and redacted arguments, start/end UTC, monotonic duration, status, resources and output digests |
| Signing or refusal | Calling SCI service and SSH identity, authenticated SSH server identity, signer instance and host ID, result key ID and version, provider type and operation reference, exact signed payload digest, grant and receipt digests, policy digest, mode, reason and time |
| Verification and use | Verifier version and trust bundle, audit reference, signature verification result, gate verdict, revision, check ID, issue transition and any later revocation |

Derive the signer host from enrolled configuration and authenticated server identity. The human-readable host label may change. Preserve its stable ID and key history. A cloud KMS key can identify a managed service and request, while the physical HSM may be undisclosed. Record that distinction. The private ledger retains the exact signed bytes and signature by digest. Provide permission-scoped lookups by host, key, revision and job. Never log bearer tokens, private keys, raw credentials or secret-bearing commands.

### Example audit readback

The following is a synthetic reviewer view. Digest labels are shortened for display. Retain full authenticated records and exact byte references in storage.

| Query for `job-184`, attempt `a2` | Example response |
|---|---|
| What was requested? | Agent `dev-session-7` acting for a developer requested `loader-linux-x64`. SCI selected policy `loader-p3` and source `src-82`. |
| Which host ran it? | Enrolled runner `worker-04`, boot `b17`, receipt key `rk-4-v2`, lease epoch `41`, fresh container `ctr-188`. |
| What did it observe? | Protected case `reject-malformed` failed. Both controls passed. The task's log contained the word PASS. The protected assertion determined the failure. |
| Which host signed what? | `signer-02`, SSH identity `host-02-v4`, used result key `ci-result-v6` to sign `CIResultV1` with outcome `fail`. Audit `ev-593` resolves the exact signed bytes, signature, grant, receipt and settlement. |
| What action followed? | Independent verification succeeded. The gate denied the candidate. An authorized patch creates another run. The failed result remains queryable. |

A second request using the same attempt and a different outcome creates a conflict event. If there is no authenticated execution receipt, write a denial and leave the signed-result field empty.

## 6. First end-to-end run

Build a tiny regression where a pinned loader incorrectly accepts a malformed test fixture. Select a real defect with a confirmed bad revision or introduce an isolated teaching fixture and label it synthetic. Freeze the exact check and required passing controls. Submit the known-bad and fixed revisions separately through the installed CLI. The bad run must fail the specified assertion for the expected reason, the candidate must pass it, and both must pass the unaffected controls. An environment failure on the baseline makes the comparison inconclusive. For a merge exercise, repeat on the actual queued tree if it differs.

Implement these commands in the SCI CLI for the first installed run. That run is MIN-A, so it selects `local-software` explicitly. MIN-C uses the same commands with `--mode central`.

```sh
sci submit --worktree . --profile loader-linux-x64 --mode local-software
sci status --job JOB_ID --format sdn
sci evidence --job JOB_ID --attempt ATTEMPT_ID
sci verify --bundle RESULT_BUNDLE --policy POLICY_ID
sci replay --job JOB_ID --attempt ATTEMPT_ID
```

The replay operation submits a new authorized attempt and references its parent. The verifier resolves `POLICY_ID` from an installed protected store. Logs and shell arguments cannot widen granted permissions.

## 7. Release tests and performance

A is MIN-A and C is MIN-C. An advisory subset that passes does not pass the test. All ten tests pass only in MIN-C.

| SSpec ID | Exercise | Required outcome | Slice |
|---|---|---|---|
| MIN-01 | Fake success text, forged event or changed assertion list | Harness mismatch or missing evidence blocks the gate. | A: fake success text and changed assertion list. C: all, with forged events and the gate |
| MIN-02 | Change one source, policy, image, artifact or destination field | Reject mismatched binding at the first applicable verifier. | A: source and plan digests. C: all, with image, artifact, destination and grant bindings |
| MIN-03 | Copy a valid receipt to another worker, grant or attempt | Reject and retain the conflicting record. | C |
| MIN-04 | Crash after launch, after signing, after external publication | Reconcile each step without duplicate execution, conflicting signatures or duplicate closure. | A: crash after launch only. C: all |
| MIN-05 | Lose the signer or audit store, expire the grant, revoke a runner | Hold or deny centrally. Local evidence stays advisory. | A: local evidence stays advisory. C: all |
| MIN-06 | Convert 1A or 1B into a central claim by relabeling | Reject key purpose, trust tier or signed payload mismatch. | A: relabelled unsigned or 1A evidence is rejected. C: all. The 1B case uses a 1B-typed record signed with a test key, so it needs no TPM hardware |
| MIN-07 | Run under two enrolled hosts and rotate signing service | Look up each result by the correct runner and signer, including the previous key version. | C |
| MIN-08 | Replay the independent verifier on a clean offline SDK | Verify historical evidence under the supplied trusted snapshot. Show stale status when live eligibility requires fresher policy. | A: offline replay of advisory evidence. C: all |
| MIN-09 | Supply duplicate keys, oversized inputs, unsafe paths or incomplete shard sets | Fail with bounded resource use and a typed reason. | A: duplicate keys, oversized inputs and unsafe paths. C: all, with shard sets |
| MIN-10 | Run a successful preflight, then move the base or merge revision | The preflight remains visible. The new revision needs its own required decision. | A: the preflight stays visible and bound to its revision. C: all |

**Performance experiment.** Measure an empty task, the loader check, a full compiler build and a large-output job at 1, 4 and 16 concurrent jobs on pinned hardware. Separate queue, reservation, snapshot, fetch, container setup, payload, sealing/upload, signing, verification, audit and publication. Report cold and warm p50, p95, p99, maximum RSS, CPU time, bytes sent and retained, failures and rejected grants. Compare equal security profiles with and without connection reuse, prefetch and streamed hashing. Record 30 cold observations and at least 1,000 warm operations per latency-critical signing configuration, retaining distribution and sample size.

Target warm **p95 under 100 ms** from finalized evidence at SCI through verified central signature and durable audit acknowledgement on a LAN. Target warm local 1A broker p95 under 2 ms for a small manifest. One Ed25519 signature takes 1.2 ms of that at p50 and up to 1.7 ms at p95 ([result](../simple_ci_components/10_kms.md#after-the-2026-12-29-speedup)). Report 1B by hardware model. These are engineering goals, unmeasured until the benchmarks run. Time to the first actionable failure is separate from time to an eligible gate. Never remove verification, isolation or durability to hit a threshold.

## 8. Definition of done

Existing required build and platform checks keep their authority through both slices, until separately migrated.

**MIN-A is done when:**

- The `pipeline_runner_spec` re-run and the Ed25519 timings are recorded, with failures fixed or filed.
- The installed command shows the known-bad run failing for the expected reason, the fixed run passing and the controls passing. An infrastructure failure is reported as inconclusive.
- The offline verifier accepts the evidence and rejects changed source or plan digests.
- `--mode central` and an omitted `--mode` both fail with the typed capability error, with no job created.
- The advisory parts of the tests above pass, and every result is labelled advisory.
- Source and SDK pins, the proof bundles, the native runtime dependency inventory and a negative test report are delivered.

**MIN-C is done when:**

- The prerequisites above pass in order, and MIN-01 to MIN-10 pass across two hosts.
- The source and SDK pins, one proof bundle per case, audit lookup by both hosts, native runtime dependency inventory, exact replay record, negative test report, benchmark results and a rollback rehearsal are delivered.
- The shadow run and the required gate come after MIN-C, in CI3 of [05](../simple_ci_components/05_sci.md) (step S7 in [00](00_report.md)). Enable the gate only after independent verification, outage handling and the compatibility suite pass.
