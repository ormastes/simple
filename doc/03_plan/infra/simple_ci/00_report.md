# Simple CI · signed local execution in Pure Simple

**Architecture and implementation reports · 28 December 2026 · English edition**

**Recommendation.** Keep the SDK in Simple, on `release/1.0.0`. Extend the CI pipeline that already exists there. Deliver an advisory loader run first (MIN-A). Build the missing isolation, lease, identity and signing parts next, then turn on central signing (MIN-C). Create `simple-ci` and `simple-security` only after the shared records and verifier are merged in `simple`. The security repository builds SSSO and KMS as separate services with different credentials and release controls.

## Refresh 2026-12-28 (release/1.0.0 @ 2224c8a5)

The plans were re-checked against source on `release/1.0.0`. Each report has its own refresh section with evidence. These results change the programme:

| Finding | Effect on the plan |
|---|---|
| A CI pipeline exists: `src/lib/common/contracts/orchestration/ci_v1.spl` and `src/app/ci/pipeline_runner.spl` | SCI extends it. `CheckPlanV1` wraps a `PipelineV1`. No second job type or scheduler. |
| Linux containment reports no read confinement, network isolation, PID isolation or root remap (`src/lib/nogc_sync_mut/sosix/linux/containment_v1.spl:451-454`) | New slice C0.5. Central mode on Linux is blocked until its tests pass. |
| The Linux containment launcher needs a host `python3` (same file, `:238-294`, `:433`) | Must be replaced before the strict Pure Simple path can pass. |
| There is no per-attempt CI lease | New work in the Orchestrator. Existing `lease_epoch` fields for panes and memory placement are unrelated. |
| `ssecd` has no listener and `ssod` has no token exchange | Broker daemon and agent delegation are new SSSO work. |
| Release has an SSH client tied to SimpleOS modules. By source reading, its server cannot serve a session on Linux, and it has no fixed-command restriction | Extract a shared SSH library into `simple`, add a hosted server driver, and add the restricted `sci-sign-v1` endpoint. `src/os` is frozen, so SimpleOS caller changes go to `simple-os`. |
| Native Ed25519 takes 1.2 ms to sign and 13.5 ms to verify (p50, x86_64, 2026-12-29; [result](../simple_ci_components/10_kms.md#after-the-2026-12-29-speedup)) | The 100 ms central target has room. The 2 ms local target has room for one signature and little else. |
| Local receipts and host attestation already exist | [05](../simple_ci_components/05_sci.md) states what happens to each one. |
| `SourceSnapshotV1` is already defined three times | The CI record is `CiSourceSnapshotV1`. |
| Release is 9,430 commits ahead of main, and main is 8 ahead | All Simple work targets `release/1.0.0`. Nothing waits for a port from main. |

The component reports moved to `../simple_ci_components/` because the repository allows ten files per directory.

**First implementation document** — [Minimum implementation for signed local CI execution](03_minimum.md). It defines the complete first run, key placement, audit fields, commands, failure handling, benchmark protocol and ten acceptance tests. Use the component reports for subsequent work.

This is a source-informed design and delivery plan. Repository creation, catalog edits, production enrollment, signing, benchmarks and release qualification remain implementation work. Proposed names, CLI operations, import paths and targets are subject to the checks in these reports.

## Decisions for the first release

1. **Trust the approved test and its observations.** A local user or LLM can submit exact source bytes. SCI chooses the protected test plan. The runner independently measures the command and result. The model receives diagnostics and can submit a repair. It has no access to approval or signing keys.
2. **Keep the collector outside the job.** An enrolled Linux supervisor starts a fresh Simple container with immutable inputs. The task writes private scratch and output. After all writers have stopped, the supervisor seals the output and reads it through a read-only view. The trusted harness supplies the expected assertions.
3. **Keep signing on the signing host.** Send a signed task grant, scoped object access and public trust material. Only the SCI service uses the restricted SSH signing operation. The signing service validates evidence independently and retains the final key or provider handle.
4. **Record both hosts and the exact signed data.** A reviewer can trace a job to the runner and boot, approved command, source, test plan, output, signer host, key version, provider operation, signed bytes, policy, verification and subsequent use. A signed failure is valid evidence of failure.
5. **Retain explicit advisory modes.** A separate local software broker is 1A. A TPM-backed local broker is 1B. Neither authorizes a protected merge or release. A central outage keeps central work pending or failed under its deadline.
6. **Match trust to execution.** Containers share their host kernel. A developer-controlled administrator can falsify observations. Require an independently administered, qualified worker when that threat matters. A TPM quote can add platform evidence within the policy. The test outcome still needs independent observation.

## Report map

| Workstream | Detailed report | First observable deliverable |
|---|---|---|
| Ownership | [01 · Repository creation](01_repositories.md) | Creation order for two service repositories that consume one pinned SDK |
| Ecosystem | [02 · Simply and SPM](02_simply.md) | Concrete catalog row proposals, evidence requirements and clean-install gates |
| Integration | [03 · Shared minimum](03_minimum.md) | Advisory loader run (MIN-A), then the central run (MIN-C) |
| SCV | [04 · Source snapshot and gateway](../simple_ci_components/04_scv.md) | Exact local tree restored on another host |
| SCI | [05 · CI server, CLI and verifier](../simple_ci_components/05_sci.md) | Protected plan, durable attempt, independent verification and shadow check |
| TPM | [06 · Standard library](../simple_ci_components/06_tpm_stdlib.md) | Bounded TPM 2.0 interfaces, emulator tests and hardware qualification |
| Simple Container | [07 · Runtime and supervisor](../simple_ci_components/07_container.md) | Fresh isolation, bounded run and sealed results |
| Orchestrator | [08 · Fleet execution](../simple_ci_components/08_orchestrator.md) | Enrolled assignment, fenced lease, signed settlement and recovery |
| SSSO | [09 · Identity and delegation](../simple_ci_components/09_ssso.md) | Scoped user and service access, trust distribution and revocation |
| KMS | [10 · Signing service](../simple_ci_components/10_kms.md) | One eligible result through restricted SSH with durable audit |
| Shared SDK | [11 · Standard library and contracts](11_stdlib.md) | Typed facades for all seven capabilities, common verifier and native SSH |

## Execution order

Work inside one step can proceed in parallel. A step starts when the exit condition it depends on is met.

| Step | Work | Depends on | Exit condition |
|---|---|---|---|
| S0 · Measure | Re-run `pipeline_runner_spec` (last record: FAIL 6/8, 2026-12-04). Measure native Ed25519 sign and verify | None | Both results recorded. Failures fixed or filed |
| S1 · Records | CI records, codec, golden fixtures and offline verifier in `simple` ([11](11_stdlib.md)) | None | SDK0 passes and golden fixtures agree |
| S2 · Advisory run (MIN-A) | Source capture ([04](../simple_ci_components/04_scv.md)), protected loader plan on the existing pipeline runner ([05](../simple_ci_components/05_sci.md)), local evidence | S0, S1, then `simple-ci` created to hold the CLI ([01](01_repositories.md)) | Known-bad run fails, fixed run passes, controls pass, evidence verifies offline. Labelled advisory |
| S3 · Isolation | Slice C0.5 and removal of the Python launcher ([07](../simple_ci_components/07_container.md)) | None | Deny tests pass from inside the job |
| S4 · Lease and identity | Runner enrollment and per-attempt lease ([08](../simple_ci_components/08_orchestrator.md)). Broker daemon, token exchange and permit route ([09](../simple_ci_components/09_ssso.md)) | S1 | Two runners, stale lease refused, role matrix passes |
| S5 · Signing path | Hosted SSH and fixed-command server ([11](11_stdlib.md)), signing service and ledger ([10](../simple_ci_components/10_kms.md)) | S0, S1, then `simple-security` created to hold the signer ([01](01_repositories.md)) | Restricted signing works between two hosts and every other command is refused |
| S6 · Central run (MIN-C) | Connect grant, receipt, settlement, signing and audit ([03](03_minimum.md)) | S2 to S5 | MIN-01 to MIN-10 pass |
| S7 · Adoption | Package releases ([01](01_repositories.md)), Simply rows ([02](02_simply.md)), shadow check, reviewed cutover | S6 for cutover | Reviewed parity and a rehearsed rollback |
| S8 · Scale | TPM hardware tier ([06](../simple_ci_components/06_tpm_stdlib.md)), other operating systems, product extractions, hosted KMS | S6 | Proof per platform |

TPM library work can start any time after S1. Central mode needs it only where policy requires platform attestation. Existing required checks keep their authority until the S7 cutover.

### Owner decisions, 2026-12-29

1. The receipt key gets its own host user. The mount namespace alone is not enough. ([07](../simple_ci_components/07_container.md))
2. The shared SSH library lands in `simple` first. The SimpleOS callers then move to it in `simple-os`, and the old protocol copy is removed in that change. ([11](11_stdlib.md))
3. The Simply catalog follows `main` for the `simple` project. Work that lands on `release/1.0.0` appears there only after it is promoted to `main`. ([02](02_simply.md))

## Latency and trust comparison

| Path | What is being timed | Planning value and safe optimization |
|---|---|---|
| Central, fresh connection | Connection, SSH authentication, evidence validation, provider, audit and verification | Measure the cold distribution. Use it as the secure baseline. |
| Central, reused connection | Finalized evidence at SCI through verified result and durable audit acknowledgement | Target warm p95 below 100 ms on the reference LAN. Reuse a pinned connection with a fresh channel and request authorization. |
| Local software, 1A | Small-manifest broker signing operation | Target warm p95 below 2 ms. Report local durable recording separately. |
| Local TPM, 1B | Device signing, broker work and optional quote measured separately | Benchmark each actual chip and bus. Reuse the device context and issue at most one quote per required challenge. |
| Runner setup | Fresh container startup excluding queue and workload | Target warm p95 at most 1 s. Reuse verified immutable lower data and allocate new writable state. |

These scopes differ. They cannot establish an end-to-end speed ratio. The targets are proposals. As a hardware reference, [wolfTPM's benchmark table](https://www.wolfssl.com/documentation/manuals/wolftpm/benchmarks.html) reports average P-256 signing times of 35.6 ms on an Infineon SLB9672 and 190.1 ms on a Nuvoton NPCT650. Those measurements exclude Simple's broker, audit and network.

Measure the same central fixture cold and warm with equal verification, durability, key custody and workload. Optimize hashing while receiving bytes, fetch only missing objects, keep the authenticated SSH transport warm and submit one result manifest per authorized attempt. Log queue, key operation and durable acknowledgement separately. Roll back an optimization if a negative test changes or a required audit event disappears.

## Evidence base and limits

The review used selected source paths at the following revisions. Refresh the bases before applying any plan. The reports distinguish the active owner, compatible copy and proposed destination.

| Source snapshot | Decision informed |
|---|---|
| [Simple release/1.0.0 · 76003171](https://github.com/ormastes/simple/tree/76003171f3fdf45ce708aab0aff2dc8dda1fa105) | SDK, frozen app paths, existing SSO contracts, KMS adapters and current compatibility |
| [Simple main · 78d25402](https://github.com/ormastes/simple/tree/78d25402a210915734e5de95eb9716e36477f660) | Observed for comparison only. The SSH and runtime work starts from release |
| [Caret Suite main · dc6bad2e](https://github.com/ormastes/simple-caret-suite/tree/dc6bad2e1a28dc04e72829371354a3b6fba34654) | Active SCV, signed CI history, workflow and Orchestrator ownership |
| [Simply main · 5f289432](https://github.com/ormastes/simply/tree/5f2894323aaf72bb14285ea9d5d01cb91407bf13) | Existing project and capability records, delivery ledger, release pins and downloads |
| [Simple Registry main · a946bd22](https://github.com/ormastes/simple_registry/tree/a946bd22d0c46763ec6c2882ee59487d99cc62c2) | Distinguish namespace governance from confirmed package availability |

### Tools and research reflected in the design

| Reference | Idea used in Simple |
|---|---|
| [Buildkite signed pipelines](https://buildkite.com/docs/agent/self-hosted/security/signed-pipelines) | Verify authorized instructions on the worker before execution. |
| [Dagger](https://docs.dagger.io/getting-started/introduction/) | Run the same typed checks before push and on CI. Keep execution authority explicit for each run. |
| [Tekton Chains](https://tekton.dev/docs/chains/) | Observe completion outside the task and sign an immutable result. |
| [in-toto, USENIX Security 2019](https://www.usenix.org/conference/usenixsecurity19/presentation/torres-arias) | Link source, authorized steps and product identities through verifiable records. |
| [Sigstore usability study, USENIX Security 2026](https://www.usenix.org/conference/usenixsecurity26/presentation/kalu) | Show who signed and what the verifier accepted in a single evidence view. |
| [SLSA build requirements](https://slsa.dev/spec/v1.2/build-requirements) and [IETF RATS](https://www.rfc-editor.org/rfc/rfc9334.html) | Separate trusted build controls, platform evidence, appraisal and policy decisions. |

These references guide the design. The plan makes no certification claim. External products are benchmarks, protocol peers or test oracles. The strict production path uses compiled Simple with audited OS and device boundaries.

## Progress 2027-01-01 (release/1.0.0 @ 03bb68b7)

Landed foundation slices (advisory/dry-run until admin secrets, LAN host, and signer deployment are provisioned):

| PR | Commit | Scope |
|---|---|---|
| `#22856` | `be39dd7403a5` | `scripts/ci/windows-msvc-worker.shs` (`preflight` + Job Object `run-task`), `windows-2025` alignment across `windows-build.yml`, `rr-remote-build.yml`, `platform-wide-rc.yml` |
| `#22857` | `3e9f85996d50` | `config/ci/simple_ci_policy.sdn` (20 slots, 600s budget), `scripts/ci/simple-ci-plan.shs`, `emit-simply-tag-event.shs`, `.github/workflows/simple-ci-controller.yml` (report-only) |
| `#22861` | `c30f4eb5c35c` | `src/app/cache_gateway/` hardened for 4 retained sets (`main_1`/`main_2`/`release_1`/`release_2`), atomic swap, rollback, lease protection, Mode A publish |
| `#22868` | `b583adb9f97f` | `config/ci/ci_home_arpa.sdn`, `scripts/ci/{setup-ci-server,setup-windows-msvc-worker,check-gh-ci-readiness}.shs` |
| `#22869` | `03bb68b706b5` | Pure-Simple CI server (`src/app/ci/{slot_ledger_v1,check_plan_v1,execution_receipt_v1,server_v1,main}.spl`) extending `ci_v1.spl` & `pipeline_runner.spl` (14/14 spec PASS on `rc-1.0.0-rc.86`) |
| `#22870` | `c56cf9079f98` | Scoped sync of 45 CI config/workflow/script files onto `main` so GitHub Actions registers workflows |
| `simply#51` | `f1800e9c5e98` | `ormastes/simply` tag-only receiver (`.github/workflows/ci-tag-status.yml`, `scripts/ingest_release_tag_ci.sh`, `client_payload.payload` envelope, 82/82 PASS, dry-run `53095526410` PASS) |

**Still open / unprovisioned:** Linux C0.5 containment axes and embedded `python3` launcher removal, physical `ci.home.arpa` host provisioning, central KMS/Authenticode signer deployment, 6 GitHub secrets (`CACHE_GATEWAY_URL`, `CACHE_GATEWAY_TOKEN_ID`, `CACHE_GATEWAY_SECRET`, `CACHE_GATEWAY_ROOT`, `PROMOTION_SIGNING_KEY`, `SIMPLY_DISPATCH_TOKEN`), and 2 repo variables (`SCHEDULED_RC_PUBLISH`, `CACHE_APPROVED_WORKFLOW_DIGEST`).
