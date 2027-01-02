# SCI controller, CLI and independent verifier

**Proposed full implementation · 28 December 2026**  
[Report index](../simple_ci/00_report.md) · [Minimum workflow](../simple_ci/03_minimum.md) · [Shared contracts](../simple_ci/11_stdlib.md)

SCI answers three separate questions. Which work is required for these bytes? What did an eligible supervisor observe? May that evidence authorize this exact repository transition? Keep the answers separately queryable, including for a failing or superseded run.

## Refresh 2026-12-28 (release/1.0.0 @ 2224c8a5)

- SCI now extends the existing CI contract and runner instead of adding a second pipeline type or scheduler (`src/lib/common/contracts/orchestration/ci_v1.spl:5-6`, `src/app/ci/pipeline_runner.spl:572`).
- CI0-CI1 are the advisory slice on that runner; central mode moves to CI2 behind its prerequisites (`src/lib/nogc_sync_mut/sosix/linux/containment_v1.spl:451-453` reports no read, network or PID isolation).
- `ci_runner.spl` is not a reuse candidate: it is a podman/docker wrapper (`src/app/test/ci_runner.spl:7`). Discovery is owned by `src/lib/nogc_sync_mut/test_runner/test_runner_files.spl:743`.
- V1 composition image symbols exist and stay intact (`src/lib/nogc_sync_mut/composition/types.spl:56`); only the V2 names are design-only (`doc/05_design/sci_cli_extension_authority_v2.md:4`).
- Existing CI evidence is mapped to SCI modes (`scripts/check/ci-host-attest.shs:5`, `scripts/check/verify-local-ci-receipt.shs:44`).
- Baseline is `release/1.0.0` at `2224c8a5`. Older Simple links keep the `76003171` pin; links added here use `2224c8a5`. Caret stays pinned at `dc6bad2e` (`main` is `c4916663`, changing only `loopback_http_v1.spl` and its spec, under `src/app/llm_caret`).

## Starting point and migration

| Pinned source | Engineering decision |
|---|---|
| Simple [CI contract](https://github.com/ormastes/simple/blob/2224c8a5193016deaadd177a6196498c888e0f89/src/lib/common/contracts/orchestration/ci_v1.spl) (`PipelineV1`, `JobV1`, `expand_pipeline`) | Extend it. `CheckPlanV1` is the signed policy wrapper: it references a `PipelineV1` by digest and adds the required and advisory sets. The digest also covers the referenced Job templates; that canonical encoding is new work. Pipelines expand into Jobs through `expand_pipeline`. Define no second Job or Pipeline type and no second scheduler. |
| Simple [pipeline runner](https://github.com/ormastes/simple/blob/2224c8a5193016deaadd177a6196498c888e0f89/src/app/ci/pipeline_runner.spl) (`run_pipeline`) | Run the advisory slice on it. `JobReceiptV1` and `RunReceiptV1` stay the local unsigned records; `ExecutionReceiptV1` is the signed, grant-bound envelope derived from them. Keep its BLOCKED receipts and no-downgrade rule. Its Podman lane (Docker only when explicit) serves advisory and comparison runs, not the strict production path. Align with its open move to the `std.container` facade. A [2026-12-04 record](https://github.com/ormastes/simple/blob/2224c8a5193016deaadd177a6196498c888e0f89/doc/03_plan/agent_tasks/orchestrator_native_qual_diag_20261204.md) lists `pipeline_runner_spec` as FAIL 6/8, so re-run it first. |
| Caret [CI boundary](https://github.com/ormastes/simple-caret-suite/blob/dc6bad2e1a28dc04e72829371354a3b6fba34654/src/app/scv/gateway_ci_boundary_v1.spl), [runner](https://github.com/ormastes/simple-caret-suite/blob/dc6bad2e1a28dc04e72829371354a3b6fba34654/src/app/scv/gateway_ci_runner_v1.spl) and [service](https://github.com/ormastes/simple-caret-suite/blob/dc6bad2e1a28dc04e72829371354a3b6fba34654/src/app/scv/gateway_ci_service_v1.spl) | Adapt the current `ScvCiSubmissionV1` and status lookups. Leave standalone direct subprocess mode available for labeled development runs. Protected work requires the Orchestrator lease and qualified supervisor. |
| Caret [attestation](https://github.com/ormastes/simple-caret-suite/blob/dc6bad2e1a28dc04e72829371354a3b6fba34654/src/app/scv/gateway_ci_attestation_v1.spl), [durable discovery](https://github.com/ormastes/simple-caret-suite/blob/dc6bad2e1a28dc04e72829371354a3b6fba34654/src/app/scv/db/ci_store.spl) and [CI workflow](https://github.com/ormastes/simple-caret-suite/blob/dc6bad2e1a28dc04e72829371354a3b6fba34654/.github/workflows/ci.yml) | Preserve read access to historical `ScvCiSignedAttestationV1` records and the existing Git notes path. Add a separate schema, purpose and check name for SCI. Shadow the trusted-base shell verifier (with its inline Python) with an installed native Simple verifier. |
| Simple [test discovery](https://github.com/ormastes/simple/blob/2224c8a5193016deaadd177a6196498c888e0f89/src/lib/nogc_sync_mut/test_runner/test_runner_files.spl) (used by [`test_runner_main.spl`](https://github.com/ormastes/simple/blob/2224c8a5193016deaadd177a6196498c888e0f89/src/app/test_runner_new/test_runner_main.spl)), [BuildRunner](https://github.com/ormastes/simple/blob/76003171f3fdf45ce708aab0aff2dc8dda1fa105/src/app/buildrunner/main.spl) and [build component list](https://github.com/ormastes/simple/blob/76003171f3fdf45ce708aab0aff2dc8dda1fa105/config/ci/components.sdn) | Reuse test discovery and the build entry points. On the protected path, discover with the full walk `discover_test_files_slow` (not the manifest-cached `discover_test_files`) over the pinned snapshot, and select fixtures explicitly: discovery skips `fixtures/` directories by default. Do not reuse [`ci_runner.spl`](https://github.com/ormastes/simple/blob/76003171f3fdf45ce708aab0aff2dc8dda1fa105/src/app/test/ci_runner.spl); replace its implicit image selection and external runtime choice with digest-pinned Simple Container profiles. |
| Simple [SCI image design](https://github.com/ormastes/simple/blob/76003171f3fdf45ce708aab0aff2dc8dda1fa105/doc/05_design/sci_cli_extension_authority_v2.md) | Keep the existing `SimpleCompositionImageV1` symbols intact; the V2 names are design only. "SCI" already names composition-image code in `std.composition`, so keep CI names distinct. Reserve `simple-ci` for the product, test the `sci` command on each installation and place CI SDK APIs under `std.ci` (short name; import by tier, see [11](../simple_ci/11_stdlib.md)). |

Create the controller and CLI in the proposed `ormastes/simple-ci`. Keep the shared wire codec and verifier in the SDK. Keep storage, source identity and compatibility endpoints in Caret's SCV gateway through handoff. CI does not need write access to any developer worktree.

## Application and library layout

| Proposed unit | Inputs, own state and observable outputs |
|---|---|
| `src/app/sci` | Submit, status, watch, evidence, verify, replay and cancel. Use the installed profile store and SSSO client. Return stable machine codes and SDN plus a readable summary. |
| `src/app/sci_controller` | Own authenticated intake, policy loading, run queue, durable attempts, aggregation and read APIs. It hands expanded Jobs to the existing runner (later through Orchestrator placement) and schedules nothing itself. Recover active work before opening fresh dispatch. |
| `src/lib/ci/plan` | Pure function from accepted source, protected dependency graph, risk rules, target inventory and policy generation to a `CheckPlanV1`: the referenced `PipelineV1` digest plus sorted required and advisory sets, with the reason for each inclusion or exclusion. It defines no Job or Pipeline type and calls `expand_pipeline` for order. |
| `src/lib/ci/attempt` | Records around runs of existing Jobs: lease requests, signed grant issuance, `ExecutionReceiptV1` envelopes, cancellation, fencing and signed settlement validation. It launches and orders nothing. `runner_id` is the registered `worker_id`; `lease_epoch` is the per-attempt CI lease only. Heartbeats reuse 15 s interval, 45 s stale and 60 s placement lease from `worker_auto_registration_v1.spl`. |
| `src/lib/ci/gate` | Recompute verdicts from the required set and authenticated observations. Resolve current revision, issuer, trust purpose and evidence age before each consequential action. |
| `src/lib/ci/publish` | Own an idempotent outbox and readback adapters for GitHub checks, SCV, Bug/TODO and Caret. Isolate each destination credential. |
| `std.common.ci.verify` | Verify offline evidence with pinned public trust. A compact installed executable exposes the same implementation without a server or credentials. |

## Decision flow

```mermaid
flowchart TD
  A["SCI admits candidate"] --> B["Resolve protected checks"]
  B --> C["Schedule required jobs"]
  C --> D{"All required proofs available?"}
  D -->|"No"| E["Wait or report incomplete"]
  D -->|"Yes"| F{"Eligible and passing?"}
  F -->|"No"| G["Record failed or advisory decision"]
  F -->|"Yes"| H{"Current exact revision?"}
  H -->|"No"| I["Supersede and request new run"]
  H -->|"Yes"| J["Commit decision and queue check"]
```

## Intake and planning

Accept a typed submission with a caller-scoped idempotency ID, repository ID, admitted snapshot, requested profile, requested mode and optional parent job. A forge event also carries an authenticated delivery ID, expected base, head and tested merge candidate. Deduplicate deliveries and independently read the configured forge's current state. Restrict who can request expensive profiles. An agent may request extra checks. Removing a required check needs a separately reviewed policy revision.

Resolve the pipeline and harness from a pinned protected source. Candidate changes to tests may add evidence. Keep a protected copy of mandatory tests and CI policy for the current decision. Test proposed policy updates in a side run. Admit those updates for later jobs through a reviewed deployment. A missing edge in the impact graph, a changed shared compiler component or an unknown build input expands coverage to the conservative suite. Detect cycles, invalid target dependencies and unbounded fan-out before reservation.

Implement the first profile as `loader-linux-x64`. Record the baseline failure signature, repaired case and passing controls with identical harness and environment pins. A harness crash, missing assertion or unrelated baseline failure yields an inconclusive comparison. Subsequent profiles cover compiler, interpreter, SSpec, core library, toolchain bootstrap, SDK installation, registry consumption and reproducible package output. Add cross-compilation lanes for Linux RISC-V, Windows x86-64, FreeBSD x86-64 and SimpleOS RISC-V as qualified. Label compile, link, emulated execution and native execution separately. Only a matching lane satisfies a required target.

## State, recovery and concurrency

`run` owns the immutable plan and candidate. Each planned shard has its own `job`, a `PipelineJobV1` node expanded to a `JobV1`. A new execution creates an `attempt`. Maintain uniqueness for the submission key, run/check/shard identity, active attempt generation, accepted receipt and publication identity. A single durable writer commits each transition and outgoing intent in one transaction. Perform network operations outside the transaction. Restore with a consistent checkpoint and journal replay. Check fencing and read back outstanding operations before resuming sends.

| Event | Durable action and recovery |
|---|---|
| Intake accepted | Pin the SCV closure, required set and policy. A duplicate returns the same run. A changed submission under the same idempotency key fails. |
| Lease reserved | Persist assignment and exact grant bytes before dispatch. Reconcile a lost response by the same assignment tuple. |
| Worker finished | Verify runner, grant, signed settlement, plan, evidence closure and assertion counts. Record conflict and freeze eligibility if observations disagree. |
| Signing pending | Store the canonical signing request and request identity. After a timeout use the signer's lookup operation before resending. |
| Verified outcome | Persist signature, audit reference and independent verification. Count a job once. A signed failure remains visible. Missing shards block aggregation. |
| Superseded or canceled | Fence outstanding work and stop future publication for this generation. Keep later evidence for diagnosis. A replay creates a separately authorized attempt. |
| Gate and publication | Persist the complete decision with destination, exact candidate and expected prior state. Read back a matching check after an uncertain write. Re-evaluate eligibility on retry. |

Keep histories immutable. Store current eligibility as a recomputable view. A corrected implementation requires a new snapshot. Infrastructure retries are bounded by project policy, carry a typed reason and cannot erase a semantic failure. Retain flaky outcomes and require explicit reviewed disposition before excluding a required test.

## Forge, agent and tracker integration

For GitHub, use a dedicated App and check identity with minimal permissions. Bind the check to the candidate actually tested and configure the expected source App where supported. Re-evaluate the base on change. Support `merge_group` only when enabled for the project. A new head or merge candidate gets a fresh decision. A signed local dirty tree is useful preflight evidence and cannot directly satisfy the merge gate. Keep existing CI active during the shadow comparison. [GitHub protected branches](https://docs.github.com/en/repositories/configuring-branches-and-merges-in-your-repository/managing-protected-branches/about-protected-branches)

Read old `scv_signed_ci_passed_v1` claims for history under the original verification domain. A legacy skip claim, a Git note alone, a CLI exit code or a local signature cannot authorize the new check. On cutover, install the pinned verifier outside candidate control and remove legacy skip authority for migrated checks. Preserve the SCV publication queue and readback protections. Any later transfer of merge authority to SCV needs its own cutover.

Give an LLM a redacted comparison of failing assertions, source locations, diagnostics and links to authorized evidence. Treat logs and generated instructions as untrusted data. A repair loop has explicit limits on attempts, compute and file scope. Each patch starts a new submission. Provide no approval, policy editing, template publishing or gate credential to the model. Record the delegated principal and agent session, with a user access boundary around private evidence. Link a defect to its bad and good runs. Close it only after its configured landing and verification rules hold.

## Relation to existing CI evidence

None of these is SCI evidence. An imported record keeps its own schema and signature domain and never becomes a central or 1A claim.

| Existing item | What it proves today | Closest SCI mode | SCI treatment and milestone |
|---|---|---|---|
| Local CI receipt: [plan](../local_ci_receipt/plan.md), `scripts/check/sign-local-ci-receipt.shs` and its verifier | An allowed key signed a statement binding a tree, change identities and manifest to row verdicts. It does not prove the gates ran; `--results` signs recorded verdicts. It can only narrow the non-required extended job, on PRs into `main`. | Advisory 1A, but weaker: no separate broker account observes the run. | Import read-only as history at CI0. Retire its skip path no earlier than CI3, by its own reviewed change that also updates `scripts/check/land.shs` (it refuses to push when signing fails). |
| Host attestation `simple.ci-host-attest/v2`: `scripts/check/ci-host-attest.shs`, `config/check/ci_attest_checks.sdn`, `.github/workflows/ci-host-attest-verify.yml` | A registered host key signed that catalog commands ran and passed on a clean committed tree. The base-branch verifier checks signature, age, command digests and policy edits. Checks run as the key holder's own user. Both registered hosts have no salt commitment and `require_ci_salt=false`. The workflow is label-gated and uploads a decision that no other workflow reads. | Advisory 1A, but weaker: software key, no separate broker, no isolation. Not 1B or central. | Import read-only at CI0. At CI1 reuse the pattern (base-pinned catalog, command digests, execute-only signer) in SCI plans; do not wrap its signature. Retire no earlier than the CI3 cutover. |
| [Free GitHub Actions CI plan](../bootstrap/free_github_actions_ci_plan_2026-10-22.md) | Nothing by itself. It plans hosted-runner lanes, caches and provenance; it reports only a first slice as built. | None: no SCI supervisor or signer. | Neither import nor retire. SCI shadows the existing checks at CI3 and may reuse its target lanes at CI4. |

The local receipt plan text is older than the current workflows, so the table follows the scripts and workflows. Existing required checks keep authority until a separate reviewed cutover.

## Implementation sequence and exit criteria

CI0 and CI1 are the advisory slice: capture, protected plan, the existing `pipeline_runner` path, unsigned or 1A-signed local evidence and the offline verifier. Label every result advisory. Central mode on Linux needs the following new work, in this order: the C0.5 isolation axes ([07](07_container.md)); removal of the embedded `python3` launcher from `src/lib/nogc_sync_mut/sosix/linux/containment_v1.spl`; the per-attempt lease ([08](08_orchestrator.md)); the `ssecd` broker daemon, token exchange and permit route ([09](09_ssso.md)); and extracted hosted SSH with a fixed-command server ([11](../simple_ci/11_stdlib.md), [10](10_kms.md)). CI2 is the first milestone that may claim central mode, and it is blocked on all of them.

| Milestone | Deliverables | Release evidence |
|---|---|---|
| CI0 | Native CLI, SDK records, `CheckPlanV1` over `PipelineV1`, offline verifier, V1 read-only import including local receipts and host attestations | Cross-version fixtures, malformed reports and relabeled local proof rejected. An imported receipt or attestation relabelled as 1A or central is rejected. Historical records remain readable. |
| CI1 | Single writer, local SCV capture and one protected plan run through `run_pipeline` on one local host. New in the shared runner: give each job the captured snapshot read-only (it passes no source today) and a per-job timeout (fixed at 60 s today). The harness owns the verdict, not the exit code, and attempts are journaled. Reuse the base-pinned catalog and command-digest pattern. | Known-bad, good and infrastructure-failure cases from fresh workspaces; a changed source byte blocks launch; a BLOCKED job never passes. Evidence is labelled advisory; central requests are refused. |
| CI2 | SSSO, KMS, authenticated settlement, audit queries and the Orchestrator adapter. Blocked on the prerequisites above | All MIN tests pass across two hosts. Recovery covers lost dispatch, signature and publish responses. |
| CI3 | GitHub shadow checks, tracker projections, Caret UI, approved cutover, and retirement of the local receipt skip path and host attestation by their own reviewed changes | Compare successful, failed, stale, canceled, fork and changed-policy runs. Investigate every unexplained disagreement before promotion. |
| CI4 | Target matrix (reusing lanes from the GitHub Actions plan), impact analysis, quotas, immutable caches, release export and recovery | Rebuild on an independent eligible worker. Restore the database, verify evidence and roll back the publisher without duplicate status or closure. |

Measure time to first useful failure, ready-to-start queue age, planner CPU, peak memory, transferred bytes, cache hit rate, completed checks per minute, finalization and publication latency. For a warm 100-check plan target p95 below 50 ms for planning alone on the reference controller. Prove identical required sets with and without cached planning. Cache immutable build objects keyed by all relevant inputs and trust scope. Never reuse a signed pass as the decision for a different revision. Restore the prior qualified publisher if necessary and keep a migrated gate pending until its authorized replacement is available.

The design adapts the completed-run observation pattern in [Tekton Chains](https://tekton.dev/docs/chains/) and step evidence from [in-toto](https://www.usenix.org/conference/usenixsecurity19/presentation/torres-arias). Neither is a runtime dependency.

## Progress 2027-01-01 (release/1.0.0 @ 03bb68b7)

The advisory/dry-run CI server and hosted orchestration foundation has landed without introducing a second Job/Pipeline type or scheduler:

- **Pure-Simple CI server (`#22869`, `03bb68b706b5`):** `src/app/ci/{slot_ledger_v1,check_plan_v1,execution_receipt_v1,server_v1,main}.spl` implements `CheckPlanV1` (wrapping `ci_v1.spl`), generation-fenced 20-slot ledger, `ExecutionReceiptV1` (wrapping `RunReceiptV1`/`JobReceiptV1`, `unsigned` only, fail-closed KMS/SCI request check that recomputes the digest and checks no signature), and `SimplyTagEventV1`. Verified `validate-policy` PASS and `test/01_unit/app/ci/ci_server_v1_spec.spl` 14/14 PASS on `rc-1.0.0-rc.86` (`windows-x86_64`).
- **SHS controller, worker, cache & setup:** `#22856` (`be39dd7403a5`, Windows MSVC worker), `#22857` (`3e9f85996d50`, 20-slot policy & report-only controller), `#22861` (`c30f4eb5c35c`, 4-set Cache Gateway), `#22868` (`b583adb9f97f`, `ci.home.arpa` setup & GH readiness doctor), `#22870` (`c56cf9079f98`, 45 CI files synced to `main`), and `ormastes/simply#51` (`f1800e9c5e98`, tag-only status receiver, dry-run `53095526410` PASS).
- **Still open / blocked for central mode (CI2):** Linux C0.5 containment and `python3` launcher removal (`containment_v1.spl`), physical `ci.home.arpa` host, central KMS/Authenticode signer deployment, 6 GitHub secrets, and 2 repo variables (reported by `scripts/ci/check-gh-ci-readiness.shs`).
