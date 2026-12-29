# Simply catalog, proof and distribution update

**Proposed change set · 28 December 2026**  
[Report index](00_report.md) · [Ownership](01_repositories.md) · [Shared contracts](11_stdlib.md)

## Refresh 2026-12-28 (release/1.0.0 @ 2224c8a5)

- Chosen Simple baseline is release `2224c8a5`; chosen Caret baseline is `main` `c4916663` (2 ahead of `dc6bad2e`; only `loopback_http_v1.spl` and its spec changed). These are plan baselines, not Simply proof pins.
- Simply `main` (`c14d8729`, one commit past `5f289432`) changed only `data/project_observations.sdn` and `docs/**` (`gh api .../compare`, 2026-12-28). In observations only SHAs and check times differ. S0 and S1 proposals are unaffected.
- The S0 "before" rows still match live `data/projects.sdn:2` and `:24`.
- The added capability IDs are a mapping, not proof (`data/registry.sdn:16,23,29` stay `unproven`).
- `simple_registry` is a development scaffold, not a governance scaffold (`README.md:11` at `a946bd22`).
- Owner decision, 2026-12-29: the `simple` row keeps tracking `main` (observed `78d25402` in `data/project_observations.sdn`). New work lands on release/1.0.0, so it shows in the catalog only after promotion to `main`.

Use Simply to show which CI components exist, where to get them and what has passed on each platform. The authenticated SCI audit service remains the place to inspect individual host and key identities. Publish only a sanitized, independently verifiable summary to the public catalog.

## Baseline and constraints

The inspected Simply revision is [5f289432](https://github.com/ormastes/simply/tree/5f2894323aaf72bb14285ea9d5d01cb91407bf13). Its [README](https://github.com/ormastes/simply/blob/5f2894323aaf72bb14285ea9d5d01cb91407bf13/README.md) requires URL-only siblings. The [project catalog](https://github.com/ormastes/simply/blob/5f2894323aaf72bb14285ea9d5d01cb91407bf13/data/projects.sdn) maps Caret to I08 and I30. The [capability registry](https://github.com/ormastes/simply/blob/5f2894323aaf72bb14285ea9d5d01cb91407bf13/data/registry.sdn) lists I09, I16 and I22 as unproven and [test mappings](https://github.com/ormastes/simply/blob/5f2894323aaf72bb14285ea9d5d01cb91407bf13/data/tests.sdn) contain planned suites for those rows. The [delivery ledger](https://github.com/ormastes/simply/blob/5f2894323aaf72bb14285ea9d5d01cb91407bf13/data/software_delivery_plan.sdn) already tracks SCM, CI/CD, identity, containers and orchestration. Extend these records and add one implementation work package.

Preserve two distinct release references. [Project compatibility](https://github.com/ormastes/simply/blob/5f2894323aaf72bb14285ea9d5d01cb91407bf13/data/simple_release.sdn) pins `rc-1.0.0-rc.84` and `b0e47dbd…`. The [download manifest](https://github.com/ormastes/simply/blob/5f2894323aaf72bb14285ea9d5d01cb91407bf13/data/downloads_manifest.sdn) has its own `sdk-1.0.0-rc.1` and `326a168f…` at the inspected revision. A project proof must use the active compatibility pin. Any SDK refresh gets an explicit migration and new proofs. The [tool inventory](https://github.com/ormastes/simply/blob/5f2894323aaf72bb14285ea9d5d01cb91407bf13/data/tools.sdn) captures source declarations, including `simple container` for packaging. Check command ownership before advertising runtime functionality.

## Patch order

### S0 · Existing project rows

Propose this exact replacement for the two affected rows of `data/projects.sdn` once their owners approve the mapping. Preserve unrelated rows and existing group assignments.

```text
simple|https://github.com/ormastes/simple|main|I01,I02,I03,I04,I06,I07,I08,I09,I16,I22,A10
simple-caret-suite|https://github.com/ormastes/simple-caret-suite|main|I08,I09,I22,I30
```

The capability column records scope only. Adding I09, I16 or I22 to `simple`, or I09 or I22 to Caret, proves nothing. Those capabilities stay `unproven` in `data/registry.sdn` (a generated status), and their suites stay `planned` in `data/tests.sdn`, until S2 evidence exists. The same applies to the IDs in the S1 rows.

Add a scoped work package to `data/software_delivery_plan.sdn`. Verify all kind references and the current grade grammar against the pinned schema before admitting the row. The initial state covers planning only.

```text
SCI-SIGN|work-package|scm,ci-cd,identity,container-runtime,container-orchestration,test-runner|Verified local CI execution and signing|planned|1|P0|simple / simple-caret-suite|Reproduce one failing and passing job with independent host and signer evidence.|https://github.com/ormastes/simple-caret-suite
```

### S1 · New product discovery

Treat the following as a proposed file delta. For each handoff, verify the actual repo ID, visibility, branch and name before inserting a row. Add the corresponding group and observation in the same commit. A missing observation currently fails the project renderer. Use `-` for a product with no documented in-tree path. Preserve the ownership history in project documentation.

| Proposed project ID | Branch and owner | Capabilities | Group | Admission event |
|---|---|---|---|---|
| `simple-ci` | `ormastes/simple-ci@main` | I07,I09,I17 | developer-tools | CLI, controller, verification contract and first reviewed source available |
| `simple-security` | `ormastes/simple-security@main` | I16 | systems-hardware | Separately packaged SSSO/KMS app ownership recorded |
| `simple-container` | `ormastes/simple-container@main` | I22 | systems-hardware | Standalone tool cutover and runtime capability matrix |
| `simple-scv` | `ormastes/simple-scv@main` | I09,I14 | developer-tools | Caret member handoff and installed SDK consumer |
| `simple-orchestrator` | `ormastes/simple-orchestrator@main` | I21,I22 | systems-hardware | Caret member handoff and two-host proof |

Keep TPM, shared signing and transport API documentation beneath the Simple project. Map TPM tests to I04, I13 and I16 only at their demonstrated scope. Distinguish the SCV client in the SDK, the SCV product and the hosted endpoint in navigation. Associate the new projects with the delivery ledger after cutover and review obsolete ownership links. [Groups](https://github.com/ormastes/simply/blob/5f2894323aaf72bb14285ea9d5d01cb91407bf13/data/project_groups.sdn) · [Observations](https://github.com/ormastes/simply/blob/5f2894323aaf72bb14285ea9d5d01cb91407bf13/data/project_observations.sdn)

### S2 · Proof and scores

1. Build each product in an isolated clean checkout against the pinned installed SDK. Collect the Git revision, binary and version digests, explicit SSpec list, test output digest, exit and review result, checked time and expiry. Run the intentionally failing case outside the positive sample. Use the existing [collector](https://github.com/ormastes/simply/blob/5f2894323aaf72bb14285ea9d5d01cb91407bf13/scripts/collect_project_proof.sh) and [project-proof-v1 verifier](https://github.com/ormastes/simply/blob/5f2894323aaf72bb14285ea9d5d01cb91407bf13/scripts/project_proof.sh) as compatibility fixtures.
2. Emit a new companion `data/ci_proofs/<project>/<run>.sdn` only after qualified SCI verification. Bind project ID, exact tested revision and tree, profile, SDK/policy digest, target, UTC evidence validity, sanitized assertion counts, public signer identity, signed public summary and a digest of the private evidence. Keep raw logs, runner addresses, enrollment details, staff IDs and KMS paths in the private ledger. Serialize the public summary separately and sign it under a dedicated disclosure policy. Redacting a signed private payload invalidates its original signature.
3. Implement a compiled Simple importer and validator that verifies the public signature against a reviewed public trust bundle and matches project, SDK, policy, target and freshness. Maintain the original per-project receipt. Show distinct states for observed revision, test proof, signed CI, downloadable package and registry admission. A revoked signer, withdrawn release, stale report or changed policy removes current eligibility and preserves history.
4. Map real tests only when the execution payload contains matching paths and qualified results. Extend `data/tests.sdn` and the generator together for repository-scoped evidence, using a verified normalizer for external repos. Keep any documented `repo:` forms compatible. Bind source repository plus commit so identical fixture paths cannot collide. Keep missing, skipped and wrong-host results out of pass counts.
5. Recompute the existing feature, usability and performance gates from their proper suites. A single CI task exercises a subset of each broad capability. Retain the other completion criteria. Never transcribe percentages into generated fields. [Scoring rules](https://github.com/ormastes/simply/blob/5f2894323aaf72bb14285ea9d5d01cb91407bf13/doc/plan/completion_criteria.md) · [Generator](https://github.com/ormastes/simply/blob/5f2894323aaf72bb14285ea9d5d01cb91407bf13/scripts/update_site.sh)

| Capability | Unit evidence | System evidence | Performance evidence |
|---|---|---|---|
| I09 | Snapshot, grant and receipt equality | Dirty capture through verified gate and replay | Submit-to-feedback percentiles and missed checks |
| I16 | Policy, key purpose, expiry, revocation | Restricted SSH, separate key custody, spoof rejection | Signing and durable audit latency under load |
| I22 | Quotas, lease and mount validation | Two-host run, descendant cleanup, isolation and recovery | Cold/warm launch, charged memory, teardown and residue |

### S3 · Downloads, SPM and site verification

The current [split package format](https://github.com/ormastes/simply/blob/5f2894323aaf72bb14285ea9d5d01cb91407bf13/data/split_packages.sdn) requires a working source install, a project-specific command and a pending admission row. Its renderer assumes one installation name per project. Add a versioned child package table for `simple-ssso` and `simple-kms` under `simple-security`, with independent package IDs, artifacts, admission state, support labels and receipts. Extend validation and rendering before enabling these records. Retain the original parser for existing rows. For the single-package repos, add split rows only after the documented clean install succeeds. Verify command aliases against real installed entry points. Ship server tools without live authority state.

The inspected [registry README](https://github.com/ormastes/simple_registry/blob/a946bd22d0c46763ec6c2882ee59487d99cc62c2/README.md) says it is a development scaffold, not a deployed registry: no authenticated index, signing root, public install endpoint or publication service is enabled yet. It does define admission records and namespace review. Track namespace review, signed metadata availability, downloadable archive, source installation, binary installation and installed proof independently. Include the target and ABI, content digest, version, source pin, runtime provider and withdrawal reason on download cards. A release candidate points at immutable tested bytes. Re-download and verify it before changing discovery pointers.

**Pure Simple migration.** Implement catalog parsing, proof checking, rendering and drift tests in a compiled Simple maintenance command. Run the current shell tools as a migration comparison in a disposable checkout. Compare normalized rows, status and links across every existing project before switching the workflow to the Simple executable. Carry forward the nested checkout guard and clean-tree checks. Use the existing GitHub Pages publishing channel.

| Acceptance test | Required result |
|---|---|
| SIM-01 | Existing rows render with identical status. A duplicate group, absent observation, unsupported capability ID or nested checkout is rejected. |
| SIM-02 | A forged public summary, expired receipt, advisory result or wrong release pin cannot create a verified badge. |
| SIM-03 | An installed SSSO package cannot mark KMS installed. A Git source success cannot claim a qualified binary. |
| SIM-04 | An offline render resolves every local route and verifies evidence with pinned public data. Snapshot tests cover compact mobile and desktop tables. |
| SIM-05 | Revert to the prior site generation and artifact index, retain evidence and preserve current revocation and withdrawal overlays. |
