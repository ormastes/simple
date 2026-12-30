# Repository creation and ownership

**Engineering plan · 28 December 2026**  
[Report index](00_report.md) · [Simply rollout](02_simply.md) · [Minimum implementation](03_minimum.md)

## Refresh 2026-12-28 (release/1.0.0 @ 2224c8a5)

- Chosen baselines: Simple release `2224c8a5` (no cited path changed since `76003171`, per `git diff`) and Caret `main` `c4916663` (only `src/app/llm_caret/loopback_http_v1.spl` and its spec changed since `dc6bad2e`). Links keep the observed revisions.
- The five proposed repositories are now "create": `gh repo list ormastes` on 2026-12-28 showed none of them. Re-query at creation time.
- R0 no longer implies that the CI records, the receipt verifier or the TPM library exist: `git ls-tree 2224c8a5` has no `src/lib/common/contracts/ci`, `src/lib/common/ci` or `src/lib/common/security/tpm2`. They are new work.
- R1 seeding now waits for the record codec and verifier to be merged on release/1.0.0 (SDK0 and golden fixtures; SDK1 completes in the first R1 PR, see [11_stdlib.md](11_stdlib.md)).
- No command named `sci` was found, but `.sci` and `sci_*` are in use (`src/app/configc/main.spl:5`, `src/lib/nogc_sync_mut/composition/__init__.spl:5`).

Start with one service repository for SCI and one for the SSSO and KMS products. Keep their deployment identities distinct. Add the TPM module to the Simple standard library. Use the current Caret owners to integrate SCV and Orchestrator with SCI, then extract their products when independent builds are ready. This order lets CI reach the first signed run without a simultaneous migration of the developer platform.

## Confirmed starting points

| Pinned source | Impact on implementation |
|---|---|
| Simple `release/1.0.0` at `76003171` · [ownership map](https://github.com/ormastes/simple/blob/76003171f3fdf45ce708aab0aff2dc8dda1fa105/doc/03_plan/infra/ecosystem_presentation/repository_ownership.md) and [freeze records](https://github.com/ormastes/simple/blob/76003171f3fdf45ce708aab0aff2dc8dda1fa105/config/check/frozen_migrated_sources.sdn) | The release has frozen `src/app/scv` and `src/app/orchestrator`. Product fixes start in Caret. Compiler-side SCV and SDK integration stay in Simple. |
| Caret Suite `main` at `dc6bad2e` · [package members](https://github.com/ormastes/simple-caret-suite/blob/dc6bad2e1a28dc04e72829371354a3b6fba34654/package.sdn) and [application layout](https://github.com/ormastes/simple-caret-suite/blob/dc6bad2e1a28dc04e72829371354a3b6fba34654/README.md) | `simple-scv` and `simple-orchestrator` already exist as member identities. Preserve their package history and consumers. Separate repositories require an explicit handoff of these IDs. |
| Caret · [SCV CI boundary](https://github.com/ormastes/simple-caret-suite/blob/dc6bad2e1a28dc04e72829371354a3b6fba34654/src/app/scv/gateway_ci_boundary_v1.spl), [signer](https://github.com/ormastes/simple-caret-suite/blob/dc6bad2e1a28dc04e72829371354a3b6fba34654/src/app/scv/gateway_ci_attestation_v1.spl) and [workflow](https://github.com/ormastes/simple-caret-suite/blob/dc6bad2e1a28dc04e72829371354a3b6fba34654/.github/workflows/ci.yml) | Reuse the existing submission and status API. Extract cross-product verification logic behind a versioned SDK API. Preserve the V1 reader for historical records. |
| Simple · [composition-image extension authority](https://github.com/ormastes/simple/blob/76003171f3fdf45ce708aab0aff2dc8dda1fa105/doc/05_design/sci_cli_extension_authority_v2.md), [SSO authority](https://github.com/ormastes/simple/blob/76003171f3fdf45ce708aab0aff2dc8dda1fa105/src/app/ssod/main.spl), [broker](https://github.com/ormastes/simple/blob/76003171f3fdf45ce708aab0aff2dc8dda1fa105/src/app/ssecd/main.spl) and [runtime](https://github.com/ormastes/simple/blob/76003171f3fdf45ce708aab0aff2dc8dda1fa105/src/lib/nogc_sync_mut/container/pure_runtime_v1.spl) | Keep `simple-ci` as the package name, `sci` as the proposed standalone binary and `ci` as the SDK module segment. No in-tree `sci` command was found at `2224c8a5`; an install-time collision check remains. Record the overlap: `.sci` is the composition-image file extension, `sci_*` is a symbol prefix, and the linked design is titled "SCI CLI extension authority". Preserve Simple Composition Image symbols and image extensions. Retain `ssod` and `ssecd` entry points. |

These are inspections of selected paths. Refresh the merge bases before any extraction. Record both the observed and chosen revisions if a branch advances. The chosen baselines are Simple release/1.0.0 `2224c8a5` and Caret `main` `c4916663`. Published package names, availability and administrative ownership require a release check at creation time.

## Destination map

All new names in this table are proposals under `ormastes`. Each daemon gets a dedicated account, storage root and deployment credential.

| Delivery order | Repository | App, library and package responsibility | Transition rule |
|---|---|---|---|
| R0 | `simple`, existing | Common types, strict SDN, crypto interfaces, CI records, codec and task/receipt verifier (all **new**), a **new** shared SSH library extracted from `src/os/apps/ssh_client` (`src/os` is frozen for `simple-os`; changes to its callers go there), **new** optional TPM library and platform providers, SCV local client (in frozen `src/app/scv`; fixes go to Caret), BuildRunner, SSpec, container primitives and Orchestrator contracts | Add modules through normal SDK profiles and release qualification. Keep bootstrap usable offline. |
| R1 | `simple-ci`, create | `sci` CLI, controller, gate and evidence services, collector integration, pipeline planning, result APIs, GitHub/SCV/DevHub adapters. Proposed package `@ormastes/simple-ci` | Seed only after the R0 codec and verifier are merged in `simple` with SDK0 and golden fixtures green. The first R1 PR completes SDK1 cross-binary agreement. Seed with a consumer of that pinned SDK. Leave SCV storage under SCV ownership. |
| R1 | `simple-security`, create | SSSO, KMS signing service, deployment manifests and admin tools. Two products, `simple-ssso` and `simple-kms`, plus separately installable broker where needed | Seed only after the same R0 gate. Start with the new KMS service. Integrate existing `ssod` and `ssecd` at their current owners until SDK compatibility passes. Move app composition only, in distinct reviewed changes. |
| R2 | `simple-container`, create (proposed) | Optional standalone image, rootfs, lifecycle, qualification and inspection CLI. Shared SOSIX/runtime stays in the SDK | First qualify the SDK runtime via SCI. Create the standalone tool repo after verifying independent package and command ownership. Preserve the existing packaging command. |
| R3 | `simple-scv` and `simple-orchestrator`, create (proposed) | Hosted gateway, review and publication service in the former. Fleet controller and worker apps in the latter | Seed from Caret's active sources and associated tests. Maintain Caret routing until a pinned external consumer passes. |
| All | `simple-caret-suite`, `simply` and `simple_registry`, existing | Developer frontend, discovery and admission respectively | Pin qualified versions. A catalog row is a discovery event. Package admission requires independent evidence. |

A shared security source repository reduces API drift. Protect KMS handler, policy and release paths with a security review owner, independent deployment controls and a KMS-specific release workflow. A future administrative split can move that package without changing its protocol or trust identity.

### New SDK work in R0

| New work in `simple` | Acceptance | Blocks |
|---|---|---|
| CI records and codec (`src/lib/common/contracts/ci`), validation and public task/receipt verifier (`src/lib/common/ci`) | Before R1: merged by PR, SDK0 and in-repo golden fixtures green. SDK1 in [11_stdlib.md](11_stdlib.md) completes when the R1 CLI and controller agree byte for byte | R1 seeding of `simple-ci` and `simple-security` |
| Optional TPM library and providers (`src/lib/common/security/tpm2`) | SDK3 in [11_stdlib.md](11_stdlib.md) | 1B `local-tpm` ([03_minimum.md](03_minimum.md)) and any policy that requires TPM quote proof ([06 gates](../simple_ci_components/06_tpm_stdlib.md)). Not central mode without TPM policy |

Related CI evidence already exists and is not this verifier: `scripts/check/verify-ci-host-attest.shs` and `scripts/check/verify-local-ci-receipt.shs`.

## Dependency direction

```mermaid
flowchart TD
  SDK["Simple SDK and optional stdlib modules"]
  SDK --> CI["Simple CI"]
  SDK --> SEC["SSSO and KMS packages"]
  SDK --> SCV["SCV service"]
  SDK --> ORC["Orchestrator"]
  SDK --> CT["Container tooling"]
  SCV -->|"intake and landed revision"| CI
  CI -->|"task contract"| ORC
  ORC -->|"run and collect"| CT
  CI -->|"identity and result signing"| SEC
```

SDK edges are compile-time dependencies. Labeled edges use versioned service contracts. Keep service sources out of compiler bootstrap and out of the Simply checkout. Once the needed modules are merged on release/1.0.0, a candidate SDK can be staged by digest to qualify all consumers before publication.

## R0 and R1 creation procedure

1. **Resolve ownership.** No repository with these five names was seen on 2026-12-28. Query repository names and registry namespace records again at creation time, including private and archived destinations visible to the owner. Record owner ID, source tree, active PRs, target visibility, maintainer, security reviewers, license, release lane and SDK baseline. If a matching project has appeared, stop creation and decide whether to reconcile it through an adoption PR. Resolve unrelated naming collisions before publishing links.
2. **Establish the SDK input.** For R1, first land the R0 record codec and verifier on release/1.0.0 by PR with SDK0 and golden fixtures green. Then cut a candidate SDK manifest containing generated module exports, compiler and runner digests, version, target, ABI and build phase. Verify native build, test and container capability from a clean consumer checkout. Support a previous pinned SDK during migration. A bootstrap-only package cannot satisfy the service build.
3. **Seed each repository.** Stage privately until publication is intended. Include `package.sdn`, `src/app/`, `src/lib/` for private modules, `test/01_unit`, `test/02_integration`, `test/03_system`, `test/fixtures`, public `config/` examples, a release manifest, `doc/` and local bug/TODO databases. Add license, notices, review ownership and security reporting route. Exclude working data, keys, trust roots, SSH sockets and live credentials.
4. **Build the first PR.** Add one functioning command and failing and passing SSpec fixtures. CI resolves the pinned SDK and invokes a compiled Simple entry point. Workflow YAML may declare provider events and launch the binary. Keep decisions, filesystem work, protocol parsing and assertions in Simple. Use minimal permissions on proposals. Separate publication from PR execution.
5. **Protect and publish in order.** Require review for policy, key use, signer transport and workflow changes. Verify a clean checkout, package from a tag, stage the sealed archive, install on another host, run an external consumer, and verify provenance. Update discovery when a URL exists and expose install commands only for tested routes. Keep registry submission and authentication-root rollout independent. [Registry status](https://github.com/ormastes/simple_registry/blob/a946bd22d0c46763ec6c2882ee59487d99cc62c2/README.md)
6. **Create a promotion record.** Store repository ID, exact commit, package and SDK IDs, dependency lock digest, ABI, release asset SHA-256, successful and deliberately failing run IDs, policy digest, signer, receipt locations and rollback generation. The same record drives consumer pins and Simply evidence.

## R2 and R3 transfer procedure

Export a path history from a disposable checkout of the active owner. Include fixtures, license notices, migrations, CLI dispatcher, data formats and product-specific tests. Map donor paths and commits to destination paths and commits. Reconcile the last donor delta and account for in-flight work. Publish a destination build and route a shadow consumer to it. Test compatibility with both installed versions before changing the default.

After approval, designate one writable upstream. Freeze the donor paths with build compatibility, a short redirect and issue handoff. Update the Caret manifest, Simple ownership map and freeze records in the same coordinated release. Remove the donor implementation in a later PR after one complete release qualification, external consumers, tracked work and rollback verification. Preserve command redirects and the former evidence chain.

## Release acceptance and recovery

| Test | Required observation |
|---|---|
| REPO-01 independent consumer | Each candidate builds with declared dependency pins and passes its entry point on an empty host. A missing export fails deterministically. |
| REPO-02 bootstrap | Compiler and ordinary offline builds work with no SSSO, KMS, TPM hardware or product service running. |
| REPO-03 two-version cutover | Old client with new service and new client with old service negotiate a permitted schema or return an explicit capability error. Central proof never downgrades. |
| REPO-04 dependency skew | Mismatched SDK, duplicate package owner, stale donor patch and wrong artifact digest all block promotion. |
| REPO-05 recovery | Revert consumers and discovery to the previous qualified generation. Show that issued receipts still verify under historical policy. Keep revocations effective. |

If a migration fails, keep the last qualified owner active, preserve both histories and reconcile post-cutover writes before routing traffic back. Restore no stale session, lease or key epoch. Record release readiness per product in [the catalog plan](02_simply.md).
