# Simple Two-Phase Repository Split Plan (`release/1.0.0`)

**Date:** 2026-12-16  
**Status:** Active Carbon-Reviewed Plan (Phase 1 Cohort 1 executing)  
**Proposal Baseline:** `release/1.0.0` @ `1171215359467bc3406a46b3ced8be068c33568b`  
**Execution Baseline:** `release/1.0.0` @ `3b2f68390a7fe343dfd8b7dcce7f36a4a206ac4a`  
**Carbon Review & Replan:** [two_phase_repository_split_carbon_review_replan_2026-12-16.md](two_phase_repository_split_carbon_review_replan_2026-12-16.md)  
**Tracking & Doc Inventory (SDN):** [repo_split_doc_tracking_inventory_2026-12-16.sdn](repo_split_doc_tracking_inventory_2026-12-16.sdn)  
**Predecessor Prep Plan:** [ecosystem_presentation_and_project_prep_plan.md](ecosystem_presentation_and_project_prep_plan.md)  
**Active P5 Closure Plan:** [plan12_p5_app_linux_qemu_bug_todo_closure_2026-12-16.md](../../release/1.0.0/plan12_p5_app_linux_qemu_bug_todo_closure_2026-12-16.md)

---

**Decision.** Create or adopt the destination repository first. Let active contributors finish or transfer their work. Freeze the legacy directory once the destination contains the agreed source and remaining work has an owner, and enforce the freeze in CI via `scripts/check/check-frozen-migrated-sources.shs` (`config/check/frozen_migrated_sources.sdn`). After an observation window and independent build, release, and issue checks, delete the legacy source in a separate PR and leave a README at its old path.

Run the two phases **per project or small cohort**, with the compiler release moving independently. The first app is **Restaurant**. **Payment** proves external library consumption, and **Neovim** only needs a documentation link plus separate embedded-plugin review. This plan extends [ecosystem_presentation_and_project_prep_plan.md](ecosystem_presentation_and_project_prep_plan.md) and incorporates the [Carbon Review & Replan](two_phase_repository_split_carbon_review_replan_2026-12-16.md) covering `bug_db`, `todo_db`, `feature_db`, `task_db`, `doc/01..10`, Carbon lib packs, and frozen-source CI enforcement.

---

## 1. Repository Boundaries

| Project | Destination and integration | Condition for removing the old source |
|---|---|---|
| Compiler, interpreter, loader, runtime, core stdlib, SPM client, mandatory build/test tools, language specs and regression fixtures | Stay in `ormastes/simple`. Release the compiler, interpreter, loader, runtime, and supported stdlib in the same Language Pack. Bootstrap can use a pinned older qualified SDK in an isolated build. | Core source stays with the SDK. Move optional product code out of the compiler build graph where applicable. |
| Neovim | Existing `ormastes/simple.nvim` (`8c79c19bc3` / `v0.1.0-alpha.1`), linked through a short README and Simply. | Verify the product link and language-server compatibility (`simple lsp` / `bin/simple lsp`). Review the embedded `src/app/nvim_plugin/` implementation (16 files vs 13 upstream: `+ markers.lua, test_lens.lua, test_workspace.lua`) separately from its docs. |
| Restaurant | Existing `ormastes/simple-restaurant`. Old path `examples/06_io/restaurant_webapp/`. Start with an installed SDK and a documented release or source checkout. | A clean standalone run passes a real app workflow. Parent samples, links, and affected tests (`test/02_integration/app/restaurant_webapp_spec.spl`, `scripts/check/use_target_resolves_baseline.txt`, `scripts/check/raw_sffi_unsafe_baseline.tsv`) pass with only the old README present. |
| Payment | Existing `ormastes/simple-payment`. Old path `src/lib/nogc_async_mut/payment/`. Preserve public imports, the `nogc_async_mut` runtime profile, and supported entry points. | A separate consumer installs the pinned package through the supported delivery channel, imports it with the existing API, and passes behavior tests. Check every existing parent caller, Carbon packs (`simple_nogc_async_mut`) / semantic unit (`enterprise`), and `use_target_resolves_baseline.txt`. |
| ERP | Existing `ormastes/simple-erp`. Old path `examples/12_business/simple_erp/`. Reconcile both trees with provenance for each retained change (see [erp_reconciliation_2026-12-11.md](erp_reconciliation_2026-12-11.md)). | Account for parent-side system specs and embedded-only flows (13 lanes vs 6 upstream), as well as standalone-only work. Pass end-to-end scenarios in the destination. |
| IDE, Office and office CLI, game and UI showcases, larger demo apps | Reuse satellites where they exist (`simple-ide`, `simple_game`, `simple-ubs`). Create a repo only for an independently buildable product with an owner. Keep small language examples and compiler fixtures in Simple. | Preserve the existing command or document an agreed migration. Prove independent packaging, product tests, and external consumers. Transfer open tracking items (7 bug shards / 4 todo rows). |
| Browser with Ego | Existing `ormastes/simple-browser` is the destination candidate. Reconcile the full product under `src/app/browser/` with the older checkout used by `examples/11_advanced/browser`. Ego travels with Browser. | Standalone browser and service workflows pass, and the supported parent command, rendering/UI checks, and relevant release tests have a verified replacement. Handle the example pin independently of the product handoff. Reconcile/transfer browser tracking items per §6. |
| Caret Suite, SCV gateway, Orchestrator, DevHub and other release-gated products | Extract product front ends and services after their shared APIs are available from the SDK or a published dependency. Keep SCM/bootstrap gates and shared build/runtime contracts with the SDK. | Preserve supported CLI, service, and packaging behavior. Move required product qualification to pinned cross-repo jobs before removing in-tree builds. Reconcile/transfer tracking items per §6. |
| SimpleOS | Existing `ormastes/simple-os`. Own the OS, image and target kit there after qualification. Keep compiler-side target support, runtime ABI contracts and applicable compiler regressions in Simple. Audit both `src/os/` and `examples/09_embedded/simple_os/`. | From an independent checkout, build an image with the exact host pack, boot in QEMU and run a Simple guest workload. Qualify the supported target/firmware combinations and separately test a consumer of the target kit. Reconcile/transfer SimpleOS tracking items per §6. |

### Repository and Distribution Relationships

Solid arrows show artifact publication or consumption. Dotted arrows show catalog links.

```mermaid
flowchart TD
    Catalog["Simply catalog"] -. links to .-> Simple["ormastes/simple"]
    Catalog -. links to .-> OS["ormastes/simple-os"]
    Catalog -. links to .-> Products["Standalone product repos"]
    Simple -->|publishes| Pack["Versioned Language Pack"]
    OS -->|pins| Pack
    Products -->|pin| Pack
    OS -->|publishes| Kit["OS image and target kit"]
    Products -->|publish package metadata| Registry["simple_registry"]
    Registry -->|approved releases resolved by| SPM["SPM client"]
```

For normal compiler builds, use the pinned SDK input and local source tree. For release qualification, stage the candidate SDK artifact by digest, run product and OS jobs against it, then promote after their required receipts pass.

### Live Git Submodule Relationships (Verified on `release/1.0.0` @ `3b2f68390a7`)

| Gitlink path in Simple | Repository | Pin observed at `3b2f68390a7` |
|---|---|---|
| `.spipe/spipe` | `ormastes/Spipe` | `d83f03160925c76a6a6617f7e52c1ebb3c557fd0` |
| `registry` | `ormastes/simple_registry` | `9650bee0cbcec6cf58dac4002a6b0a506a3ed7d7` |
| `examples/08_gpu/simple_cuda_example` | `ormastes/simple_cuda_example` | `7126ab5d530fb30d712998b0086193483783a5af` |
| `examples/09_embedded/baremetal` | `ormastes/simple-baremetal` | `4c6ba6caa132a74274c95751f254df477ead4e82` |
| `examples/11_advanced/browser` | `ormastes/simple-browser` | `4d8394fcbc06c317b04c9242ba7de3abb49397d5` |

`.gitmodules` declares **19** entries: **5** matching Gitlinks (`160000`), **10** ordinary tracked directories (`040000`), and **4** absent paths (`examples/11_advanced/simple_db`, `examples/09_embedded/mllvm_qemu_rtl`, `examples/10_tooling/simple_ide`, `examples/09_embedded/qemu`). Verify each path with `git ls-tree` in its cohort. Preserve valid pins during unrelated migrations.

---

## 2. Phase 1 — Prepare the Destination and Freeze the Legacy Path

1. **Record the cutover baseline.** Assign one product maintainer and one release/CI owner. Record parent branch and SHA, target repo and base SHA, exact source paths, license and notice files, public commands/imports, package ID, tests, fixtures, assets, tracking DB records, doc files, and release jobs.
2. **Seed or reconcile the destination.** For an existing satellite, use an adoption PR preserving its history. Record donor and destination SHAs and compare additions and conflicts. Keep existing license and attribution (Apache-2.0). Verify the destination tree and its normal entry point before declaring it canonical.
3. **Drain active work.** List open PRs, branches, and assigned bug/TODO/feature/task work for the affected paths. Let near-complete legacy fixes land before the freeze, or transfer changes and evidence into a destination PR. Follow §6 for tracking DB and doc transfers.
4. **Freeze only the moved scope (and enforce via CI).** Reconcile the final delta and direct new work to the destination. Add the standard freeze notice to the old path's `README.md`, leave the old sources intact for existing builds, and add the directory to `config/check/frozen_migrated_sources.sdn` so `scripts/check/check-frozen-migrated-sources.shs` (`push-frozen-migrated-sources` on `fast-gates` and local push hooks) blocks accidental legacy source edits. Approved maintenance backports or Phase 2 cutover PRs require an explicit auditable commit trailer `Allow-Frozen-Legacy-Update: <id>`.
5. **Prove independent execution.** Use a fresh checkout outside Simple, a qualified installed SDK with exact version/target/digests, and a clean cache. Verify actual build/execution, meaningful behavior assertions, exit status `0` on pass, and non-zero exit on a deliberate failing test in a disposable run. Document exact SDK capability limits honestly (see Carbon Review §1 for `rc-1.0.0-rc.74` Phase-3b vs Stage-4 CLI limits).
6. **Update discovery and prepare registration.** Update the existing `ormastes/simply` catalog (`data/project_groups.sdn`, `data/project_observations.sdn`, generated `docs/projects.html` via `scripts/project_proof.sh`), prepare `package.sdn` in each product repo, and record `spm` / `simple_registry` intake status honestly without over-claiming pending public endpoints.

Standard Phase 1 freeze banner for the legacy path `README.md`:

> **Development moved to [canonical repository].** This directory contains the transition snapshot at [source commit]. Open changes at [destination source path] and record product work in [destination SDN tracking]. For an existing PR or TODO, see [handoff record]. Build and installation instructions are in the [destination README].

| Handoff state | Meaning |
|---|---|
| `Verified closed` | Existing issue ID and links remain. Original acceptance test, target, and evidence satisfy release policy. |
| `Transferred` | Old record links to new owner, issue/PR, and carried-over evidence; work remains open or pending verification in its owning tracker. |
| `Release-blocking` | Original required platform or workflow still needs closure evidence. Keep existing qualified release route. |
| `Unaccounted` | PR, branch, local patch, or tracking record lacks confirmed disposition. Resolve before Phase 2 source deletion. |

---

## 3. Phase 2 — Cut Over Callers and Remove the Legacy Source

Schedule a review after one normal RC cycle with the destination available and the legacy path frozen. The following evidence gates determine readiness:

| Removal gate | Required evidence |
|---|---|
| Contributors and issues | Every affected open PR/branch/tracking record has a confirmed disposition per §6. Destination contains the final agreed legacy diff. |
| Base compiler & ratchets | Clean parent checkout with candidate deletion passes default and release workflows. No fallback import, source discovery, or packaging reference into legacy path. Baseline files (`use_target_resolves_baseline.txt`, `raw_sffi_unsafe_baseline.tsv`, `directory_fanout_baseline.txt`, `carbon_lib_packs.sdn`, `unit_manifests`) updated cleanly. |
| External product | Clean install or checkout at documented immutable ref passes meaningful tests and preserves commands, exit behavior, imports, and packaging on the exact candidate SDK. |
| Platform and P5 checks | Required tools remain in bootstrap qualification. Moved product P5 checks pass through pinned cross-repo replacement jobs with equivalent receipts. |
| Catalog and SPM | Simply points to canonical repo, release, and evidence. Package-dependent consumers pass via the documented install route. |

**Cutover PR.** One revertible PR per project or tightly coupled group, carrying commit trailer `Allow-Frozen-Legacy-Update: <id>` and flipping the path's mode in `config/check/frozen_migrated_sources.sdn` from `phase1_frozen` to `phase2_redirect`. Remove obsolete source, leave redirect `README.md`, update build manifests, baselines, docs, and `.gitmodules`.

**Rollback.** Record pre-cleanup parent SHA, SDK/package digest, old/new Gitlink SHAs, and affected receipts. Revert the scoped cleanup commit and restore pins and catalog guidance if required consumers regress.

---

## 4. Simply and SPM Registration

Simply (`ormastes/simply`) already lists Restaurant, Payment, ERP, IDE, Browser, SimpleOS, and Neovim in `data/projects.sdn` and `data/project_groups.sdn`.

| Surface | Phase 1 | Phase 2 |
|---|---|---|
| Simply repo and site | Update `data/project_groups.sdn` and `data/project_observations.sdn` with destination commits and UTC timestamp; record migrating status and source-based instructions; regenerate `docs/projects.html` and detail pages with `sh scripts/project_proof.sh`. | Update entry to canonical release and qualified receipts; regenerate site; advertise SPM install only once verified on the advertised SDK. |
| Product repo | Create/preserve `package.sdn` (public ID, Apache-2.0 license, runtime profile, supported SDK/target, entry points) and `LICENSE`; record source SHA and build receipts. | Verify release artifact from a clean checkout; for libraries, exercise imports from a separate consumer project. |
| SPM and `simple_registry` | Check namespace binding and local `spm publish` preflight; document the pinned `simple_registry` (`9650bee`) scaffold constraint honestly. | Verify discovery, resolution, exact-version install, integrity, and lockfile behavior from a clean client environment. |

**Current constraint.** Pinned `simple_registry` (`9650bee`) documents GitHub registration intake and a development scaffold for public distribution (release review adapter disconnected; authenticated public index and install endpoint pending). `src/app/spm/cmd_publish.spl` is a local preflight adapter, and `rc-1.0.0-rc.74` on `linux-aarch64` is Phase-3b (no deployed Stage-4 `simple spm` binary yet). Do not advertise SPM install until a clean client proof passes.

---

## 5. Execution Order and Ownership

| Order | Cohort / Work | Owner |
|---|---|---|
| **0 (Plan + CI Guard)** | Land this Carbon-reviewed split plan, tracking/doc migration plan, and `push-frozen-migrated-sources` CI guard on `release/1.0.0`. | Migration coordinator / release owner |
| **1 (Cohort 1 — First)** | Publish **Restaurant** Phase 1 adoption PR + standalone proof + legacy freeze; **Neovim** pointer doc + LSP compatibility & embedded review; **Payment** Phase 1 adoption PR + external consumer proof + legacy freeze; update **Simply** catalog. | Product maintainer, library owner, Simply catalog maintainer |
| **2 (Cohort 2 — Next)** | Reconcile **ERP** (`examples/12_business/simple_erp`, 13 lanes vs 6 upstream) and batch small `.gitmodules` trees (`trace32_tools`, `obsidian-search`, `llm_cli_tools`, `korean_stock_mcp`, `fpga_riscv`, `simple_deeplearning_study`, `svllm`). | Product owners & migration coordinator |
| **3 (Cohort 3 — Shared UI/App Boundaries)** | Move **Browser with Ego** (`src/app/browser/` + `examples/11_advanced/browser`), **IDE**, **Office**, and showcases after shared SDK APIs and tracking/doc transfers (§6) qualify. | Product owners & P5 qualification owners |
| **4 (Cohort 4 & 5 — Release-Gated & OS)** | Extract **Caret Suite / SCV / Orchestrator / DevHub** front ends after pinned cross-repo P5 jobs qualify; extract **SimpleOS** (`src/os/` + `examples/09_embedded/simple_os/`) after standalone QEMU guest image + target kit qualification. | SDK / P5 / SimpleOS owners |

---

## 6. Tracking Databases (`bug_db`, `todo_db`, `feature_db`, `task_db`) & Document Migration Policy

Full empirical counts and rationale are in [two_phase_repository_split_carbon_review_replan_2026-12-16.md](two_phase_repository_split_carbon_review_replan_2026-12-16.md) and [repo_split_doc_tracking_inventory_2026-12-16.sdn](repo_split_doc_tracking_inventory_2026-12-16.sdn).

1. **Frozen `doc/08_tracking/bug/bug_db.sdn` (11,929 lines, sealed `.csm`)**: **Immutable forever.** Never edit, prune, or rewrite rows during any repository split.
2. **Sharded `doc/08_tracking/bug/db/<id>.sdn` (2,951 shards, each `.xxh3_*.csm` sealed)**:
   - **Root-cause ownership rule:** Compiler, stdlib, runtime, and test-runner bugs discovered while running a split app **STAY in `ormastes/simple`** (with cross-link to the product repo).
   - **App-only bugs:** In Phase 1, copy the record to `<dest_repo>/doc/08_tracking/bug/` (or destination GitHub issue) preserving original ID + donor SHA; in `ormastes/simple`, retain the shard with explicit `Transferred` link in `*_disposition` / `*_blockers` and reseal to exactly one `.csm`. Never silently delete a bug shard without a verified transfer link and receipt.
3. **Monolithic `doc/08_tracking/todo/todo_db.sdn` (4,933 lines, sealed `.csm`), `feature_db.sdn` (615 lines), `task_db.sdn` (8 lines)**:
   - **Never renumber or delete numeric IDs** (preserves commit-log and `plan12` referential integrity).
   - In Phase 1, app-only open/blocked rows get a destination tracker URL + owner in notes/disposition and the single `.csm` is resealed. Compiler/SDK/P5-gated rows stay in `ormastes/simple` until cross-repo P5 jobs pass.
   - In Phase 2, transferred rows stay as closed/transferred tombstones pointing to the destination repo rather than deleting IDs.
4. **Document Tree (`doc/01_research` .. `doc/10_metrics`, 46,258 tracked files)**:
   - **Product-only docs** (`doc/01_research`, `02_requirements`, `04_architecture`, `05_design`, `07_guide`, `PROJECT.md` with no compiler/SDK consumers): copy to destination with provenance header in Phase 1; replace with redirect pointer or remove in Phase 2.
   - **Cross-cutting, release, and historical docs** (`doc/03_plan/release/**`, `doc/09_report/**`, `doc/10_metrics/**`, compiler/stdlib ADRs): **stay in `ormastes/simple`** with links to destination repos.
   - **Generated spec manuals (`doc/06_spec/**`)**: coupled 1:1 to executable `test/**_spec.spl`. Move `doc/06_spec/<rel>_spec.md` ONLY in the same PR that relocates/removes `test/<rel>_spec.spl`. Invariant: `find doc/06_spec -name '*_spec.spl' | wc -l == 0`.
5. **Cohort 1 empirical verification (`release/1.0.0` @ `3b2f68390a7`)**:
   - `simple-restaurant`, `simple-payment`, and `simple.nvim` have **0** sharded `bug/db/*.sdn` records, **0** `todo_db.sdn` rows, **0** `feature_db.sdn` rows, **0** `task_db.sdn` rows, and **0** active `plan12` rows. All 9 historical `doc/08_tracking/{bug,feature}/*.{md,tsv}` hits are compiler/runtime/test-runner investigations that stay in `ormastes/simple`. Therefore Cohort 1 Phase 1 requires **zero** mutations to sealed tracking DBs.

---

## 7. Carbon Lib Packs & Frozen-Source CI Enforcement

1. **Carbon Lib Packs & Semantic Units (for `src/lib/**` extractions)**:
   - `src/lib/nogc_async_mut/payment` sits in Carbon pack `simple_nogc_async_mut` (`config/build/carbon_lib_packs.sdn`, semver `1.24.4`, ABI `1.24`) and semantic unit `std-enterprise` (`src/lib/unit_manifests/enterprise/simple.sdn`).
   - `scripts/check/lib_unit_graph/back_edge_baseline.txt` has **0** payment back-edges.
   - Phase 1 keeps `src/lib/nogc_async_mut/payment` in-tree unchanged (docs only) so zero pack ABI/version churn occurs. Phase 2 deletion requires updating `unit_manifests/enterprise/simple.sdn`, `scripts/check/use_target_resolves_baseline.txt` (47 payment rows), and checking `simple_nogc_async_mut` via `scripts/build/build-carbon-libs.shs --check-versions` (Carbon C1–C3).
2. **CI Checker Script for Frozen Migrated Sources**:
   - Manifest: `config/check/frozen_migrated_sources.sdn`
   - Checker: `scripts/check/check-frozen-migrated-sources.shs` (`--range`, `--staged`, `--working`, `--manifest`, `--selftest`)
   - Enforcement wiring: registered in `config/check/must_check_gates.sdn` as `push-frozen-migrated-sources` (`tier=push`, `push_blocking=true`, `mode=range`, `ci_job=fast-gates`) AND dispatched by an exact-match arm in `scripts/check/check-push-must-pass.shs`.
   - Policy:
     - `phase1_frozen`: refuses any `A`/`M`/`T`/`D` under `<prefix>/` except allowlisted transition docs (`README.md`, `PROJECT.md`), unless every commit touching `<prefix>/` carries the auditable trailer `Allow-Frozen-Legacy-Update: <id>`.
     - `phase2_redirect`: refuses any file under `<prefix>/` other than `README.md` (and `allow_files`).
   - Cohort 1 entries frozen in Phase 1: `examples/06_io/restaurant_webapp` (`simple-restaurant`) and `src/lib/nogc_async_mut/payment` (`simple-payment`). `src/app/nvim_plugin` stays unfrozen pending separate embedded-plugin review.

---

## 8. Cohort 1 Live Baseline (`release/1.0.0` @ `3b2f68390a7`)

- **Open PR drain check (`2026-12-16`):** 0 open PRs in `ormastes/simple-restaurant`, `ormastes/simple-payment`, `ormastes/simple.nvim`, `ormastes/simply`. The 3 open PRs on `release/1.0.0` (#17688, #17686, #17672) touch only `src/compiler/80.driver/`, `scripts/bootstrap/tests/`, and `test/01_unit/scripts/` — zero overlap with Cohort 1.
- **Verified Host SDK (`linux-aarch64`):** `rc-1.0.0-rc.74` (`simple-bootstrap-1.0.0-rc.74-linux-aarch64.spk`, SHA-256 `8481e8246cebc4c4b5e422fd22e372d6d470fce4879c21955b2866554c18bd1c`; `simple-runtime` Phase-3b SHA-256 `ffd2e43618884402d13a46895a3d9c4369015f5a6ecba1900bdc92e72235f857`).
- **Cohort 1 Phase 1 Handoff Ledger (created in Cohort 1 Phase 1 PR):** `doc/03_plan/infra/ecosystem_presentation/repo_split_cohort1_handoff_2026-12-16.sdn`.

---

## 9. Caret Suite / SCV / Orchestrator / DevHub Cohort Priority Update (`2026-12-16`)

Per project priority, **Caret Suite (`llm_caret`, `scv` gateway, `orchestrator`, `devhub`, `dev_server`)** was promoted immediately after Cohort 1 to a unified standalone public repository before Cohort 2 (`erp`) / Cohort 3 (`browser`):

- **Destination Repository:** https://github.com/ormastes/simple-caret-suite (`main` at `7ede189701aeff7482726d25ad558dedd13d9767`, seeded from `release/1.0.0` at `8e3dd3504bc1cf4c263bd4ae5073d56bcc874e1e`).
- **Simply Catalog:** Registered in `ormastes/simply` PR `#14` (`65b4321e2d6793585a11067f18daad9e0c0fc230`) under `developer-tools`.
- **Parent Freeze & Boundary:** `src/app/{llm_caret,scv,orchestrator,devhub,dev_server}` are marked `phase1_frozen` in `config/check/frozen_migrated_sources.sdn` (allowing `README.md PROJECT.md` or commits carrying `Allow-Frozen-Legacy-Update: <id>` for `plan12` P5 maintenance backports). Core compiler SCV (`src/compiler/80.driver/scv/`, 191 files) stays in `ormastes/simple`.
- **Handoff Ledger & Phase 2 Seams:** Recorded in `doc/03_plan/infra/ecosystem_presentation/repo_split_caret_cohort_handoff_2026-12-16.sdn`.

---

## 10. Phase 1 Source Handoffs and Release Freeze

The December 16 cohort handoffs were registered in `ormastes/simply` PR `#15` (`24bad8f2ca0f9a5b197aecab071b197c9fcd6dc8`). The Office CLI follow-up brings `config/check/frozen_migrated_sources.sdn` to **15** `phase1_frozen` prefixes across **eight** repositories. Use the [ownership map](repository_ownership.md) for the destination source paths, tracker layout, and remaining qualification.

- `simple.nvim` (`786d8cc7ee`, PR `#1`, `src/app/nvim_plugin`)
- `simple-erp` (`6f3c1915cf`, PR `#1`, `examples/12_business/simple_erp`)
- `simple-browser` (`10438938c0`, PR `#1`, `src/app/browser`; `examples/11_advanced/browser` gitlink preserved)
- `simple-ide` + `simple-office` (`251a6fc17e`, PR `#1`, `src/app/ide` + `src/app/office`)
- `simple-office-cli` ([`simple-ide` PR #3](https://github.com/ormastes/simple-ide/pull/3), `d1e5bac09f`, `src/app/office_cli` → `src/office_cli`)
- `simple-os` (`6058f1ef9e`, PR `#1`, `src/os` + `examples/09_embedded/simple_os`)
- Handoff ledger & Phase 2 blockers: `doc/03_plan/infra/ecosystem_presentation/repo_split_phase1_remaining_handoff_2026-12-16.sdn`.
