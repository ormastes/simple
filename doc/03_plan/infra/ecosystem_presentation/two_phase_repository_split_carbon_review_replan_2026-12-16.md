# Carbon Review & Replan — Two-Phase Repository Split, Tracking DB / Doc Migration & Frozen-Source CI Gate (`release/1.0.0`)

**Date:** 2026-12-16  
**Baseline:** `origin/release/1.0.0` @ `3b2f68390a7fe343dfd8b7dcce7f36a4a206ac4a` (proposal cited `11712153594`)  
**Parent Plan:** [two_phase_repository_split_plan_2026-12-16.md](two_phase_repository_split_plan_2026-12-16.md)  
**Machine-Readable Inventory:** [repo_split_doc_tracking_inventory_2026-12-16.sdn](repo_split_doc_tracking_inventory_2026-12-16.sdn)  
**Predecessor Prep Plan:** [ecosystem_presentation_and_project_prep_plan.md](ecosystem_presentation_and_project_prep_plan.md)  
**Tracking Acceptance Policy:** [tracking_acceptance_policy.md](../../../07_guide/infra/tracking/tracking_acceptance_policy.md)

---

## 1. Carbon Adversarial Fact-Check vs Live `release/1.0.0` Tree

Every claim in the 2026-12-16 split proposal was verified directly against `origin/release/1.0.0` (`3b2f68390a7`), satellite GitHub repositories, and the installed `linux-aarch64` SDK (`rc-1.0.0-rc.74`).

| Area | Proposal / Assumption | Verified Fact at `3b2f68390a7` | Replan Action |
|---|---|---|---|
| `.gitmodules` vs tree | 19 declarations: 5 gitlinks, 10 ordinary dirs, 4 absent | **CONFIRMED EXACT**: 5 gitlinks (`.spipe/spipe`, `registry`, `simple_cuda_example`, `baremetal`, `browser`), 10 ordinary dirs (`040000`, 761 files total), 4 absent (`simple_db`, `mllvm_qemu_rtl`, `simple_ide`, `qemu`). | Preserve `.gitmodules` untouched in Phase 1; update per-cohort only in Phase 2 cutover PRs. |
| Tracking DB layout | Treated bug/TODO handoff generically | **CRITICAL STRUCTURE**: `doc/08_tracking/bug/bug_db.sdn` is **FROZEN** (11,929 lines, sealed `.csm`); live bugs are **2,951 sharded** `doc/08_tracking/bug/db/*.sdn` files each with its own `.xxh3_*.csm` seal; `todo_db.sdn` (4,933 lines) is **monolithic** + `.csm` sealed; `feature_db.sdn` (615 lines) and `task_db.sdn` (8 lines) are monolithic. | Add normative §6 Tracking DB & Doc Migration Policy so no cohort corrupts frozen `bug_db.sdn`, breaks `.csm` seals, or renumbers numeric `todo_db` IDs. |
| Cohort 1 tracking records | Need to drain bugs/TODOs before freeze | **0** open/closed records in `bug/db/*.sdn`, `todo_db.sdn`, `feature_db.sdn`, `task_db.sdn`, or `plan12` for Restaurant, Payment, or Neovim. All 9 `doc/08_tracking/*.{md,tsv}` hits are compiler/runtime/test-runner audits that stay in `ormastes/simple`. | Zero sealed DB edits needed for Cohort 1 Phase 1; Cohort 2+ (`browser`: 1,475 shards / 28 todos; `simpleos`: 261 shards / 344 todos; `caret_suite`: 282 shards / 214 todos; `ide_office`: 7 shards / 4 todos) require the formal §3 transfer protocol. |
| Neovim (`simple.nvim`) | Only needs a documentation link; review embedded plugin separately | **CONFIRMED DIVERGENCE**: `ormastes/simple.nvim` (`8c79c19bc3`, `v0.1.0-alpha.1`) has **13** files; in-tree `src/app/nvim_plugin/` has **16** files (`+ markers.lua`, `test_lens.lua`, `test_workspace.lua`, plus hardened `lsp.lua` and shared-file updates). `doc/07_guide/app/ecosystem/neovim.md` also has a stale `nicholasgasior/simple.nvim` warning (in-tree README already uses `ormastes/simple.nvim`). | Update `neovim.md` & `src/app/nvim_plugin/README.md`; verify `simple lsp` dispatch (`src/app/cli/_CliMain/main_and_help.spl:643`); keep `src/app/nvim_plugin/` **unfrozen** until embedded-plugin reconciliation. |
| Restaurant (`simple-restaurant`) | Content-identical vs upstream? | **1 CODE DELTA + STRAY `.gitmodules` + STDLIB DRIFT**: In-tree `db/migrations.spl:247` has `MigrationRunner(db: db, migrations: [])` (commit `056bba685f8`) missing from upstream `58d124e`. Upstream has stray nested `.gitmodules` and no `LICENSE`/`package.sdn`. Empirical `rc-1.0.0-rc.74` `compile --format=smf` also revealed stdlib API drift in `models/menu_item.spl` (`Column`/`ColumnType`/`Required`/`MinLength`/`MaxLength` unresolved; `Repository.find_where` now takes 1 `SqlExpr` arg instead of 2). | Reconcile `db/migrations.spl`, delete nested `.gitmodules`, add `LICENSE` + `package.sdn` + standalone workflow check in `ormastes/simple-restaurant`; record exact `rc-1.0.0-rc.74` stdlib drift honestly as a Phase 2 blocker until `restaurant_webapp` models are updated to the 1.0 stdlib API. |
| Payment (`simple-payment`) | Preserve public imports; prove external consumer | **CONFIRMED IMPORT GAP + UPSTREAM AHEAD**: Upstream `72345b1` has 47 files (M5–M7 ahead of parent's 34 files) but lacks parent's `export` lines (`0e1577ec44b`), `encrypted_vault.spl` `mut` param fix (`3ee4d48c44f`), `LICENSE`, and `package.sdn`. Empirical `rc-1.0.0-rc.74` `compile --format=smf` confirmed `card_types.spl` compiles cleanly (exit 0) while `card_validator.spl` fails strictly because it lacks `use card_types.{CardBrand}` (matching `payment_public_api_decision_2026-12-11.md`). | Reconcile M5–M7 + exports + `CardBrand` import + `encrypted_vault.spl` `mut` fix + `LICENSE` + `package.sdn` in `ormastes/simple-payment`; prove external consumer against `simple-payment`. |
| Host SDK (`rc-1.0.0-rc.74`) external builds | "Use an installed SDK outside Simple" | **CRITICAL SCV FINDING**: `rc-1.0.0-rc.74` (`linux-aarch64`) is Phase-3b (`compile --format=smf`, `native-build`; no Stage-4 `simple test`/`run`/`spm`). Moreover, Phase-3b `native-build` enforces `SCV-E-ADMISSION` (`entry and --source dirs must live under the git checkout root` + `snapshot-inventory-unavailable` outside a checkout with `build/scv` inventory). By contrast, `compile --format=smf` from `$SDK_ROOT` DOES resolve `$SDK_ROOT/src/lib` against external `.spl` paths. | Document this exact SDK boundary honestly in the split plan and handoff ledger: Phase 1 verifies standalone SMF compilation/typecheck on `rc-1.0.0-rc.74` (and native/runtime execution once SCV external-project admission or Stage-4 CLI lands), and flags external `native-build` SCV admission as a concrete compiler/SDK prerequisite for Phase 2 cutover. |
| Carbon Lib Packs & Baselines | Must not break `src/lib` packs or CI ratchets | `src/lib/nogc_async_mut/payment` is inside pack `simple_nogc_async_mut` (`1.24.4`), semantic unit `std-enterprise`, has **0** back-edges in `back_edge_baseline.txt`, and has **47** rows in `scripts/check/use_target_resolves_baseline.txt`. `restaurant_webapp` has rows in `raw_sffi_unsafe_baseline.tsv` and `use_target_resolves_baseline.txt`. | Phase 1 touches zero `.spl` files inside `ormastes/simple` (zero pack/baseline churn). Phase 2 deletion PRs must atomically prune baselines, regenerate `unit_manifests/enterprise/simple.sdn`, and verify `build-carbon-libs.shs --check-versions`. |
| Legacy freeze enforcement | Manual README notice only | README notices alone do not prevent concurrent agents or contributors from editing frozen legacy paths. | Add `config/check/frozen_migrated_sources.sdn` + `scripts/check/check-frozen-migrated-sources.shs`, wired as `push-frozen-migrated-sources` (`push_blocking=true`, `fast-gates`) + `check-push-must-pass.shs` exact case arm (verified by `check-guard-wiring.shs`). |

---

## 2. Empirical Inventory: Tracking DBs & `doc/01..10` Across All Split Cohorts

Measured directly on `origin/release/1.0.0` @ `3b2f68390a7` (total `doc/` files: `46,258`; total sharded bug records: `2,951`; frozen `bug_db.sdn`: `11,929` lines; monolithic `todo_db.sdn`: `4,933` lines; `feature_db.sdn`: `615` lines; `task_db.sdn`: `8` lines).

| Cohort | Legacy Path(s) | Bug Shards (Total / Open) | Frozen `bug_db` Hits | `todo_db` (Total / Open) | `feature_db` / `task_db` | `doc/01..10` Files | `doc/06_spec` Files | Carbon Pack / Unit | Phase 1 Tracking Action |
|---|---|---:|---:|---:|---:|---:|---:|---|---|
| **1a. Restaurant** | `examples/06_io/restaurant_webapp` | 0 / 0 | 0 | 0 / 0 | 0 / 0 | 3 | 2 | none (example) | None in sealed DBs; keep 5 compiler-bug `.md/.tsv` in Simple; create `doc/08_tracking/README.md` in destination. |
| **1b. Payment** | `src/lib/nogc_async_mut/payment` | 0 / 0 | 0 | 0 / 0 | 0 / 0 | 1 (+7 spec md) | 7 | `simple_nogc_async_mut` / `std-enterprise` | None in sealed DBs; copy `payment_public_api_decision` to dest; keep 2 compiler audits in Simple; move 7 `doc/06_spec/*_spec.md` only in Phase 2. |
| **1c. Neovim** | `src/app/nvim_plugin` | 0 / 0 | 0 | 0 / 0 | 0 / 0 | 7 | 3 | none (`src/app`) | Stay in Simple pending embedded-plugin review; update pointer doc `neovim.md`. |
| **2a. ERP** | `examples/12_business/simple_erp` | 0 / 0 | 1 | 0 / 0 | 0 / 0 | 13 | 2 | none (example; couples to `enterprise_*` stdlib) | Reconcile 13 vs 6 lanes first; copy product docs in Phase 1; leave frozen `bug_db.sdn` untouched. |
| **2b. Small `.gitmodules` trees (7)** | `trace32_tools`, `obsidian-search`, `llm_cli_tools`, `korean_stock_mcp`, `fpga_riscv`, `simple_deeplearning_study`, `svllm` | Cohort-audited on extraction | Frozen | Cohort-audited on extraction | Cohort-audited | Cohort-audited | Cohort-audited | none (examples) | Batch after Cohort 1 rollback/timing evidence. |
| **3a. Browser + Ego** | `src/app/browser`, `examples/11_advanced/browser` | 1,475 / 764 | 1,682 | 28 / 23 | 6 / 1 | 706 | 395 | `app_lib.ui` / `browser` unit | **Mandatory triage split**: separate compiler/JS/CSS-engine bugs (stay in Simple) from app/service bugs (transfer to `simple-browser`). Do NOT migrate until P5-S4 closure + cross-repo jobs exist. |
| **3b. IDE & Office** | `src/app/ide`, `src/app/office` | 7 / 4 | 10 | 4 / 4 | 0 / 0 | 244 | 195 | `editor` unit (`src/app`) | Complete `plan12` P5-S3 items (`office_native_sheets_render_segv`, `todo:1365`, `cli_closure_required_field_init_omitted`) before extraction. |
| **4. Caret / SCV / Orch / DevHub** | `src/app/{llm_caret,devhub,orchestrator,...}` | 282 / 182 | 550 | 214 / 197 | 15 / 0 | 1,812 | 715 | `src/app` + `scv` contracts | Keep SCV/bootstrap contracts in SDK forever; extract UI/services only after P5-S1/S2 cross-repo jobs qualify and tracking items are split by root owner. |
| **5. SimpleOS** | `src/os/`, `examples/09_embedded/simple_os` | 261 / 182 | 546 | 344 / 325 | 141 / 0 | 1,226 | 238 | `baremetal` / `src/os` | Split compiler target ABI/freestanding regressions (stay in Simple) from OS kernel/WM/driver tracking (transfer to `simple-os`) after standalone QEMU + target kit gate passes. |

*(Note: Broad keyword regex matches for Browser/Caret/SimpleOS include compiler/stdlib bugs mentioning those subsystems as reproducers; each Cohort 3–5 migration must classify each open shard/row into `compiler_sdk_root_stays` vs `product_root_transfers` using Tracking v2 `component_id` + `root_owner_ref` before transferring.)*

---

## 3. Normative Bug DB, TODO DB & Document Migration Protocol

### 3.1 Tracking Database Rules (Respecting `.csm` Seals & Tracking v2 §9/§10)

1. **Frozen `doc/08_tracking/bug/bug_db.sdn`:** Never edit. Its `xxh3` seal (`bug_db.xxh3_c6768e6d026ab75f.csm`) stays unchanged across all split phases.
2. **Sharded `doc/08_tracking/bug/db/<id>.sdn`:**
   - Classify each matching open/pending/blocked shard by **root cause**:
     - If `component_id` is in `compiler.*`, `runtime.*`, `core_lib.*`, `testing.*`, or `toolchain.*`: **KEEP in `ormastes/simple`**. Add a cross-reference note if its reproducer moved.
     - If `component_id` is product-owned (`apps.*`, `simpleos.*`, etc.): in **Phase 1**, create the corresponding issue/record in `<dest_repo>/doc/08_tracking/bug/` (preserving `<id>`, donor SHA, reproducer/prevention spec refs, and existing receipts). In `ormastes/simple`, update `*_disposition` (`transferred`) / `*_blockers` with `<dest_repo>` URL and reseal `<id>.sdn` to exactly one `.xxh3_*.csm` file. Verify via `scripts/check/check-sdn-crc32-sealed.shs --range`.
3. **Monolithic `todo_db.sdn`, `feature_db.sdn`, `task_db.sdn`:**
   - **Never delete or renumber numeric IDs.**
   - For transferred product-only items, mark the row transferred with destination issue/file URL and new owner in its note/disposition column and reseal the single `.csm` file.
   - Items active in `doc/03_plan/release/1.0.0/plan12_p5_app_linux_qemu_inventory_2026-12-16.sdn` remain governed by `plan12` until either closed per Tracking v2 §9 or explicitly transferred with a replacement cross-repo P5 qualification job.
4. **Destination Repo Tracker Bootstrap:**
   - Every standalone repo receives a minimal `doc/08_tracking/README.md` (linking GitHub Issues and transferred provenance back to `ormastes/simple` commit SHA) so contributors have one unambiguous tracker.

### 3.2 Document Tree (`doc/01_research` .. `doc/10_metrics`) Rules

| `doc/` Category | Disposition During Split |
|---|---|
| `doc/01_research/`, `doc/02_requirements/`, `doc/04_architecture/`, `doc/05_design/`, `doc/07_guide/` (product-only) | **Phase 1:** Copy to destination repo with provenance header (`donor_repo`, `donor_sha`, `donor_path`). **Phase 2:** Replace in `ormastes/simple` with a short pointer doc (or remove if superseded by destination README/Simply). |
| `doc/03_plan/release/**`, `doc/09_report/**`, `doc/10_metrics/**`, compiler/stdlib ADRs | **Stay in `ormastes/simple`** permanently as immutable release/historical evidence; add forward link to destination repo if helpful. |
| `doc/06_spec/**` (generated SSpec manuals) | **Strict 1:1 coupling with `test/**_spec.spl`.** Never delete `doc/06_spec/<rel>_spec.md` while `test/<rel>_spec.spl` remains in tree; move/delete together in Phase 2. Always verify `find doc/06_spec -name '*_spec.spl' | wc -l == 0`. |
| In-directory `PROJECT.md` / `README.md` | **Phase 1:** Add freeze banner to legacy `README.md` and update `PROJECT.md` with handoff receipt. **Phase 2:** Replace directory with redirect `README.md` only. |

---

## 4. Frozen-Migrated-Source CI Checker Design

To prevent accidental edits to migrated/frozen legacy source directories on `release/1.0.0` (and `main`), add a blocking range-scoped gate wired into both local push hooks and the required `Code Idiom & Structural Ratchet Gates` (`fast-gates`) workflow:

1. **Manifest:** `config/check/frozen_migrated_sources.sdn`
   - Columns: `id, prefix, mode, destination_repo, allow_files, handoff_ref`
   - Cohort 1 rows (`phase1_frozen`):
     - `simple-restaurant` -> `examples/06_io/restaurant_webapp` (`allow_files: "README.md PROJECT.md"`)
     - `simple-payment` -> `src/lib/nogc_async_mut/payment` (`allow_files: "README.md PROJECT.md"`)
   - `src/app/nvim_plugin` is intentionally **excluded** until embedded-plugin review reconciles its 3 in-tree-only modules.
2. **Script:** `scripts/check/check-frozen-migrated-sources.shs` (POSIX `sh`, `set -eu`)
   - Supports `--range <BASE..HEAD>`, `--changed <BASE..HEAD>`, `--staged`, `--working`, `--manifest <PATH>`, `--selftest`.
   - Fail-closed (`exit 2` `ERROR`) on non-git CWD, invalid range, or missing/malformed manifest.
   - Refuses `A`/`M`/`T`/`D` under any frozen `<prefix>/` unless path is in `allow_files` (for `A`/`M`) OR every commit in the range touching `<prefix>/` carries trailer `Allow-Frozen-Legacy-Update: <id>`. Never honors an env bypass in CI.
   - `--selftest` exercises all 7 contract cases in a temporary git repo.
3. **CI & Push Wiring:**
   - Add `push-frozen-migrated-sources` (`push`, `true`, `range`, `"sh scripts/check/check-frozen-migrated-sources.shs --range {range}"`, `fast-gates`, `-`) to `config/check/must_check_gates.sdn`.
   - Add exact-match `case` arm in `scripts/check/check-push-must-pass.shs` (`run_manifest_push_gates()`).
   - Verified by `scripts/check/check-guard-wiring.shs`, `scripts/check/check-range-shs-hygiene-push.shs`, and `scripts/check/check-frozen-migrated-sources.shs --selftest`.
   - `required-gates.yml` already sparse-checkouts `config/check` and `scripts/check` and automatically unions all `push_blocking=true` rows into `--tier local` (`fast-gates`).

---

## 5. Concrete Wave Execution Order

1. **Wave 0 (Plan PR):** Land the updated two-phase split plan, this Carbon Review & Replan, and `repo_split_doc_tracking_inventory_2026-12-16.sdn` on `release/1.0.0` so parallel agents share one canonical reference.
2. **Wave 1 (Phase 1 Cohort 1 + CI Guard):**
   - Execute `ormastes/simple-restaurant` Phase 1 adoption PR + `rc-1.0.0-rc.74` proof + legacy freeze.
   - Execute `ormastes/simple-payment` Phase 1 adoption PR + external consumer proof + legacy freeze.
   - Update Neovim pointer doc + embedded-plugin review status.
   - Update `ormastes/simply` catalog (`data/project_groups.sdn`, `data/project_observations.sdn`, `docs/projects.html`).
   - Land `config/check/frozen_migrated_sources.sdn`, `scripts/check/check-frozen-migrated-sources.shs`, `must_check_gates.sdn` + `check-push-must-pass.shs` wiring, Cohort 1 freeze notices, and `repo_split_cohort1_handoff_2026-12-16.sdn` on `release/1.0.0`.
3. **Wave 2 (SDK External-Project Gate + Cohort 2):**
   - Resolve Phase-3b/Stage-4 `SCV-E-ADMISSION` external-repo `native-build` support (so external repos outside `ormastes/simple` can run `simple native-build` directly without `source_inventory.lock`) and deploy Stage-4 full CLI on `linux-aarch64`.
   - Reconcile `simple-erp` and batch small `.gitmodules` trees.
4. **Wave 3 (Phase 2 Cutover for Cohort 1):**
   - After one RC cycle + clean external SDK/consumer proofs + baseline pruning (`use_target_resolves_baseline.txt`, `raw_sffi_unsafe_baseline.tsv`, `unit_manifests/enterprise/simple.sdn`, `carbon_lib_packs.sdn`), open revertible Phase 2 deletion PRs carrying `Allow-Frozen-Legacy-Update: <id>` and switching `frozen_migrated_sources.sdn` rows to `phase2_redirect`.
5. **Promoted Priority Wave (Phase 1 Caret Suite Cohort — `2026-12-16`):**
   - Executed `ormastes/simple-caret-suite` Phase 1 adoption (`main` @ `7ede189701aeff7482726d25ad558dedd13d9767`), `ormastes/simply` PR `#14` catalog update, `rc-1.0.0-rc.74` 6-target SMF compile proofs + deliberate-fail `exit 1`, and `phase1_frozen` entries (`simple-caret-{llm-caret,scv,orchestrator,devhub,dev-server}`) in `config/check/frozen_migrated_sources.sdn`.
   - `src/compiler/80.driver/scv` stays unfrozen in `ormastes/simple`; `plan12` P5-S1/S2/S5 maintenance commits touching frozen paths require `Allow-Frozen-Legacy-Update: <id>` + forward-port until Phase 2 decoupling completes (`repo_split_caret_cohort_handoff_2026-12-16.sdn`).
6. **Remaining Phase 1 Completion Wave (`2026-12-16`):**
   - Reconciled `simple.nvim` (`786d8cc7ee`), `simple-erp` (`6f3c1915cf`), `simple-browser` (`10438938c0`), `simple-ide` (`251a6fc17e` incl. Office), and `simple-os` (`6058f1ef9e`), updated `ormastes/simply` (`PR #15`), and froze all 7 legacy prefixes in `config/check/frozen_migrated_sources.sdn` (14 total frozen prefixes enforced by `push-frozen-migrated-sources`; handoff ledger `repo_split_phase1_remaining_handoff_2026-12-16.sdn`).
