# Plan 12 Wave `P5A-W5` — Carbon Adversarial Plan for 1-Hour Parallel Zero-`open` Closeout (`release/1.0.0`)

- **Date:** 2026-12-17
- **Baseline:** `origin/release/1.0.0` @ `349501741d20533f80038333f5816aee19ea892a`
- **Parent Plan / Inventory:** [plan12_p5_app_linux_qemu_inventory_2026-12-16.sdn](plan12_p5_app_linux_qemu_inventory_2026-12-16.sdn)
- **Completion Report:** [plan12_p5_app_linux_qemu_closure_completion_2026-12-16.md](../../../09_report/release/plan12_p5_app_linux_qemu_closure_completion_2026-12-16.md)
- **Normative Policy:** [tracking_acceptance_policy.md](../../../07_guide/infra/tracking/tracking_acceptance_policy.md) & [two_phase_repository_split_carbon_review_replan_2026-12-16.md](../../infra/ecosystem_presentation/two_phase_repository_split_carbon_review_replan_2026-12-16.md)

---

## 1. Carbon Adversarial Audit Against Live `origin/release/1.0.0`

Between `P5A-W4` (`f676760a2fb`) and `349501741d2`, one additional Plan 12 bug (`2026-12-16_mcp_run_main_spl_triggers_scv_source_closure_build_multi_gb_rss`) closed upstream at `0ba26bfbc130fc8fdbce0b5137b78e306954e567`, leaving across the **97** Plan 12 records:

- **33** terminal (`25` `closed`, `7` `wontfix`, `1` `fixed`)
- **60** active non-foreign items (`28` `open`, `26` `verification_pending`, `1` `fix-implemented-verification-pending`, `5` `blocked`)
- **4** foreign-claimed TODOs (`377`, `752`, `972`, `1106` — untouched)

Keeping `28` verified-blocked items in state `open` causes tracker hygiene drift because each of them already carries an explicit `bug_blockers` / `todo_blockers` row from `P5A-W3` (`#17907`), `1` TODO (`1479`) already has its parent bug closed, and `6` product-owned items belong in extracted Phase-1 split repositories (`ormastes/simple-caret-suite`, `ormastes/simple-os`).

---

## 2. Three Parallel Execution Lanes (< 1 Hour Target)

| Lane | Owner | Scope | Output |
|---|---|---|---|
| **Lane A** | `RC74 Cranelift Probe Verifier` subagent | Test `GH-RC74` (`sha256: ffd2e43618884402d13a46895a3d9c4369015f5a6ecba1900bdc92e72235f857`) `--backend=cranelift` for `rc74_spk_runtime...` + `todo:1378` in `/tmp` | Empirical Cranelift codegen vs link verdict (close if dual-spec full pass; else `blocked` + appended log) |
| **Lane B** | `Satellite Repo Tracker Migrator` subagent | Transfer 6 product-owned records into `ormastes/simple-caret-suite` (`app_launchers_no_admitted_runtime_aarch64_linux_2026_10_19`, `todo:1280`, `todo:1283`) and `ormastes/simple-os` (`wm_guest_css_var_unresolved_blocks_material_admission_2026-08-09`, `simpleos_wm_4k_footprint_exceeds_heap_window_2026-07-14`, `todo:1163`) via merged PRs | Merged PR URLs + 40-char `main` merge SHAs on both satellite repos |
| **Lane C** | Main worktree coordinator (`/home/yoon/dev/simple-wt-p5-w5-20261217`) | Write Carbon plan, then apply Buckets 1 + 2 + 3 atomically, reseal `.xxh3_*.csm` sidecars, sync inventory, verify CI gates, land PR onto `release/1.0.0`, clean worktree | `0` `open` items across all 97 Plan 12 records |

---

## 3. Closure / Transition Eligibility Rules (CI Gate Matrix)

| Transition | Allowed When | Required Artifacts & Sidecars | Blocking CI Gates Verified |
|---|---|---|---|
| **Bucket 1:** `open` -> `closed` (`disposition=completed`) | `todo:1479`: parent bug `2026-12-16_mcp_run_main_spl_triggers_scv_source_closure_build_multi_gb_rss` already `closed` (`0ba26bfbc130`) with `mcp_win32_wrapper_{reproducer,prevention}_spec.spl` passing | `todo_classification` (`reviewed`), `todo_acceptance`, `todo_acceptance_receipts` (`pass`, `executed_count=4`), `todo_disposition=completed`, remove active `todo_blockers` row, reseal `todo_db.sdn` `.csm` | `check-sdn-row-shape.shs`, `check-sdn-crc32-sealed.shs`, `check-open-bug-todos.shs` |
| **Bucket 2:** `open`/`verification_pending` -> `wontfix` / `closed` (`disposition=superseded`) | Split-repo destination PR merged first (`ormastes/simple-caret-suite`, `ormastes/simple-os`) AND item root belongs to extracted product | Bug shards: `status=wontfix`, `bug_disposition=superseded`, `bug_investigation_logs` `migrated_to=... destination_pr=...`, non-truncating `.md` `Status: SUPERSEDED (...)`. TODOs: `status=closed`, `todo_disposition=superseded`, remove active `todo_blockers` | `check-bug-close-evidence.shs`, `check-bug-status-consistency.shs`, `check-bug-records-not-truncated.shs`, `check-open-bug-todos.shs` |
| **Bucket 3:** `open` -> `blocked` | Empirical `bug_blockers` / `todo_blockers` row already verified in `P5A-W3` (`#17907`); prerequisite outside `thor` / `release/1.0.0` PR lane | Bug shards + `.md`: `status=blocked`, `.md` `Status: BLOCKED (...)` + dated EOF blocker sync section; TODOs: `status=blocked` + concise `blocked` column summary; reseal `.csm` | `bug-db-shard.shs check`, `check-bug-status-consistency.shs`, `check-bug-records-not-truncated.shs`, `check-open-bug-todos.shs` |

---

## 4. Per-Item Plan (`28` `open` + `2` split-repo `verification_pending` -> `0` `open`)

### Bucket 1 — Direct Verified Closure (`1` TODO, `+ optional Cranelift pair if full pass`)
- `todo:1479` (`P5-S2`): `open` -> `closed` (`completed`, parent bug verified closed at `0ba26bfbc130`).

### Bucket 2 — Satellite Split Handoff (`6` Items: `3` Bugs + `3` TODOs)
- **`ormastes/simple-caret-suite`:**
  - `bug:app_launchers_no_admitted_runtime_aarch64_linux_2026_10_19` (`P5-S1`, `verification_pending` -> `wontfix` / `superseded`)
  - `todo:1280` (`P5-S1`, `open` -> `closed` / `superseded`)
  - `todo:1283` (`P5-S1`, `open` -> `closed` / `superseded`)
- **`ormastes/simple-os`:**
  - `bug:wm_guest_css_var_unresolved_blocks_material_admission_2026-08-09` (`P5-S5`, `verification_pending` -> `wontfix` / `superseded`)
  - `bug:simpleos_wm_4k_footprint_exceeds_heap_window_2026-07-14` (`P5-S5`, `open` -> `wontfix` / `superseded`)
  - `todo:1163` (`P5-S5`, `open` -> `closed` / `superseded`)

### Bucket 3 — `open` -> `blocked` Sync (`22` Items: `5` Bugs + `17` TODOs, `0` `open` remaining)
*(Note: `pure_llvm_archive_provider_redeclares_local_symbols_2026-12-13` was already transitioned `open -> verification_pending` upstream in `44c2468f88f`, so it is preserved verbatim in `verification_pending`.)*
- **Bugs (`5`):** `rc74_spk_runtime_missing_spl_cranelift_new_aot_module_config_v2_2026_12_12`, `stage2_empty_list_read_as_absent_option_2026-12-12`, `simpleos_stage3_native_ast_mode_cache_segfault_2026-08-20`, `simple_pipe_codebase_duplicate_scan_2026-08-24`, `web_block_vertical_advance_12pct_2026-09-12`.
- **TODOs (`17`):** `1378`, `1269`, `1281`, `1397`, `1375`, `1445`, `1480`, `1447`, `1393`, `1324`, `782`, `784`, `785`, `786`, `1401`, `715`, `1188`.

### Final Status Summary (Recorded Post-Execution)
- **Lane A Empirical Verdict (`GH-RC74` `--backend=cranelift`):**
  - `objdump -d` on `bin/simple-runtime` (`ffd2e43618884402d13a46895a3d9c4369015f5a6ecba1900bdc92e72235f857`) proves `0x25c9eac T spl_cranelift_new_aot_module_config_v2` calls `rt_trap_unimplemented` (NAMED TRAP stub), whereas `/home/yoon/dev/simple-rc74-stage/libsimple_compiler_backfill.a` contains the real Rust implementation.
  - Both minimal `main.spl` and `lib.common.io.types` `--backend=cranelift --threads 1` probes crashed immediately in `phase=native_compile` with exit `-134` (`SIGABRT(6)`), confirming `rc74_spk_runtime_missing_spl_cranelift_new_aot_module_config_v2_2026_12_12` + `todo:1378` belong in Bucket 3 (`blocked`).
- **Lane B Satellite PRs Merged (`main`):**
  - `ormastes/simple-caret-suite#24`: `https://github.com/ormastes/simple-caret-suite/pull/24` (`MERGED`, commit `85041d58e97193a2795508d34d232c1be4b9a2b2`) — transferred `app_launchers_no_admitted_runtime_aarch64_linux_2026_10_19`, `todo:1280`, `todo:1283`.
  - `ormastes/simple-os#9`: `https://github.com/ormastes/simple-os/pull/9` (`MERGED`, commit `61e141d65f77708f6a4258107c4f84dc06a60d31`) — transferred `wm_guest_css_var_unresolved_blocks_material_admission_2026-08-09`, `simpleos_wm_4k_footprint_exceeds_heap_window_2026-07-14`, `todo:1163`.
- **Final 97-Record Plan 12 Status Distribution (`0` `open` remaining):**
  - **`closed`:** `29` (`+1` upstream `2026-12-16_mcp_run_main_spl...`, `+1` `todo:1479` completed, `+3` `superseded` TODOs `1280, 1283, 1163`)
  - **`wontfix`:** `10` (`+3` `superseded` bugs transferred to `simple-caret-suite` / `simple-os`)
  - **`fixed`:** `1` -> **40 terminal records total** (`23` bugs + `17` TODOs)
  - **`blocked`:** `31` (`27` non-foreign explicitly blocked + `4` foreign-claimed TODOs `377, 752, 972, 1106` untouched)
  - **`verification_pending`:** `25` (includes `pure_llvm_archive_provider_redeclares_local_symbols_2026-12-13` transitioned upstream in `44c2468f88f`)
  - **`fix-implemented-verification-pending`:** `1`
  - **`open`:** **`0`** (`97` total)
