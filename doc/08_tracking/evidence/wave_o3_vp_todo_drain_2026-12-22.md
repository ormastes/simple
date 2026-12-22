# Wave O Lane O3 — Non-OS Verification-Pending TODO Drain Evidence (2026-12-22)

- **Session ID:** `wave-o3-vp-todo-drain`
- **Branch:** `work/rel100-carbon-wave-o3-vp-todo-drain-20261222`
- **Base Commit (`O_BASE`):** `e884b5cb2911625f48d82396a800d86e74ad9ae2` (`release/1.0.0`)
- **Host / Environment ID:** `linux_aarch64_gb10` (Linux aarch64, NVIDIA GB10 GPU)
- **Frozen Seed Binary (`<frozen-seed>`):** `/tmp/wave-o-base-seed` (`sha256: a8f042a865d3ff529da55ac11b299f76e706df66f61d987166fbea1752ef39e1`, `stage=seed`, `execution_mode=interpreter`, `backend=rust_seed`)
- **Cargo Runs / Rust Edits / Bug Shard Edits:** **0** (strictly zero-cargo lane; only `doc/08_tracking/todo/todo_db.sdn`, its single `.csm` seal sidecar, and this evidence file)
- **Shell Script Digests (SHA-256):**
  - `scripts/check/check-sdn-crc32-sealed.shs`: `8b0c0defc7e13f556f9199a14f574e9e927bc55ed15d3a528e28ff04f17118c0`
  - `scripts/check/check-sdn-row-shape.shs`: `6fc5881eb6add47157a704221c084b2d0248bdb78d9772a1f059904f66b85134`
  - `scripts/check/check-tracking-db-unique-ids.shs`: `520240ffaff2abe9bf4ec65a2fc6aa04284360500faef4c1e2d6382da1b47907`
  - `scripts/check/check-todo-seal-sidecar-count.shs`: `5a5d22ebc50c60989ae20aa0a46e76ff42b9b2798bbf4771bcb515b8cdf63c09`
  - `scripts/check/reseal-sdn-crc32.shs`: `4d58909a955834abcaf4c696dcd21fa2c4d801011b7674f48cd2dbb0d85e42e9`
- **Host Tooling & Deployed Binary Status:**
  - `bin/release/` and `bin/release/aarch64-unknown-linux-gnu/simple`: **absent** in `<worktree>`.
  - `<local-renderdoc-build>/bin/renderdoccmd`: **present** (360496 B); `/usr/share/vulkan/icd.d/lvp_icd.json`: **present**.
  - `Xvfb` / `xvfb-run`: **absent** on `PATH` and in local bin; `DISPLAY` unset.

## Summary Table (4 Assigned TODOs: 0 `CLOSED`, 4 `HELD` at `verification_pending`)

| TODO ID | Area | Prio | Applicability | Linked Bug Status (read-only) | Disposition | Live Evidence at `e884b5cb291` | Unsatisfied Criterion / Blocker |
|---|---|---|---|---|---|---|---|
| `#505` | `web_render` | P2 | `environment_specific` | `gui_web_2d_vulkan_renderdoc_blockers_2026-06-23`: `verification_pending` | **HELD** (`verification_pending`) | **6/6 PASS** Simple specs + sh contract PASS (`gui_vulkan_pairwise_mismatch_contract_spec` 4/4, `renderdoc_vulkan_autocapture_spec` 2/2, `gui_renderdoc_pairwise_contract_test.shs` PASS with 3 SKIP lines) | `crit_o3_505_simple_rdc_capture:primary` (`blk_o3_505_stage4_xvfb_rdc`); **plugged false-close `allowed_route_complete` rc=0 hole** |
| `#1309` | `browser` | P3 | `configuration_specific` | `browser_webgpu_js_wasm_spec_perf_2026-06-14`: `verification_pending` | **HELD** (`verification_pending`) | **127/127 PASS** (`webgpu_js_wasm_simple_spec.spl`, ~65s wall, `rc=0`) | `crit_w2b_1309` (`toolchain=self_hosted`, `blk_o3_1309_warmed_self_hosted`) |
| `#1343` | `browser` | P3 | `configuration_specific` | `layout_gpu_semantic_device_boundary_2026-07-31`: `verification_pending` | **HELD** (`verification_pending`) | **5/5 PASS** (`layout_spec.spl` 1/1, `browser_renderer_software_no_gpu_spec.spl` 4/4, `rc=0`) | `s1_w3_l3e_1343_stage4_wpt_shaping:stage4_pure_simple` (`stage4`/`pure_simple`, `blk_o3_1343_stage4_wpt_corpus`) |
| `#1561` | `bug` | P2 | `configuration_specific` | `native_build_cold_init_admission_wall_386s_2026-11-07`: `verification_pending` (`updated_at=2026-12-20`) | **HELD** (`verification_pending`) | **9/9 PASS** (`inventory_root_cache_spec` 4/4, `scv_admission_visibility_leak_regression_spec` 3/3, `scv_snapshot_index_drift_repro_spec` 2/2, `rc=0`) | `crit_todo1561_reopened_bug` (`execution=native`, `stage=stage2`, `blk_o3_1561_stage2_native_wall`) |

## Detailed Live Verification Logs (`e884b5cb2911625f48d82396a800d86e74ad9ae2`)

### `#505` (`web_render`, P2) — Held `verification_pending` (False-Close Hole Plugged)

- `SIMPLE_LIB=src timeout 120 <frozen-seed> test test/03_system/check/gui_vulkan_pairwise_mismatch_contract_spec.spl --mode=interpreter`: **4 total, 4 passed, 0 failed, 0 skipped, 0 blocked, 0 dropped** (`Duration: 7585ms`, `rc=0`).
- `SIMPLE_LIB=src timeout 120 <frozen-seed> test test/03_system/check/renderdoc_vulkan_autocapture_spec.spl --mode=interpreter`: **2 total, 2 passed, 0 failed, 0 skipped, 0 blocked, 0 dropped** (`Duration: 488ms`, `rc=0`).
- `timeout 60 sh test/01_unit/scripts/gui_renderdoc_pairwise_contract_test.shs`: **PASS** (`rc=0`; emitted 3 `SKIP` lines for incomplete GUI/RenderDoc feature coverage status audit, `strict=0`).
- Host check: `<local-renderdoc-build>/bin/renderdoccmd` exists (360496 B) and `/usr/share/vulkan/icd.d/lvp_icd.json` exists, but `Xvfb` is absent on `PATH`, `DISPLAY` is unset, and `bin/release/aarch64-unknown-linux-gnu/simple` is absent.
- **False-close policy hole caught & fixed:** pre-edit `tracking close todo 505 --dry-run` returned `verdict: allowed_route_complete` (`rc=0`) because `todo_acceptance` only held `crit_s2w1l1b_505_rdoc_contracts` (`route_ref=linux_aarch64_gb10_seed`, `policy=specific_env`) and lacked any criterion for `primary` (`provider=renderdoc`, `target_arch=aarch64`).
- Added:
  - `todo_acceptance`: `crit_o3_505_simple_rdc_capture` (`route_ref=primary`, `policy=all_required_routes`)
  - `todo_scope_selectors`: `505, linux_aarch64_gb10_seed, stage, seed` (explicit §9 selector matching `crit_s2w1l1b_505_rdoc_contracts`)
  - `todo_acceptance_receipts`: `rcpt_o3_505_contracts_20261222` (`pass`, `executed_count=6`, `seed`, `interpreter`, `rust_seed`), `rcpt_o3_505_simple_rdc_not_run_20261222` (`not_run`, `executed_count=0`, `stage4`, `native`, `pure_simple`, empty `artifact_digest`)
  - `todo_blockers`: `blk_o3_505_stage4_xvfb_rdc`
- Note: existing `todo_effort` row `est_todo505_remaining` was left untouched (append-only policy; no fabricated estimates).

### `#1309` (`browser`, P3) — Held `verification_pending`

- `SIMPLE_LIB=src timeout 180 <frozen-seed> test test/03_system/app/browser/feature/webgpu_js_wasm_simple_spec.spl --mode=interpreter`: **127 total, 127 passed, 0 failed, 0 skipped, 0 blocked, 0 dropped** (~65s wall, `rc=0`).
- Linked bug `doc/08_tracking/bug/db/browser_webgpu_js_wasm_spec_perf_2026-06-14.sdn` remains `verification_pending`.
- Added:
  - `todo_acceptance`: `crit_o3_1309_seed_spec` (`route_ref=seed_interpreter`, `policy=one_eligible`)
  - `todo_scope_selectors`: `1309, seed_interpreter, stage, seed`
  - `todo_acceptance_receipts`: `rcpt_o3_1309_seed_127_20261222` (`pass`, `executed_count=127`), `rcpt_o3_1309_stage4_not_run_20261222` (`not_run`, `executed_count=0`, `stage4`, `native`, `pure_simple`, empty `artifact_digest`)
  - `todo_blockers`: `blk_o3_1309_warmed_self_hosted`

### `#1343` (`browser`, P3) — Held `verification_pending`

- `SIMPLE_LIB=src timeout 120 <frozen-seed> test test/01_unit/lib/gc_async_mut/gpu/browser_engine/layout_spec.spl --mode=interpreter`: **1 total, 1 passed, 0 failed, 0 skipped, 0 blocked, 0 dropped** (`rc=0`).
- `SIMPLE_LIB=src timeout 120 <frozen-seed> test test/01_unit/lib/gc_async_mut/gpu/browser_engine/browser_renderer_software_no_gpu_spec.spl --mode=interpreter`: **4 total, 4 passed, 0 failed, 0 skipped, 0 blocked, 0 dropped** (`rc=0`).
- Linked bug `doc/08_tracking/bug/db/layout_gpu_semantic_device_boundary_2026-07-31.sdn` remains `verification_pending`.
- Added explicit §9 scope selectors matching every non-empty `route_ref`:
  - `1343, seed_interpreter, stage, seed`
  - `1343, stage4_pure_simple, stage, stage4`
  - `1343, stage4_pure_simple, backend, pure_simple`
- Appended `rcpt_o3_1343_layout_20261222` (`pass`, `executed_count=1`), `rcpt_o3_1343_software_20261222` (`pass`, `executed_count=4`), `rcpt_o3_1343_stage4_not_run_20261222` (`not_run`, `executed_count=0`, `stage4`, `native`, `pure_simple`, empty `artifact_digest`), and `blk_o3_1343_stage4_wpt_corpus`.

### `#1561` (`bug`, P2) — Held `verification_pending`

- `SIMPLE_LIB=src timeout 120 <frozen-seed> test test/01_unit/app/compiler_entrypoint/inventory_root_cache_spec.spl --mode=interpreter`: **4 total, 4 passed, 0 failed, 0 skipped, 0 blocked, 0 dropped** (`rc=0`).
- `SIMPLE_LIB=src timeout 120 <frozen-seed> test test/01_unit/app/compiler_entrypoint/scv_admission_visibility_leak_regression_spec.spl --mode=interpreter`: **3 total, 3 passed, 0 failed, 0 skipped, 0 blocked, 0 dropped** (`rc=0`).
- `SIMPLE_LIB=src timeout 120 <frozen-seed> test test/01_unit/app/compiler_entrypoint/scv_snapshot_index_drift_repro_spec.spl --mode=interpreter`: **2 total, 2 passed, 0 failed, 0 skipped, 0 blocked, 0 dropped** (`rc=0`).
- Linked bug `doc/08_tracking/bug/db/native_build_cold_init_admission_wall_386s_2026-11-07.sdn` remains `verification_pending` (`updated_at=2026-12-20`, untouched).
- Added:
  - `todo_acceptance`: `crit_o3_1561_scv_unit_specs` (`route_ref=seed_interpreter`, `policy=one_eligible`)
  - `todo_scope_selectors`: `1561, seed_interpreter, stage, seed`
  - `todo_acceptance_receipts`: `rcpt_o3_1561_scv_9_20261222` (`pass`, `executed_count=9`), `rcpt_o3_1561_stage2_not_run_20261222` (`not_run`, `executed_count=0`, `stage2`, `native`, `pure_simple`, empty `artifact_digest`)
  - `todo_blockers`: `blk_o3_1561_stage2_native_wall`

## Policy Dry-Run Results (`SIMPLE_LIB=src <frozen-seed> run src/app/tracking/main.spl -- close todo <id> --db doc/08_tracking/todo/todo_db.sdn --dry-run`)

| TODO ID | Pre-Edit Verdict (`RC`) | Post-Edit Verdict (`RC`) | Post-Edit Missing Criteria / Summary |
|---|---|---|---|
| `#505` | `allowed_route_complete` (`0`) **FALSE-CLOSE** | `verification_pending` (`1`) | `crit_o3_505_simple_rdc_capture:primary` |
| `#1309` | `verification_pending` (`1`) | `verification_pending` (`1`) | `crit_w2b_1309` |
| `#1343` | `verification_pending` (`1`) | `verification_pending` (`1`) | `s1_w3_l3e_1343_stage4_wpt_shaping:stage4_pure_simple` |
| `#1561` | `refused_wrong_route` (`1`) | `refused_wrong_route` (`1`) | `wrong_route: expected execution 'native', got 'interpreter'` (`crit_todo1561_reopened_bug`) |

## Seal Sidecar Update

- Resealed via `sh scripts/check/reseal-sdn-crc32.shs doc/08_tracking/todo/todo_db.sdn`:
  `todo_db.xxh3_ae3c636ea3c2a9cd.csm` -> `todo_db.xxh3_8e9c416b515aabe5.csm` (single sidecar, `R100` rename).
