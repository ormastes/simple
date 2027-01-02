# macOS `release/1.0.0` Verification & Closure Handover (Wave 2 to Wave 4)

**Date:** 2027-01-01
**Status:** Open — Wave 1 also transferred (originating Stage 2 admission REJECTED on 17h timeout, 2027-01-01). Start from [macos_release_1_0_0_wave1_to_wave4_handover_2027-01-02.md](macos_release_1_0_0_wave1_to_wave4_handover_2027-01-02.md); sections 2 to 4 below describe the superseded state.
**Target Branch:** `release/1.0.0` (originating Stage 1/2 source SHA: `9c0942db532b32bba7c4fcaaef4743b5d6adc4c8`)
**Scope:** Transfer remaining macOS `aarch64-apple-darwin` verification, closure, and RC qualification work to the remote Apple Silicon Mac SDK-CI host (`scripts/ci/macos-arm64-ci.shs`, `config/ci/macos_arm64_ci.sdn`, `doc/03_plan/infra/macos_arm64_ci_plan_2027-01-01.md`) **without repeating Phase 1 (Rust seed) or Phase 2 (Stage 2 compiler)**.

---

## 1. Completed Prerequisites Already Merged on `release/1.0.0`

- **PR `#22437`** (`93e54b20242`): Fixed `check-macos-gui-live-window-evidence.shs:456`, `gui-run.shs` portable `sed` plist escaping + conditional `LSEnvironment`, and `macos_gui_run_contract_test.shs`.
- **PR `#22462`** (`3fabe13a90a`): Fixed P0 transient-scope UAF in `expr_call_return_v1.spl` + `transient_owner.spl`.
- **PR `#22492`** (`2584770bc07`): Fixed MoltenVK 1.4.1 portability (`cold_avail=1 init_rc=0 device=Apple M4`) + `test_runner_bounded_output_contract_spec.spl` (14/14 PASS).
- **PR `#22542`** (`29ceb1a3fa8`): Fixed P0 `rt_pointer_hash` clustering + `rt_transient_raw_scope_end` fast detach (24/24 C selfchecks PASS).
- **PR `#22622`** (`2110e6ac12f`): Fixed O(N^3) `m6_collect_dead_store_sites_in_block_v1` + O(N^2) `MirBuilder.current_block_is_dead()` + `transient_owner.spl` root promotion.
- **PR `#22830`** (`9c0942db532b`): Fixed fatal Stage 2 HIR lowering error (`StmtKind.Pass` / bare `Break`/`Continue`) in `src/compiler/20.hir/hir_lowering/module_surface_declarations.spl:1485`.
- **PR `#22854`** (`7b70cd59ae6` merge, commit `7921b7ac86d`):
  - `scripts/check/build-macos-gpu-2d-live-native.shs`: added `MACOS_GPU_STAGE3_OUTPUT_ROOT` and `MACOS_GPU_BOOTSTRAP_ROOT` plain POSIX overrides in `resolve_compiler()` and `verify_manifest()` (use canonical physical paths with no trailing slash).
  - `scripts/check/check-macos-gui-live-window-evidence.shs`: on macOS when `SIMPLE_NATIVE_BUILD_TARGET` is unset, compiles the SMF validation artifact with ELF64 `object_image` target (`SIMPLE_GUI_LIVE_SMF_TARGET`, default `x86_64-unknown-linux-gnu`) while macOS launches `SAMPLE_SPL` directly in interpreter mode.
  - `test/03_system/gui/macos_gui_live_window_evidence_spec.spl`: updated 4 stale `main.spl` assertions (`lines 238, 286, 312, 365`) to `live_window.spl`.
- **MacOS SDK CI entry point** (merged on `release/1.0.0`): `scripts/ci/macos-arm64-ci.shs`, `config/ci/macos_arm64_ci.sdn` (`macos_deployment_target: 15.0`), `.github/workflows/macos-arm64-ci.yml`, `doc/03_plan/infra/macos_arm64_ci_plan_2027-01-01.md`.

---

## 2. Originating Mac Active State (Wave 1)

- **Host:** Apple M4, 24 GB RAM, macOS 26.5 (`aarch64-apple-darwin`).
- **Frozen Build Worktree:** `/Users/ormastes/work/rel100-web-2d-layering` detached at `9c0942db532b32bba7c4fcaaef4743b5d6adc4c8` (owns `build/bootstrap-rel100/`).
- **Stage 1 (Rust seed):** **DONE** (9m17s).
- **Stage 2 (pure-Simple compiler):** **DONE** (1h40m28s, `stage2-admitted/simple` `277,250,664` B, `candidate_sha256=6693c0e822027c4cef990762e9d385bcfd3b4dd20bc9d6e731e9347890dd18f3`, `runtime_snapshot_sha256=7a2389af59f2b4094f02d1ebfeea9449bdd7f53df3458b23363f41dc1d007489`, `probe_exit=0`).
- **Stage 2 Admission (`admit-built-stage2-compiler-tests.shs`):** **RUNNING** (at 8h37m elapsed: **0 errors**, `s2_o=897`, `s2_spab=3419` / `4733`, `235` `codegen-pool` batches complete, active worker RSS `3.74 GiB`, free disk `125 GiB`).
- **Pinned toolchain (`tool-authority-before.txt`):** `llvm/23.1.1_1`, `lld/23.1.1`, Rust `nightly-2026-09-15-aarch64-apple-darwin`, `MACOSX_DEPLOYMENT_TARGET=15.0`.

---

## 3. Critical Cross-Host Binary Portability Constraint

`scripts/bootstrap/resume-stage3-from-admitted.sh` (`lines 682-690`) enforces byte-for-byte `cmp -s` on three immutable originating-host records both **before and after** Stage 3 compiles:
- `source-inputs-before.txt`
- `git-state-before.env` (`head=9c0942db532b32bba7c4fcaaef4743b5d6adc4c8`)
- `tool-authority-before.txt` (exact Homebrew Cellar paths `/opt/homebrew/Cellar/llvm/23.1.1_1`, `lld/23.1.1`, rustup/objcopy paths and SHAs)

`scripts/check/build-macos-gpu-2d-live-native.shs` (`#325` and Vulkan) also calls `bootstrap_stage3_verify_manifest`, which binds `provenance.env` and `authority-map.env` to the building host's `bootstrap_root` and `${stage3_output_root}.lock`.

Because of this constraint, choose **one** explicit handoff boundary before uploading:

| Option | Originating Mac Runs | Uploaded GitHub Artifact | Remote SDK-CI Mac Runs | Tradeoff |
|---|---|---|---|---|
| **Option A (Recommended)** | Wave 1 (`task-8492`) + Wave 2 (`1x Stage 3 resume --jobs=1` + `ZeroKind` + `todo320` SCV) | Portable **Stage 3 compiler + `stage2-runtime-authority` (`libsimple_compiler_backfill.a`, `libsimple_runtime.a`)** + receipts/SHAs | Wave 3 (Stage 4 slim + Stage 4 full-CLI + specs/Aqua) + Wave 4 (V3/V4 + RC + CI) | Zero Phase 1/2/3 repeat on remote Mac; Stage 3 `provenance.env` already verified. Note: run `#325` / Vulkan `build-macos-gpu-2d-live-native.shs` either on the Stage-3 building Mac or against the remote Mac's own SDK-CI Stage 3. |
| **Option B** | Wave 1 only (`task-8492`) | **`stage2-admitted/simple` + `stage2-runtime-authority` + `stage2-*.env` receipts** | Wave 2 + Wave 3 + Wave 4 | Frees originating Mac sooner, **but** strict `resume-stage3-from-admitted.sh` refuses to run on a host whose paths/Cellar versions/SHA differ; remote Mac can still use `stage2-admitted/simple` directly for `native-build` / SDK builds or produce its own admitted Stage 2/3 locally. |

---

## 4. GitHub Handoff Artifact Slot (Populate After Approved Upload)

| Field | Value |
|---|---|
| `handoff_boundary` | `PENDING_CONFIRMATION (Option A or Option B)` |
| `release_tag` | `PENDING_UPLOAD` |
| `asset_name` | `PENDING_UPLOAD` |
| `asset_url` | `PENDING_UPLOAD` |
| `asset_sha256` | `PENDING_UPLOAD` |
| `source_sha` | `9c0942db532b32bba7c4fcaaef4743b5d6adc4c8` |
| `stage_level` | `PENDING_UPLOAD (stage2-admitted or stage3)` |
| `deployment_target` | `15.0` |
| `contents` | `PENDING_UPLOAD (compiler binary + runtime-artifacts/ + receipts)` |

> **Publication Gate:** Do **NOT** create or upload any GitHub release, prerelease, or tag without explicit owner approval of the exact tag and asset list.

---

## 5. Complete Remaining macOS Inventory (18 Items: 0 Open, 18 `verification_pending`)

*(Note: `TODO #320` and `TODO #1493` are already `completed`/`closed` on `release/1.0.0`. `#320`'s RSS gate moved into `todo320_qualify_macos_jobs_8_below_1000000000_2026-12-31`.)*

| Wave | Kind | ID | Sev | Scope / Gate |
|---|---|---|---|---|
| **Wave 1** | Bug | `stage2_matrix_hir_worker_crash_and_internal_timeout_24gb_macos_2026-12-16` | P1 | Running on originating Mac (`task-8492`); flip `rcpt_mac_stage2_cli_build_timeout_20261223` `fail` -> `stale` on close |
| **Wave 2** | Bug | `stage3_macos_full_graph_hir_sigsegv_2026_09_21` | P0 | Stage 3 `--jobs=1` full-graph HIR resume reaches completion |
| **Wave 2** | Bug | `todo320_qualify_macos_jobs_8_below_1000000000_2026-12-31` | P0 | `compile_source_inventory_resource_profile_spec.spl` + `compile_source_inventory_cold_spec.spl` `< 1,000,000,000` B peak RSS (`SIMPLE_NATIVE_BUILD_THREADS=1`) |
| **Wave 2** | Bug | `stage3_resume_darwin_rss_cap_and_self_count_admission_traps_2026-11-13` | P2 | Stage 3 resume under default Darwin cap (`max(11 GiB, RAM/3)`) with cap/session env vars unset |
| **Wave 2** | Bug | `stage3_selfhost_zerokind_compile_specialized_template_release_macos_2026-09-05` | P3 | `ZeroKind=0`, `phase5:mode_dispatch>=1`, ZeroKind unit specs |
| **Wave 2** | Bug | `bootstrap_macos_blocked_seed_compile_and_linux_only_stage3_authority_2026-09-06` | P3 | Stage 3 `provenance.env` + `authority-map.env` manifest verification (5/6 criteria already `pass`) |
| **Wave 3** | TODO | `#325` | P3 | `build-macos-gpu-2d-live-native.shs --build metal`, `check-metal-generated-2d-readback.shs` (19/19 portable contracts already `pass`) |
| **Wave 3** | Bug | `macos_vulkan_2d_vector_font_empty_batch_native_fault_2026-07-26` | P2 | `crit_font_guards` (`font_empty_batch_fail_closed_spec.spl` + `host_compositor_empty_batch_guard_spec.spl`) + `crit_vulkan_native_item8` (`vulkan_font_empty_batch_native_probe_spec.spl --mode=native` on MoltenVK 1.4.1) + `check-macos-vulkan-2d-live-evidence.shs` (seed readback 4/4 `pass`; 0 receipts currently recorded on shard) |
| **Wave 3** | Bug | `native_backend_spec_compile_killed_wall_timeout_macos_2026-10-30` | P2 | Stage 4 `test/02_integration/app/test_runner_native_backend_spec.spl --mode=interpreter` (2/2 inside default test deadline, no unbound extern `malloc`/`rt_random_hex`) + `test/01_unit/app/test_runner_bounded_output_contract_spec.spl` |
| **Wave 3** | Bug | `gui_web_2d_retained_metal_simd_wm_perf_evidence_gap_2026-07-06` | P2 | `check-wm-retained-web2d-perf-evidence.shs` live Metal hosted WM capture |
| **Wave 3** | TODO | `#1330` | P3 | Stage 4 full-composition (`--composition default`) + slim CLI `otool -L` / `otool -l` + `macos-arm64-ci.shs check-binary` + 30-sample `--version`/`--help` startup (companion `configuration_specific` bug shard `full_cli_static_fast_path_link_closure_2026-09-03.sdn` is also `verification_pending`, with 0 `bug_acceptance` rows and no `close_evidence` row yet) |
| **Wave 3** | TODO | `#342` | P2 | Stage 4 `profile_switchable_cli_feedback_it_spec.spl` + `item07_containers_spec.spl` (conditional closure on shared `blk_342_shared_todo_341` / `#341`) |
| **Wave 3** | Bug | `gui_winit_window_not_registered_window_server_2026-07-06` | P2 (`common`) | `macos_smf_dynlib_evidence.spl` + `check-macos-gui-live-window-evidence.shs` + `macos_gui_live_window_evidence_spec.spl` |
| **Wave 3** | TODO | `#1337` | P2 (`common`) | Pairs with `gui_winit_window_not_registered_window_server_2026-07-06` (Aqua click/drag proof) |
| **Wave 4** | TODO | `#1103` | P1 | 11-binary `core-host-slim` RC + V1-V5 + 4-cell perf matrix + user-approved RC publish (needs `todo_acceptance` rows added) |
| **Wave 4** | TODO | `#960` | P1 | `.github/workflows/macos-arm64-p4-ci.yml` `qualified=true`, `p4a-debug-spy` + `p4b-release` green + `test/01_unit/compiler/backend/macho_internal_linker_darwin_flags_xray_spec.spl` + `test/01_unit/lib/xray/xray_darwin_dynlib_spy_spec.spl` |
| **Blocked** | Bug | `macos_full_cli_gui_admission_process_proof_2026-07-27` | P3 | **Externally blocked:** `security find-identity -v -p codesigning` reports 0 valid identities (no Apple Developer ES cert) |
| **Blocked** | TODO | `#1347` | P3 | **Externally blocked:** pairs with `macos_full_cli_gui_admission_process_proof_2026-07-27` |

*(Multi-platform items mentioning macOS remain outside macOS-only scope.)*

---

## 6. Carbon-Audited Execution Runbook for Remote Mac

> **Global Rules:** Prefix all `git`/`gh` commands with `env -u GITHUB_TOKEN -u GH_TOKEN`. Zero `.py`/`python3`, zero `curl`/`wget`, zero inline HTTP, `file -> obj` only (never phased HIR/MIR/OBJ or `--compile-mode=shard`), max 1 heavy compiler build at a time, zero literal at-sign characters in commits/PRs/SDN notes. Export `MACOSX_DEPLOYMENT_TARGET=15.0` for all Stage 4 and RC builds (aligns with `config/ci/macos_arm64_ci.sdn` and GitHub `macos-15` runners).

### Wave 2 (Stage 3 Resume + ZeroKind + `todo320` SCV)
*(Run on the Stage-2 building host under Option A; requires matching frozen source/git/tool snapshots.)*
```sh
cd "$FROZEN_BUILD_ROOT"
memory_pressure -Q

STAGE3_RECEIPT=/tmp/stage3-rel100-planner.receipt.sdn
sh scripts/bootstrap/bootstrap-from-scratch.sh --plan-only --target=//bootstrap:stage3 --emit-receipt="$STAGE3_RECEIPT"

env -u SIMPLE_BOOTSTRAP_PROCESS_TREE_RSS_CAP_KIB \
    -u SIMPLE_BOOTSTRAP_SESSION_ID \
    -u SIMPLE_BOOTSTRAP_SESSION_EXEC \
    -u SIMPLE_BOOTSTRAP_RSS_CAP_MODE \
    SIMPLE_BUILD_MEMORY_RESERVE_BYTES=4294967296 \
    caffeinate -is sh scripts/bootstrap/bootstrap-from-scratch.sh \
      --resume-stage3-from-admitted="$STAGE2_OUT_DIR" \
      --bootstrap-receipt="$STAGE3_RECEIPT" \
      --jobs=1

STAGE3_BIN="$STAGE2_OUT_DIR/stage3/aarch64-apple-darwin/simple"

SIMPLE_LIB=src "$STAGE3_BIN" test \
  test/01_unit/compiler/bootstrap/zerokind_nil_optional_aggregate_invariant_spec.spl \
  test/01_unit/compiler/bootstrap/aggregate_block_copy_nil_passthrough_source_contract_spec.spl \
  test/01_unit/compiler/bootstrap/nil_optional_aggregate_copy_macos_spec.spl

SCV_PROFILE_COMPILER="$STAGE2_OUT_DIR/stage2/aarch64-apple-darwin/simple" \
SIMPLE_NATIVE_BUILD_THREADS=1 \
SIMPLE_LIB=src "$STAGE3_BIN" test \
  test/05_perf/scv/compile_source_inventory_resource_profile_spec.spl \
  test/01_unit/lib/scv/compile_source_inventory_cold_spec.spl
```
Notes:
- `--jobs=1` is mandatory on 24 GB Darwin (`memory-admission.shs` rejects `--jobs >= 2` below 34.3 GiB and Darwin lacks numeric `available_kib`).
- `SIMPLE_NATIVE_BUILD_THREADS=1` prevents 7 parallel `llc` workers from exceeding `1,000,000,000` B RSS during `compile_source_inventory_resource_profile_spec.spl`.

### Wave 3 (Stage 4 Slim + Stage 4 Full-CLI + GPU/Native/Aqua)
```sh
cd /path/to/simple-release-1.0.0
export MACOSX_DEPLOYMENT_TARGET=15.0
# Set STAGE3_BIN and RUNTIME_DIR from the downloaded handoff artifact (or local Stage 3).
# For macOS SDK-CI alignment check:
sh scripts/ci/macos-arm64-ci.shs policy-deployment-target

# 1. Stage 4/5/7 core-host-slim (reused for Wave 4 RC) + V1 verify gate
caffeinate -is sh scripts/bootstrap/bootstrap.shs \
  --from=4 --to=5 --with-p7 --verify \
  --p3b-bin="$STAGE3_BIN" \
  --runtime-path="$RUNTIME_DIR" \
  --composition=core-host-slim \
  --output=build/bootstrap-stage4-slim
STAGE4_SLIM=build/bootstrap-stage4-slim/phase7/simple

# 2. Stage 4 full-CLI (--composition default) for #1330
caffeinate -is sh scripts/release/native-platform-rc.shs \
  --platform darwin-arm64 \
  --compiler "$STAGE3_BIN" \
  --phase 4 \
  --composition default \
  --variant release \
  --backends none \
  --out build/stage4-full-cli
STAGE4_FULL=build/stage4-full-cli/bin/simple

# 3. #1330 Mach-O audit + SDK-CI binary check + 30-sample startup harness on BOTH Stage 4 binaries
otool -L "$STAGE4_SLIM" "$STAGE4_FULL"
otool -l "$STAGE4_SLIM" "$STAGE4_FULL"
sh scripts/ci/macos-arm64-ci.shs check-binary "$STAGE4_SLIM" --profile release
sh scripts/ci/macos-arm64-ci.shs check-binary "$STAGE4_FULL" --profile release
# Collect 30 /usr/bin/time -lp samples each for --version and --help on both binaries.

# 4. #325 (Metal readback) & Vulkan (canonical physical paths, NO trailing slash)
# Ensure build/sffi/{libspl_winit.dylib,libspl_metal.dylib,libsimple_gpu_vulkan.dylib} exist.
# Export both overrides so check-metal-generated-2d-readback.shs and check-macos-vulkan-2d-live-evidence.shs
# inherit them when calling build-macos-gpu-2d-live-native.shs --verify.
export MACOS_GPU_BOOTSTRAP_ROOT="$STAGE3_BOOTSTRAP_ROOT"
export MACOS_GPU_STAGE3_OUTPUT_ROOT="$STAGE3_OUT_DIR"
sh scripts/check/build-macos-gpu-2d-live-native.shs --build metal
sh scripts/check/build-macos-gpu-2d-live-native.shs --build vulkan
sh scripts/check/check-metal-generated-2d-readback.shs
# Live Vulkan 2D harness (leave VK_ICD_FILENAMES unset; wrapper enforces canonical MoltenVK ICD itself)
env -u VK_ICD_FILENAMES sh scripts/check/check-macos-vulkan-2d-live-evidence.shs
# Registered bug acceptance specs for macos_vulkan_2d_vector_font_empty_batch_native_fault_2026-07-26:
SIMPLE_LIB=src "$STAGE4_SLIM" test \
  test/01_unit/lib/gpu/engine2d/font_empty_batch_fail_closed_spec.spl \
  test/01_unit/os/compositor/host_compositor_empty_batch_guard_spec.spl
VK_ICD_FILENAMES=/opt/homebrew/etc/vulkan/icd.d/MoltenVK_icd.json \
SIMPLE_LIB=src "$STAGE4_SLIM" test \
  test/01_unit/lib/gpu/engine2d/vulkan_font_empty_batch_native_probe_spec.spl --mode=native

# 5. Test-runner native backend (Stage 4 --mode=interpreter inside default deadline + bounded output contract), WM retained Metal perf, #342 (+ #341 check)
SIMPLE_LIB=src /usr/bin/time -lp "$STAGE4_SLIM" test \
  test/02_integration/app/test_runner_native_backend_spec.spl --mode=interpreter
SIMPLE_LIB=src "$STAGE4_SLIM" test \
  test/01_unit/app/test_runner_bounded_output_contract_spec.spl --mode=interpreter
SIMPLE_BIN="$STAGE4_SLIM" sh scripts/check/check-wm-retained-web2d-perf-evidence.shs
SIMPLE_NO_BOOTSTRAP_DELEGATE=1 SIMPLE_BIN="$STAGE4_SLIM" SIMPLE_LIB=src \
  "$STAGE4_SLIM" test \
  test/02_integration/compiler/profile_switchable_cli_feedback_it_spec.spl \
  test/03_system/seven_items_pending/item07_containers_spec.spl

# 6. Aqua live WindowServer + SMF dynlib evidence (gui_winit... + #1337)
SIMPLE_LIB=src "$STAGE4_SLIM" run src/app/gui_perf/macos_smf_dynlib_evidence.spl
sh test/01_unit/scripts/macos_gui_live_window_evidence_contract_test.shs
SIMPLE_BIN="$STAGE4_SLIM" sh scripts/check/check-macos-gui-live-window-evidence.shs
SIMPLE_BIN="$STAGE4_SLIM" SIMPLE_LIB=src "$STAGE4_SLIM" test \
  test/01_unit/scripts/macos_gui_live_window_gate_source_spec.spl \
  test/03_system/gui/macos_gui_live_window_evidence_spec.spl
```

### Wave 4 (`#1103` & `#960` — Stop for Explicit Owner Approval Before RC Publish)
1. **V3 4-cell perf matrix** (`/usr/bin/time -lp`, peak RSS `< 2,147,483,648` B, `<= 2.0x` Linux arm64 median):
   - `test/01_unit/lib/nogc_async_mut/mcp/dispatch_spec.spl` (`--mode=interpreter` and `--mode=native`)
   - `test/01_unit/compiler/mir_opt/dead_code_spec.spl` (`--mode=interpreter` and `--mode=native`; companion DCE validation spec: `test/01_unit/compiler/mir/dce_translation_validation_spec.spl`)
2. **V4 RC tarball** (`MACOSX_DEPLOYMENT_TARGET=15.0`, `--variant both`):
   - Must include `bin/simple`, `bin/simple-debug`, `lib/libbackend_c-aarch64-apple-darwin-v1.dylib`, and **`runtime-artifacts/libsimple_compiler_backfill.a` + `runtime-artifacts/libsimple_runtime.a`**.
   - Run the 3 `resolve-rc` probes locally before upload: `--xray` (`___simple_darwin_xray_*` + `__xray_fn_slots`), `--emit-shared` on `src/plugins/backend_c/provider_entry.spl`, and 7-root `--xray-startup-consumer` negative probe (`XRAY-E-STARTUP-CONSUMER`).
   - Run `SIMPLE_LIB=src "$STAGE4_SLIM" test test/01_unit/compiler/backend/macho_internal_linker_darwin_flags_xray_spec.spl test/01_unit/lib/xray/xray_darwin_dynlib_spy_spec.spl`.
3. **Owner approval gate:** Ask owner for explicit approval before creating/publishing the GitHub `darwin-arm64` RC prerelease/tag.
4. After publication:
   - Verify `sh scripts/release/deploy-gh-rc-local.shs`.
   - Trigger `.github/workflows/macos-arm64-p4-ci.yml` and verify `resolve-rc` emits `qualified=true` and **both** `p4a-debug-spy` and `p4b-release` finish green.
   - In `doc/08_tracking/todo/todo_db.sdn`, add `todo_acceptance` rows on `#1103` (`crit_1103_slim_rc_v1_v5`, `crit_1103_4cell_perf_matrix`, `crit_1103_gh_rc_publish`), record passing `todo_acceptance_receipts` + `todo_disposition` rows for `#1103` and `#960`'s existing `crit_960_macos_p4_ci` (neither `#1103` nor `#960` has any `todo_blockers` rows), and close `#1103` and `#960`.

---

## 7. Mandatory Tracking v2 Closure Gate Checklist (Every PR onto `release/1.0.0`)

1. Flip contradictory historical `fail` receipts to `stale` (e.g., `rcpt_mac_stage2_cli_build_timeout_20261223` on `stage2_matrix_hir_worker_crash_and_internal_timeout_24gb_macos_2026-12-16`).
2. Add missing `close_evidence reproducer=<path>_spec.spl prevention=<path>_spec.spl` log rows to the 4 shards that lack them:
   - `stage2_matrix_hir_worker_crash_and_internal_timeout_24gb_macos_2026-12-16`: `reproducer=test/01_unit/app/cli/worker_hir_owner_v1_spec.spl prevention=test/01_unit/app/cli/hir_worker_deadline_exit_code_spec.spl`
   - `todo320_qualify_macos_jobs_8_below_1000000000_2026-12-31`: `reproducer=test/05_perf/scv/compile_source_inventory_resource_profile_spec.spl prevention=test/01_unit/lib/scv/compile_source_inventory_cold_spec.spl`
   - `gui_web_2d_retained_metal_simd_wm_perf_evidence_gap_2026-07-06`: `reproducer=test/03_system/check/wm_retained_web2d_perf_receipt_spec.spl prevention=test/05_perf/gui/offload_4k/gpu_offload_metal_lane_spec.spl`
   - `gui_winit_window_not_registered_window_server_2026-07-06`: `reproducer=test/03_system/gui/macos_gui_live_window_evidence_spec.spl prevention=test/01_unit/scripts/macos_gui_live_window_gate_source_spec.spl`
   - *(If also closing `#1330`'s companion `configuration_specific` shard `full_cli_static_fast_path_link_closure_2026-09-03.sdn`)*: add `bug_acceptance` rows, mark any historical `fail` receipt `stale`, and add a `close_evidence` row pointing to two distinct CLI dispatch/link specs.
3. Add `todo_acceptance` rows to `#1103` before marking it `completed`.
4. Remove active `*_blockers` rows on closed items (`#342` stays `verification_pending` unless `#341` closes together).
5. Sync `Status:` in matching `doc/08_tracking/bug/<id>.md`.
6. Reseal every edited `.sdn` via `sh scripts/check/reseal-sdn-crc32.shs <file>` and `git add -A` its directory (verify exactly one `.xxh3_<hash>.csm` per `.sdn`).
7. Pass `sh scripts/check/check-bug-close-evidence.shs`, `sh scripts/check/check-bug-status-consistency.shs`, `sh scripts/audit/direct-env-runtime-guard.shs --staged`, and `sh scripts/build/build-carbon-libs.shs --check-versions --base origin/release/1.0.0`.
8. Obtain independent `Gemini Carbon (High)` review (`VERDICT: PASS`, 0 P0/P1), wait for `Required Gates/Code Idiom & Structural Ratchet Gates` green on PR head, check PR comments, merge via `gh pr merge <n> --admin --merge`, and delete the remote `work/*` branch.
