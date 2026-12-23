# ora_batch_aa specs RED at pre-edit baseline (sspec modernization batch)
## Open 2026-09-16 — needs owner triage

Reviewed in the 2026-09-16 bug-ledger normalization pass; no resolution
evidence found in the body. This is bookkeeping, not verification.

Addendum 2026-11-11 (lane ne18): re-verified a representative sample on the
release/1.0.0 tip — all still red at the same baseline counts (see the
addendum at the bottom). Record stays OPEN as the tracking record for these
specs' owning lanes.

- Date: 2026-08-26
- Discovered during: sspec-maintain modernization of `/tmp/sspec_census/ora_batch_aa`
- Status: OPEN (reopened 2026-12-23, vpclean-l1). Five of the six remaining specs fail; os_network gives no result. See `doc/08_tracking/evidence/vpclean_l1_2026-12-23.md`.
- Previous status: OPEN (one entry per spec; baseline proven by restoring the pre-edit
  working-copy content and re-running `bin/simple test <spec>`)

Each spec below failed at its pre-edit baseline BEFORE any modernization edit.
Where the modernized version still fails, the failing assertion is identical
to the baseline's. Structural modernization was still applied (scores in
`/tmp/sspec_aa/pipeline.log`).

## Entries

- `test/01_unit/os/dma_driver_spec.spl` — baseline `Results: 1 total, 0 passed, 1 failed`
  (no executable scenario bodies; model classes only, no assertions).
- `test/01_unit/os/scheduler_isolation_spec.spl` — same shape, `1 total, 0 passed, 1 failed`.
- `test/03_system/app/simple_2d/feature/legacy_web_gui_wm_font_route_spec.spl` — `2 total, 1 passed, 1 failed`.
- `test/01_unit/app/mcp_unit/fileio_protection_spec.spl` — `27 total, 24 passed, 3 failed`.
- `test/03_system/app/compiler/feature/host_cpu_runtime_variants_spec.spl` — `11 total, 10 passed, 1 failed`
  (modernized to score 100; still red at the same baseline assertion).
- `test/03_system/gpu/metal_backend_mac_host_spec.spl` — `6 total, 3 passed, 3 failed, 1 skipped`
  (mac-host Metal lane; likely requires macOS host).
- `test/03_system/app/lib/feature/common_compression_framework_spec.spl` — `1 total, 0 passed, 1 failed`.
- `test/03_system/compiler/rtl_mdsoc_byte_equal_spec.spl` — `12 total, 8 passed, 4 failed, 3 skipped`.
- `test/unit/lib/std/ml/tracking/run_spec.spl` — `1 total, 0 passed, 1 failed` (pending scaffold, no assertions).
- `test/03_system/os/vulkan/board_vulkan_img_bxe_submit_readback_system_spec.spl` — `1 total, 0 passed, 1 failed, 1 skipped`
  (board lane; QEMU/board evidence required).
- `test/01_unit/lib/nogc_sync_mut/js/engine/js_vm_reclamation_spec.spl` — `4 total, 0 passed, 4 failed`.

- `test/03_system/app/simpleos/feature/simpleos_wine_process_tls_dispatch_spec.spl` — `2 total, 1 passed, 1 failed`.

- `test/03_system/app/mcp_cmdline/mcp_cmdline_handshake_spec.spl` — `3 total, 0 passed, 3 failed`.

- `test/system/os_network_spec.spl` — `1 total, 0 passed, 1 failed`.

- `test/01_unit/lib/std/parser/error_recovery_spec.spl` — `1 total, 0 passed, 1 failed`.

- `test/03_system/app/simpleos/feature/tmux_simpleos_spec.spl` — `14 total, 3 passed, 11 failed`.

- `test/02_integration/os/port/make_os_disk_fat32_integrity_spec.spl` — `3 total, 2 passed, 1 failed`.

- `test/system/t32_tools/qemu_manual_spec.spl` — `1 total, 0 passed, 1 failed`.

- `test/03_system/app/spipe/feature/spipe_knowledge_compiler_refactor_spec.spl` — `3 total, 0 passed, 3 failed`.

- `test/02_integration/storage/dbfs/nvfs_hosted_no_regression_spec.spl` — `5 total, 2 passed, 3 failed`.

- `test/system/app/compiler/feature/all_regions_spec.spl` — `1 total, 0 passed, 1 failed`.

- `test/01_unit/compiler/hir/bootstrap_expr_args_source_spec.spl` — `1 total, 0 passed, 1 failed`.

- `test/unit/app/test_runner/driver_spec.spl` — `1 total, 0 passed, 1 failed`.

- `test/03_system/check/simpleos_arm64_evidence_tooling_spec.spl` — `1 total, 0 passed, 1 failed`.

- `test/01_unit/os/kernel/arch/syscall_dispatch_spec.spl` — `11 total, 0 passed, 11 failed`.

- `test/02_integration/rendering/winit_ordered_committed_text_spec.spl` — `3 total, 2 passed, 1 failed`.

- `test/03_system/os/wm/simple_wm_render_provenance_spec.spl` — `5 total, 0 passed, 5 failed`.

- `test/03_system/os/qemu/windows_sosix_qemu_matrix_runner_spec.spl` — `3 total, 2 passed, 1 failed`.

- `test/unit/compiler/common/config_spec.spl` — `1 total, 0 passed, 1 failed`.

- `test/system/app/simpleos/feature/simpleos_proton_substrate_spec.spl` — `1 total, 0 passed, 1 failed`.

- `test/01_unit/app/test_runner/quickcheck_spec.spl` — `93 total, 61 passed, 32 failed`.

- `test/01_unit/os/qemu_runner_tool_validator_spec.spl` — `1 total, 0 passed, 1 failed`.

- `test/03_system/feature/compiler/x86_avx2_custom_native_execution_spec.spl` — `1 total, 0 passed, 1 failed, 1 skipped`.

- `test/01_unit/os/services/vfs/.spipe_wrapped_entry_vfs_boot_nvme_lease_spec.spl` — `13 total, 9 passed, 4 failed`.

- `test/03_system/feature/usage/actors_spec.spl` — `1 total, 0 passed, 1 failed`.

- `test/03_system/app/spipe/feature/spipe_knowledge_compiler_spec.spl` — `5 total, 0 passed, 5 failed`.

- `test/03_system/app/ui/feature/backend_isolation_gate_spec.spl` — `9 total, 8 passed, 1 failed`.

- `test/system/app/tooling/feature/warning_allow_root_cause_cleanup_spec.spl` — `1 total, 0 passed, 1 failed`.

(This record is appended as the batch progresses; see also
`wine_vm_write_readback_token_renamed_specs_red_2026-08-26.md` for the Wine
evidence-token family.)


## Addendum 2026-11-11 (lane ne18) — sample re-verified, all still red

Triage verdict: **LIVE as a tracking record; stays OPEN**. A representative
sample of the listed specs was re-run on the release/1.0.0 tip this lane was
cut from (seed-smoke: fresh seed build-commit 46fe8f6b6def, `SIMPLE_LIB=src`,
interpreter mode, `--no-cache`). Every sampled spec is still red, at the same
total counts as the 2026-08-26 baseline:

| spec | 2026-08-26 baseline | 2026-11-11 seed-smoke |
|---|---|---|
| `test/01_unit/os/dma_driver_spec.spl` | 1 total, 0 passed | 1 total, 0 passed, 1 failed — SAME |
| `test/03_system/app/mcp_cmdline/mcp_cmdline_handshake_spec.spl` | 3 total, 0 passed | 3 total, 0 passed, 3 failed — SAME |
| `test/01_unit/lib/nogc_sync_mut/js/engine/js_vm_reclamation_spec.spl` | 4 total, 0 passed | 4 total, 0 passed, 4 failed — SAME |
| `test/03_system/os/wm/simple_wm_render_provenance_spec.spl` | 5 total, 0 passed | now fails earlier with a PARSE error (1 total, 0 passed, dropped=1 reason=parse-error) — still red, different first-layer failure |

No fixing was attempted: this record aggregates many independent owning
lanes' red specs (per-spec fixes belong to those lanes), and the batch-wide
re-baseline sweep belongs to the sspec/ora maintenance lane that owns this
file. The row-5 addendum (`only_compiled_dead_tag_sweep_2026-07-03.md`) is
directly relevant here: with the 2026-08-10 spec-dsl fix, formerly
dead-tagged specs now execute everywhere, so several entries above may have
changed failure layers since the batch was filed — the counts sampled here
match the baseline anyway.

## 2026-11-13 triage (P3 misc-a lane, work/p3-misc-a-20261113)

**LIVE tracking (confirmed)** — ne18 re-ran a representative sample on this tip: every sampled spec still red at the same baseline counts (dma_driver 0/1, mcp_cmdline_handshake 0/3, js_vm_reclamation 0/4; simple_wm_render_provenance now fails one layer earlier with a parse error). Per-spec fixes belong to the owning lanes; the re-baseline sweep belongs to the sspec/ora maintenance lane.

## Addendum 2026-11-13 (lane work/live-p3-l3-20261113)

Adjacent observation while migrating
\`test/05_perf/interp/interpreter_component_scaling_spec.spl\` ratio pins (see
\`perf_wall_clock_ratio_unmeasurable_on_loaded_host_2026-09-13.md\`): that spec's
three failing "value semantics preserved" alias rows (self_index_push,
field_dict_method, index_obj_mutate_big) observe a mutated receiver through a
previously-taken alias on the current seed. This live interpreter-semantics
divergence is NOT one of this record's listed rows; if it is not already owned
by the nested_array / module_var family it deserves its own record.

## 2026-11-29 macOS arm64 Metal spec repair (`work/p3-mac-bugs-20261129`)

- Restored stripped symbols in `test/03_system/gpu/metal_backend_mac_host_spec.spl` (`MetalBackend`, `rgb`, `MSL_MICRO_DIAGNOSTIC`, `MSL_MICRO_CHECK`, `receipt_value`) and fixed the unescaped string interpolation `{name}` -> `{{name}}` on line 68.
- Executed on macOS arm64 via `_work_overlay_root`: **2/4 examples passed** (Metal source-emission markers + windowless MSL micro diagnostic boundedness); **2/4 examples failed** honestly without a Stage-4 admitted `trusted-build.env` / compiled Metal runtime (`requires the canonical native compile and readback receipt` exited 1 without `trusted-build.env`; `renders exact pixels through production Metal without a CPU mirror` returned empty `read_pixels_with_source().pixels` in interpreter mode).
- `ora_batch_aa_pre_existing_red_specs_2026-08-26` remains `open` (tracks ~35 other lanes' red specs).

## Update 2026-11-29

Re-verified **OPEN** on `origin/release/1.0.0` (Linux aarch64, `SIMPLE_LIB=src bin/simple test <spec> --mode=interpreter`, 12-spec sample):
- Now passing: `test/03_system/app/lib/feature/common_compression_framework_spec.spl` (6/6 OK), `test/03_system/app/ui/feature/backend_isolation_gate_spec.spl` (9/9 OK).
- Removed/missing: `test/unit/lib/std/ml/tracking/run_spec.spl` (not on disk).
- Blocked: `test/03_system/app/mcp_cmdline/mcp_cmdline_handshake_spec.spl` (`outcome=BLOCKED`, 3/3).
- Still failing: `dma_driver_spec.spl` (0/1), `scheduler_isolation_spec.spl` (0/1), `legacy_web_gui_wm_font_route_spec.spl` (1/2), `fileio_protection_spec.spl` (24/27), `host_cpu_runtime_variants_spec.spl` (10/11), `js_vm_reclamation_spec.spl` (0/4), `error_recovery_spec.spl` (2/44), `simple_wm_render_provenance_spec.spl` (`parse-error`).


## Update 2026-11-30 — lane p3-x2 (Windows): 3 rows fixed, 9 rows re-pathed

Binary: `SIMPLE_LIB=<worktree>/src C:/dev/keep/seeds/simple-local-20261127l.exe test <spec> --mode=interpreter`.

**Fixed (root cause, no assertion weakened):**
- `test/01_unit/app/mcp_unit/fileio_protection_spec.spl`: 24/27 -> **27/27 PASS**.
  A merge splice in `src/lib/nogc_async_mut/mcp/fileio_protection.spl` had moved the last four
  `engine.add_rule(...)` lines of `add_default_rules` (`*.lock`, `src/`, `test/`, `doc/`) to the
  end of `workspace_root_allowed_entry(name)`. That broke two things:
  - The function no longer returned `allowed.contains(name)`.
  - Its trailing statement referenced an unbound `engine`, so the 3 root-policy examples died with
    `variable engine not found`. The defaults engine was also missing its four rules.

  The lines were moved back. `nogc_sync_mut` re-exports this file.
- `test/01_unit/os/dma_driver_spec.spl` and `test/01_unit/os/scheduler_isolation_spec.spl`: 0/1 -> **1/1 PASS**.
  The "Module Suite" example asserts `g_failures == 0`, but the counter was never declared. It was
  lost when the `print("PASS/FAIL: ...")` suites were wrapped in sspec. `var g_failures = 0` is now
  declared and incremented on every `FAIL:` branch (20 per file). All 40 sub-suites print `PASS:`, and none print `FAIL:`.

**Rows whose paths no longer exist, with their current paths** (rows retired from `test/unit` and
`test/system` by the 2026-11 tree consolidations):

| listed | current |
|---|---|
| `test/system/app/compiler/feature/all_regions_spec.spl` | `test/03_system/app/compiler/feature/all_regions_spec.spl` |
| `test/system/app/simpleos/feature/simpleos_proton_substrate_spec.spl` | `test/03_system/app/simpleos/feature/simpleos_proton_substrate_spec.spl` |
| `test/system/app/tooling/feature/warning_allow_root_cause_cleanup_spec.spl` | `test/03_system/app/tooling/feature/...` (+ `test/03_system/quality/code_quality/...`) |
| `test/system/os_network_spec.spl` | `test/03_system/os/os_network_spec.spl` |
| `test/system/t32_tools/qemu_manual_spec.spl` | `test/03_system/hardware/t32_tools/qemu_manual_spec.spl` |
| `test/unit/app/test_runner/driver_spec.spl` | `test/01_unit/app/test_runner/driver_spec.spl` |
| `test/unit/compiler/common/config_spec.spl` | `test/01_unit/compiler/common/config_spec.spl` |
| `test/unit/lib/std/ml/tracking/run_spec.spl` | `test/01_unit/lib/std/ml/tracking/run_spec.spl` (now `@tag:in-development`, see `lib_specs_import_133_modules_that_do_not_exist_2026-08-04`) |
| `test/01_unit/os/services/vfs/.spipe_wrapped_entry_vfs_boot_nvme_lease_spec.spl` | transient spipe wrapper, not a tracked spec, so the row is invalid |

**Re-checked, still red:** `js_vm_reclamation_spec` stays at 0/4. Every example fails with the deliberate
`RED: generation-safe JS VM reclamation is not implemented` (REQ-WEB-BROWSER-016..018), so this is a
feature gap owned by the browser lane.

Status stays **open**: many other rows remain, and most need lanes other than this one
(macOS, board, QEMU, browser).

## Update 2026-11-30 — lane p3-z3 (Windows): 1 row fixed, 1 fix unverified, 1 unblocked to execution, 10 rows now green, causes for the rest

Binary: `SIMPLE_LIB=<worktree>/src C:/dev/keep/seeds/simple-local-20261127l.exe test <spec> --mode=interpreter`
(base `c307391b76f`, origin/release/1.0.0).

**Fixed (root cause, no assertion weakened):**
- `test/01_unit/os/kernel/arch/syscall_dispatch_spec.spl`: 0/11 -> **11/11 PASS**. Every example died with
  `semantic: function expect_eq not found` / `expect_true not found`. The spec imported
  `std.spec.{describe, it, expect_eq, expect_true}`, and neither helper exists in `std.spec`. The 59 calls now
  use the std matcher (`expect(X).to_equal(N)`, `expect(cond).to_equal(true)`). Every value and comparison is unchanged.
  Flip probe: setting `SYS_DEBUG_WRITE` to 61 turns the spec 9/11 (2 failed), so the assertions are live.
- **Fix implemented, NOT verified:** `test/03_system/app/compiler/feature/host_cpu_runtime_variants_spec.spl` (10/11): the red example ran
  `cd <repo root> && cargo test -p simple-simd ...`. There is no `Cargo.toml` at the repo root (the workspace
  lives at `src/compiler_rust/`), so cargo exited **101**. Measured: `cargo test -p simple-simd --lib --offline`
  at the root gives `error: could not find Cargo.toml in C:\dev\lanes\p3-z3`, rc=101. `cargo pkgid -p simple-simd` in
  `src/compiler_rust` resolves `simple-simd@1.0.0-rc.1`. The command now `cd`s to `src/compiler_rust`.
  **Not re-run:** the example cold-builds the simd crate, and this lane is barred from native builds
  (low host memory). Verification is pending on a build-capable host.
- `test/03_system/os/wm/simple_wm_render_provenance_spec.spl`: parse-error -> **executes 5 examples** (still 0/5).
  A stray unterminated `"""` at line 8 made the file unparseable. With it removed, the remaining causes are honest:
  - 3 examples call the spec's own deliberate `fail("runtime helper must ...")` scaffolds.
  - 2 examples call helpers that are not defined anywhere: `demo_scene`, `provenance_frame`,
    `frame_matches_scene`, and the variable `restored`.
  - `shared_wm_scene_chrome` and `simple_gui_internal_window_scene` exist in `src/lib/common/ui/window_scene.spl`
    but are not imported.
  This is half-authored test content, owned by the WM lane.

**Now green at tip (no change by this lane; rows are stale):** `quickcheck_spec` 61/61,
`bootstrap_expr_args_source_spec` 1/1, `test_runner/driver_spec` 1/1, `compiler/common/config_spec` 6/6,
`qemu_runner_tool_validator_spec` 2/2, `usage/actors_spec` 3/3, `winit_ordered_committed_text_spec` 3/3,
`all_regions_spec` 4/4, `simpleos_wine_process_tls_dispatch_spec` 2/2, `simpleos_arm64_evidence_tooling_spec` 1/1.

**Still red, with precise causes:**
- `error_recovery_spec` 2/44: the spec has no imports and targets an API that does not exist. These types are absent
  from `src/`: `ContextualSyntaxError`, `FixSuggestion(s)` and `ErrorBuilder`. `CommonMistake` lives in
  `src/compiler/10.frontend/parser/recovery.spl`, but it has no `message()`/`suggestion()` methods and no
  `MissingCommaInDict`/`MissingCommaInStruct`/`PythonNone` variants. This is the stale-API shape, so it needs an owner
  decision (implement the API or retire the spec).
- `spipe_knowledge_compiler_spec` 0/5 and `spipe_knowledge_compiler_refactor_spec` 0/3: deliberate
  `fail("DESIGN-SCAFFOLD: ...")` bodies. The refactor spec also calls `setup_spipe_knowledge_fixture`, which is defined
  only in the sibling specs. This is a feature gap.
- `nvfs_hosted_no_regression_spec` 2/5 has two causes:
  - The shared fixture's `assert_mount_root_slash_is_dir` stats `"/nvfs/"`. `mount_path_canonical`
    (`mount_table_support.spl:37`) deliberately rejects a trailing slash with `InvalidArg`.
  - The open/read rows expect `/nvfs/README.TXT` on a freshly formatted NVFS volume, where it does not exist (`NotFound`).

  The spec and the product policy disagree, which is an owner call. The assertions were not changed.
- `legacy_web_gui_wm_font_route_spec` 1/2: browser/CSS route, postponed by lane policy.

## Update 2026-12-08 (ARM64 Linux verification & spec fixes)

Verified via `bin/local/simple test <spec> --mode=interpreter`:

- **Fixed (stale source/contract drift in spec):**
  - `test/02_integration/os/port/make_os_disk_fat32_integrity_spec.spl`: 2/3 -> **3/3 PASS**. `scripts/os/make_os_disk.c` now `#include`s `scripts/os/make_os_disk_support.inc.c`, where `geometry_for_cluster_size`, `write_fat32_fsinfo`, and the FAT32 metadata writes were moved; updated the spec to assert the `#include` and check those moved tokens in `make_os_disk_support.inc.c`.
  - `test/03_system/app/simpleos/feature/tmux_simpleos_spec.spl`: 14/15 -> **15/15 PASS**. `copy-mode` was implemented in `src/os/apps/smux/service_queries.spl` (which deliberately removed `"copy-mode"` from `smux_is_deferred_feature`), so updated line 253 from `true` to `false`.
- **Verified already green on ARM64 Linux:**
  - `test/03_system/app/simple_2d/feature/legacy_web_gui_wm_font_route_spec.spl`: **2/2 PASS**
  - `test/03_system/quality/code_quality/warning_allow_root_cause_cleanup_spec.spl`: **3/3 PASS**
  - `test/03_system/hardware/t32_tools/qemu_manual_spec.spl`: **1/1 PASS**
  - `test/03_system/os/qemu/windows_sosix_qemu_matrix_runner_spec.spl`: **3/3 PASS**
- **Verified still red/skipped:**
  - `test/01_unit/lib/nogc_sync_mut/js/engine/js_vm_reclamation_spec.spl`: 0/4 (deliberate REQ-WEB-BROWSER-016..018)
  - `test/03_system/compiler/rtl_mdsoc_byte_equal_spec.spl`: 2/6 (+ 3 skipped, missing baseline md)
  - `test/03_system/app/simpleos/feature/simpleos_proton_substrate_spec.spl`: 7/10
  - `test/03_system/os/vulkan/board_vulkan_img_bxe_submit_readback_system_spec.spl`: 0/0 (1 skipped)
  - `test/03_system/feature/compiler/x86_avx2_custom_native_execution_spec.spl`: 0/0 (1 skipped)
- Status remains `open`.

## Update 2026-12-08 — FIX-P3-SPEC-CORPUS (ARM64 Linux verification & exact remaining red reconciliation)

Re-verified on ARM64 Linux (`SIMPLE_LIB=src SIMPLE_BIN=/home/yoon/dev/simple/bin/local/simple timeout 50 /home/yoon/dev/simple/bin/local/simple test <spec> --mode=interpreter`):

- **16 previously-listed/re-pathed specs verified 100% PASS (`<50s`, `--mode=interpreter`):**
  - `test/01_unit/app/mcp_unit/fileio_protection_spec.spl`: `27/27` PASS
  - `test/01_unit/os/kernel/arch/syscall_dispatch_spec.spl`: `11/11` PASS
  - `test/03_system/app/ui/feature/backend_isolation_gate_spec.spl`: `9/9` PASS
  - `test/03_system/app/lib/feature/common_compression_framework_spec.spl`: `6/6` PASS
  - `test/01_unit/compiler/common/config_spec.spl`: `6/6` PASS
  - `test/03_system/app/compiler/feature/all_regions_spec.spl`: `4/4` PASS (and `test/01_unit/compiler/all_regions_spec.spl`: `1/1` PASS)
  - `test/02_integration/rendering/winit_ordered_committed_text_spec.spl`: `3/3` PASS
  - `test/03_system/feature/usage/actors_spec.spl`: `3/3` PASS (and `test/feature/usage/actors_spec.spl`: `3/3` PASS)
  - `test/03_system/app/simpleos/feature/simpleos_wine_process_tls_dispatch_spec.spl`: `2/2` PASS
  - `test/01_unit/os/qemu_runner_tool_validator_spec.spl`: `2/2` PASS
  - `test/01_unit/compiler/hir/bootstrap_expr_args_source_spec.spl`: `1/1` PASS
  - `test/01_unit/app/test_runner/driver_spec.spl`: `1/1` PASS
  - `test/03_system/check/simpleos_arm64_evidence_tooling_spec.spl`: `1/1` PASS
  - `test/01_unit/os/dma_driver_spec.spl`: `1/1` PASS
  - `test/01_unit/os/scheduler_isolation_spec.spl`: `1/1` PASS
- **Verified blocked / skipped / host-blocked / feature-gap (still open, not weakened):**
  - `test/03_system/app/mcp_cmdline/mcp_cmdline_handshake_spec.spl`: `BLOCKED` (`0 total, 3 blocked` — requires pure Stage 2 runtime / `PURE_STAGE2_SIMPLE`)
  - `test/03_system/app/compiler/feature/host_cpu_runtime_variants_spec.spl`: `10/11` (`cargo test -p simple-simd` fails with rc=127/no clang linker in host environment)
  - `test/03_system/app/simpleos/feature/simpleos_proton_substrate_spec.spl`: `7/10` (`proton_non_wine_feature_evidence` lacks 5-subsystem strings; handoff expectation mismatch vs `exec-dispatched`)
  - `test/01_unit/lib/std/parser/error_recovery_spec.spl`: `2/44` (targets absent `ContextualSyntaxError` / `FixSuggestion` / `ErrorBuilder` API; nested `it` syntax drift)
  - `test/02_integration/storage/dbfs/nvfs_hosted_no_regression_spec.spl`: `2/5` (`mount_path_canonical` rejects `/nvfs/`; fresh volume lacks `README.TXT`)
  - `test/03_system/os/os_network_spec.spl`: `0/1` (`outcome=ERROR reason=zero-examples` — QEMU baremetal `os_network_test()` entrypoint, not an SPipe host spec)
  - `test/03_system/os/wm/simple_wm_render_provenance_spec.spl` (`0/5`), `test/03_system/app/spipe/feature/spipe_knowledge_compiler_spec.spl` (`0/5`), `test/03_system/app/spipe/feature/spipe_knowledge_compiler_refactor_spec.spl` (`0/3`): deliberate `DESIGN-SCAFFOLD` fail-fast specs
  - `test/01_unit/app/test_runner/quickcheck_spec.spl`: path removed from `test/01_unit/app/test_runner/` (only `quickcheck/summary.txt` remains on disk)
- Status remains `open`.

## 2026-12-09 Apple M4 Metal Lane Check (`metal_backend_mac_host_spec.spl`)

- **Host:** Apple M4 (`aarch64-apple-darwin`, macOS 26.5 `25F71`), `libspl_metal.dylib` (`07215bfe5ea95898ecfe81261936b17ab1af1b790797f36d44f2021fba2f264a`), `tmp/w3_metal_native_verify` (`4c1a0fd5df769b6cb17c01320f69906fa0632643fc8910aed9a923612036f680`).
- **Spec pair:** `reproducer=test/03_system/gpu/metal_backend_mac_host_spec.spl` `prevention=test/02_integration/rendering/metal_engine2d_readback_spec.spl`.
- **Verification:** `tmp/w3_metal_native_verify` `[2a],[2b],[3b]` independently verified `ProcessingIR` -> `MetalMsl` parity, `.metallib` GPU compute execution (`v0=10 v15=55`), and `MetalBackend` `use_gpu_only()` `device_readback` (`0` mismatches, `FAILURES=0`) on Apple M4. However, `metal_backend_mac_host_spec.spl` invokes `scripts/check/check-metal-generated-2d-readback.shs`, which requires `build/macos_gpu_2d_live_native/metal/trusted-build.env` from `build-macos-gpu-2d-live-native.shs` (absent in this worktree), so that Stage-3 manifest check remains open.

## Hosted mount verification on 2026-12-13

The mount table has required canonical paths since `c6cd52b55745`.
`MountTable.stat` routes through `resolve` before consulting a driver. Both
hosted suites now require a directory at the canonical mount point and
`FsError.InvalidArg` for the trailing slash. They check a fresh directory is
empty and that opening README.TXT returns NotFound before creating it.
The tests close the creation handle, reopen read-only and check empty content.

The Linux compiler library interpreter passed all six DBFS examples and all
five NVFS examples in `test/02_integration/storage/dbfs`. This resolves the
three reported DBFS scenarios and the NVFS cases in the aggregate report.
Other aggregate cases remain open.

## Update 2026-12-16 — Plan 3 Wave 5 Lane Q (Windows Stage-4 rc.71 `--mode=interpreter` verification & 6 repairs)

Verified directly via deployed Stage-4 `bin/release/x86_64-pc-windows-msvc/simple.exe <spec> --mode=interpreter` with `SIMPLE_LIB=src` (`IMPL_SHA=9458c9898eab38af7e284c8c8e607981efa91a6a`):

- **6 previously failing specs repaired & verified `0 failed` / `ok` (zero overlap with `unit_spec_hangs_42_excluded_2026-08-27.md`):**
  - `test/03_system/app/simpleos/feature/simpleos_proton_substrate_spec.spl`: **10/10 ok** (`src/lib/common/wine_proton_gate.spl`, `wine_proton_runtime.spl`: replaced loop text `out = out + feature` triggering `rc.71` `.merge()` desugar bug with `.join(" ")`).
  - `test/01_unit/app/test_runner/driver_spec.spl`: **12/12 passed, 0 failed** (`ALL TESTS PASSED`, 1/1 SSpec ok; bound `self.loader`/`self.transport`/`self.parser` to locals with writeback around `me` calls).
  - `test/01_unit/lib/std/parser/error_recovery_spec.spl`: **47/47 ok** (converted legacy `feature`/`context`/unnested `it`/`=` kwargs/unsupported matchers + initialized `ErrorBuilder` fields explicitly; added `_join_slice` helper in `src/compiler_rust/lib/std/src/parser/recovery_fixes.spl`).
  - `test/03_system/check/simpleos_arm64_evidence_tooling_spec.spl`: **1/1 ok** (switched `fs.read_file` alias to `use std.io_runtime.{file_read}`).
  - `test/01_unit/app/mcp_unit/fileio_protection_spec.spl`: **27/27 ok** (`var engine`, `file_read`, `self.rules` local writeback, `path.spl`/`evaluator.spl` `str_last_index_of` + `to_lower()`, `glob.spl` loop step; `evaluator.spl` remains fail-closed on missing non-optional child manifests, and `test/01_unit/workspace/workspace_policy_spec.spl` verified **4/4 ok**).
  - `test/03_system/feature/usage/actors_spec.spl`: **3/3 ok** (`class HandlerTable`, lambda-wrapped handler fn values, `args[0].to_int() ?? 0`, `spawn.spl`/`scheduler.spl`/`mailbox.spl` local `var` bindings for `me`/nested `self.field` calls, and `thread_sffi.spl` `nil` interpreter guards on `spl_thread_current_id()`/`spl_mutex_create()`).
- **Red/green mutation checks (2 repaired specs):**
  - `src/app/mcp/nogc_async_mut/fileio_protection.spl`: flipped `PolicyDecision.Deny(_, _) -> false` -> 3 `FAILED` in `fileio_protection_spec.spl` -> restored -> 27/27 `ok`.
  - `src/lib/nogc_async_mut/actor/actor.spl`: mutated `dispatch()` success arm to `DispatchResult.not_found(method)` -> 1 `FAILED` (`Expected true, got false; Expected 42, got `) in `actors_spec.spl` -> restored -> 3/3 `ok`.
- **Windows Stage-4 `rc.71` accounting for remaining listed `ora_batch_aa` rows:**
  - Pre-existing green observed on Windows `rc.71`: `dma_driver_spec` (20 PASS), `scheduler_isolation_spec` (12 PASS), `make_os_disk_fat32_integrity_spec` (3/3 ok), `syscall_dispatch_spec` (11/11 ok).
  - Sparse-checkout omitted (not product bugs): `nvfs_hosted_no_regression_spec`, `warning_allow_root_cause_cleanup_spec`, `winit_ordered_committed_text_spec` (missing `test/fixtures/`, `.github/`+`src/compiler_rust/runtime/`, `examples/06_io/`).
  - Deliberate scaffolds / environment-blocked / compiler-runtime-blocked / macOS-hardware skipped: `js_vm_reclamation_spec` (`0/4`, deliberate RED REQ-WEB-BROWSER-016..018), `mcp_cmdline_handshake_spec` (`3 FAILED`, Stage 2 precondition), `spipe_knowledge_compiler_spec` / `spipe_knowledge_compiler_refactor_spec` (`DESIGN-SCAFFOLD` + HIR unresolved helpers), `simple_wm_render_provenance_spec` (HIR unresolved + helper stubs), `os_network_spec` (QEMU baremetal), `rtl_mdsoc_byte_equal_spec` / `host_cpu_runtime_variants_spec` / `backend_isolation_gate_spec` / `qemu_manual_spec` (`@tag:unix` `/bin/sh` / missing baseline), `windows_sosix_qemu_matrix_runner_spec` / `qemu_runner_tool_validator_spec` (`rt_mutex_new` nil), `common_compression_framework_spec` (`invalid operands for >=`), `config_spec` (`rc.71` `acc = acc + i` `.merge` bug), `run_spec` (`invalid operands for <`), `simpleos_wine_process_tls_dispatch_spec` (`wine_hello_fixture` `rejected` under `rc.71`), hardware/macOS (`metal_backend_mac_host_spec`, `board_vulkan_img_bxe_submit_readback_system_spec`, `x86_avx2_custom_native_execution_spec`), absent/transient (`quickcheck_spec`, `.spipe_wrapped_entry_vfs_boot_nvme_lease_spec`), and `>150s` Windows interpreter timeout (`legacy_web_gui_wm_font_route_spec`, `tmux_simpleos_spec`, `all_regions_spec`, `bootstrap_expr_args_source_spec`).
- Status remains `open`.
