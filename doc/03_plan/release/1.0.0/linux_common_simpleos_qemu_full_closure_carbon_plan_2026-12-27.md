# Carbon Full Closure Plan — Linux, Common, SimpleOS & QEMU Bugs and TODOs (2026-12-27)

- **Branch:** `release/1.0.0`
- **Baseline SHA:** `381d590a2149e7c0ed5f6e2b4c0e99a67b28b5f5` (PR `#21448`)
- **Companion Plan:** `doc/03_plan/release/1.0.0/x86_64_linux_bootstrap_sdk_compiler_lib_carbon_plan_2026-12-25.md` (`119` Carbon PRs already landed on `release/1.0.0`, Stage 4a `simple-debug` `eecfd67abd6e` built & linked in default `--compile-mode=file`)
- **Audited Scope (Non-Closed Only):** **`828` active items** (`388` bugs + `440` TODOs) across **`common`**, **`linux`**, **`simpleos`**, and **`qemu`** (out of `402` total non-closed bugs and `473` total non-closed TODOs across all platforms; excludes `14` pure Windows/macOS/FreeBSD-only bugs and `33` pure Windows/macOS/FreeBSD-only TODOs).
- **Canonical Build Rule:** Every bootstrap, native-build, and verification run uses default **`--compile-mode=file` (`file -> obj`)** via `simple_build_runner`. Never use `--build-mode=phased` / `--compile-mode=shard` / `--parse-sharding`.
- **Host & Memory Guardrails (`183 GiB` Linux `x86_64` host):**
  - Default bootstrap/P4 runs: `SIMPLE_SHARD_TREE_MEMORY_BUDGET_KIB=120000000`, `SIMPLE_SHARD_IGNORE_RECORDED_PEAKS=1`, `--threads=8` (delete stale `cache/hir/file-worker.*.peak_kib` before resuming).
  - Parallel fix lanes: at most `3–4` concurrent isolated worktrees during active builds (interpreter-mode targeted specs only while a native build runs); up to `5–6` concurrent verification/fix lanes when no full P4 build is active.
- **Host Capability Reality (Audited `2026-12-27`):**
  - Present: `clang` (`/usr/lib/llvm-23/bin/clang`), `ld.lld`, `gdb`, `rustc`/`cargo`, `/dev/kvm`, `vulkaninfo`, Stage 4a `simple-debug` (`eecfd67abd6e`), all 3 staged seed runtime archives (`libsimple_compiler_backfill.a`, `libsimple_native_all.a`, `libsimple_runtime.a`).
  - Missing on host (prerequisite for live QEMU / X11 / container lanes): `qemu-system-x86_64`, `qemu-system-riscv64`, `qemu-system-aarch64`, `qemu-img`, `ovmf`, `Xvfb`, `podman`/`docker`, `nvidia-smi`. Live QEMU guest verification (`W6` / `W7`) requires installing QEMU+OVMF (`qemu-system-x86`, `qemu-system-misc`, `qemu-system-arm`, `qemu-utils`, `ovmf`) or running on a QEMU-provisioned Linux runner.
- **Frozen Standalone Product Ownership (`config/check/frozen_migrated_sources.sdn`):**
  - `src/os` and `examples/09_embedded/simple_os` are `phase1_frozen` (`https://github.com/ormastes/simple-os`).
  - `src/app/scv`, `src/app/llm_caret`, `src/app/orchestrator`, `src/app/devhub`, `src/app/dev_server` are `phase1_frozen` (`https://github.com/ormastes/simple-caret-suite`).
  - `src/app/ide`, `src/app/office`, `src/app/office_cli` are `phase1_frozen` (`https://github.com/ormastes/simple-ide`).
  - **Policy:** Fix in-tree compiler/seed/stdlib/runtime/CLI/test SimpleOS & QEMU defects directly on `ormastes/simple` (`release/1.0.0`). Fix frozen-tree `src/os` / `simple-caret-suite` / `simple-ide` defects in separate checkouts of their canonical destination repos first; only backport to `ormastes/simple` with `Allow-Frozen-Legacy-Update: <id>` + upstream PR ref when release compatibility requires it.
- **Tracking v2 & Single-Writer Sealing Policy (§9/§10):**
  - Every closure (`fixed` / `closed` / `completed` / `verified`) requires `confidence=reviewed`, non-`unknown` `applicability`, `>= 1` acceptance criterion, zero `fail` receipts, passing receipt (`source_sha`, `evidence_ref`, `executed_count > 0`, `environment_id`), and `scripts/check/check-bug-close-evidence.shs` (`>= 2` distinct existing `_spec.spl` paths).
  - Parallel lanes must not conflict on `doc/08_tracking/bug/bug_db.sdn` or `doc/08_tracking/todo/todo_db.sdn`: emit per-lane evidence/receipt files and consolidate through serialized single-writer sync PRs that reseal one `.sdn` per `sh scripts/check/reseal-sdn-crc32.shs <file>` invocation and delete superseded `.xxh3_*.csm` seals.
  - Every PR must pass all 7 mandatory gates + exact-head review (`0 P0 / 0 P1`) before merge. Never fabricate receipts for unverified or hardware-absent items.

---

## 1. Audited Baseline Inventory at `381d590a21`

### 1.1 By Target Scope

| Scope | Active Bugs | Bug Breakdown (`open` / `fixing` / `blocked` / `vp`) | Bug Severity (`P0`/`P1`/`P2`/`P3`) | Active TODOs | TODO Breakdown (`open` / `blocked` / `vp`) | TODO Priority (`P0`/`P1`/`P2`/`P3`) | Frozen-Path Items |
|---|---:|---|---|---:|---|---|---:|
| `common` | **307** | `177 / 18 / 1 / 111` | `4 / 68 / 162 / 73` | **318** | `187 / 75 / 56` | `3 / 88 / 128 / 99` | `7` (`5` bugs, `2` TODOs) |
| `linux` | **17** | `5 / 1 / 0 / 11` | `0 / 5 / 11 / 1` | **82** | `35 / 30 / 17` | `0 / 39 / 24 / 18` *(+1 `N2`)* | `0` |
| `simpleos` | **53** | `30 / 8 / 0 / 15` | `0 / 9 / 37 / 7` | **19** | `1 / 15 / 3` | `0 / 0 / 11 / 8` | `36` bugs |
| `simpleos_qemu` | **10** | `7 / 1 / 0 / 2` | `0 / 2 / 6 / 2` | **10** | `0 / 8 / 2` | `0 / 1 / 8 / 1` | `6` bugs |
| `qemu` | **1** | `1 / 0 / 0 / 0` | `0 / 0 / 0 / 1` | **11** | `7 / 4 / 0` | `0 / 3 / 8 / 0` | `0` |
| **Total In-Scope** | **388** | **`220 / 28 / 1 / 139`** | **`4 / 84 / 216 / 84`** | **440** | **`230 / 132 / 78`** | **`3 / 131 / 179 / 126`** *(+1 `N2`)* | **`49`** |
| *Excluded (`other_os_only`)* | *14* | *3 / 2 / 0 / 9* | *1 / 11 / 1 / 1* | *33* | *3 / 4 / 26* | *1 / 16 / 11 / 5* | *0* |

### 1.2 By Execution Wave (`W0`–`W9`, Lossless Partition of All 828 Items)

| Wave | Theme / Ownership | Bugs | Bug Status (`open`/`fix`/`blk`/`vp`) | TODOs | TODO Status (`open`/`blk`/`vp`) | Execution Target |
|---|---|---:|---|---:|---|---|
| **W0** | **P4 Unblockers & Default-Checkpoint Clean `P3b -> P4a -> P4b -> Stage 5 -> Acceptance`** | *(unblocks all `vp`)* | 3 active lanes (`BOOT-CKPT`, `C61`, `C62`) | *(unblocks `958`, `1583`, etc.)* | Prerequisite gate | Immediate (in progress) |
| **W1** | **Bootstrap / Stage 2–4 / Self-Host / Provider ABI / Acceptance** | **74** | `25 / 2 / 1 / 46` (`3 P0, 32 P1`) | **190** | `101 / 46 / 43` (`61 P1`) | Direct in-tree (`ormastes/simple`) after W0 |
| **W2** | **Rust Seed, Nativeall & C Runtime Backfill** | **29** | `19 / 0 / 0 / 10` (`4 P1`) | **1** | `1 / 0 / 0` | Direct in-tree (`src/compiler_rust`, `src/runtime`) |
| **W3** | **Pure-Simple Compiler (Parser / HIR / Type / MIR / Codegen / JIT)** | **77** | `51 / 4 / 0 / 22` (`18 P1`) | **65** | `39 / 20 / 6` (`22 P1`) | Direct in-tree (`src/compiler/**`) |
| **W4** | **Stdlib, Runtime, Crypto, Net, UI / Graphics / Web Render** | **52** | `29 / 2 / 0 / 21` (`1 P0, 9 P1`) | **35** | `23 / 5 / 7` (`7 P1`) | Direct in-tree (`src/lib/**`, `src/runtime/**`) |
| **W5** | **App / SDK / CLI / Package / Test Runner / Tracking Infra** | **65** | `42 / 11 / 0 / 12` (`6 P1`) | **88** | `49 / 26 / 13` (`2 P0, 32 P1`) | Direct in-tree (`src/app/**`, `scripts/**`, `test/**`) |
| **W6** | **SimpleOS & QEMU In-Tree Compiler / Target / Baremetal / QEMU Harness** | **22** | `14 / 0 / 0 / 8` (`5 P1`) | **40** | `8 / 27 / 5` (`4 P1`) | In-tree code fixes now; live QEMU boot after QEMU+OVMF install |
| **W7** | **SimpleOS Frozen Repo (`src/os`, `examples/09_embedded/simple_os`)** | **42** | `24 / 9 / 0 / 9` (`6 P1`) | **0** | — | Separate `ormastes/simple-os` checkout + QEMU + optional backport trailer |
| **W8** | **Other Frozen Migrated Products (`simple-caret-suite`, `simple-ide`)** | **5** | `2 / 0 / 0 / 3` | **2** | `2 / 0 / 0` | Separate `ormastes/simple-caret-suite` & `ormastes/simple-ide` checkouts |
| **W9** | **Hardware / External Lab / Cross-OS Matrix (CUDA, FPGA, T32, A9, Non-Linux Perf)** | **22** | `14 / 0 / 0 / 8` (`4 P1`) | **19** | `7 / 8 / 4` (`1 P0, 5 P1`) | Software/Vulkan-checkable closed locally; physical-HW items disposed/blocked honestly |
| **Total** | **All In-Scope (`common` + `linux` + `simpleos` + `qemu`)** | **388** | **`220 / 28 / 1 / 139`** | **440** | **`230 / 132 / 78`** | **738 in-tree (`W1–W6`) + 49 frozen repos (`W7–W8`) + 41 HW/lab (`W9`)** |

---

## 2. Detailed Wave-by-Wave Closure Roadmap

### Wave 0 — Clean Default-Checkpoint Linux `x86_64` Stage 4 (`P3b -> P4a -> P4b -> Stage 5 -> Acceptance`)
*Unblocks verification and closure for all `139` `verification_pending` bugs and `78` `verification_pending` TODOs.*

1. **In-Flight Blocker Lanes (must merge first):**
   - `BOOT-P4A-CKPT-DOUBLEFREE`: Fix P0 MIR checkpoint double-free (`SIGABRT -134` in `MirLowering.lower_module_emit_all_v1` under default `SIMPLE_MIR_FN_SCOPE_CHECKPOINT_INTERVAL=16`).
   - `C61-SECRET-MEM-SSA`: Fix `llvm-emitter-ssa-violation:@lib.nogc_sync_mut.io.sysinfo_ops.path_basename:%l5` and `file_ops.spl:300` `SPL-PAT-001` (`secret_memory.shs`).
   - `C62-DOTQ-BOOL-PLAIN`: Fix `exists_bool_places.spl` / `FlagBox(flag: a.?)` `E-OPTION-INTO-PLAIN` + `array_element_invariance_spec.spl`.
2. **Clean 2-Step Bootstrap Sequence (canonical `--compile-mode=file`):**
   - Step 0a: Build `build/phased-selfhost-p4-v5/phase3-b/simple` from `p4a-seed-eecfd67a/simple-debug` (using `SIMPLE_MIR_FN_SCOPE_CHECKPOINT_INTERVAL=0` **only** for this pre-fix producer).
   - Step 0b: Verify `phase3-b/simple` **without** `SIMPLE_MIR_FN_SCOPE_CHECKPOINT_INTERVAL` on the 18-fn reproducer `test/fixtures/compiler/int_literal_float_slot/entries.spl` (0 `SIGABRT`).
   - Step 0c: Run full `--phase=p4` **without** `SIMPLE_MIR_FN_SCOPE_CHECKPOINT_INTERVAL` -> `P4a` (`simple-debug` + debug spy `.so` + `G-P4A-DYN-SPY-SANITY`) -> `P4b` (`simple` release + release `.so` + all Stage 5 essential tools) -> internal-linker gate -> `scripts/check/check-slim-core-acceptance.shs` PASS.
3. **Exit Criteria:** Immutable SHA-256 digests recorded for `P3b`, `P4a`, `P4b`, dynlibs, and all Stage 5 tools; `check-slim-core-acceptance.shs` PASS; TODO `958` (`Linux x86-64 release maintenance matrix`) verified.

### Wave 1 — Rapid `verification_pending` Drain + Bootstrap/Stage 2–4 Closure (`74` bugs, `190` TODOs)
*Highest closure velocity: replay and close already-implemented fixes on the newly built P4 `simple` binary first, then fix remaining open W1 bugs/TODOs.*

- **Lane `V2-P0` (All 4 In-Scope P0 Bugs + 2 P0 Maintenance TODOs):**
  - Verify & close on P4:
    1. `isolated_thread_raw_worker_argument_heuristic_flake_2026-08-12`
    2. `rt_text_slice_cp_index_quadratic_scv_prime_hang_2026_11_12`
    3. `stage2_admission_git_event_refresh_failed_erased_byte_len_2026_11_09`
    4. `stage2_struct_field_offset_model_mismatch_oob_read_2026-08-30`
  - Unblock & reconcile `todo:952` (DB identity/registration) and `todo:953` (P0/P1 priority batch evidence).
- **Lanes `V2-B1..V2-B6` (Parallel `verification_pending` Batch Drain — `139` bugs, `78` TODOs):**
  - Partition all `139` in-scope `verification_pending` bugs (`46` W1, `10` W2, `22` W3, `21` W4, `12` W5, `8` W6) and `78` `verification_pending` TODOs into 6 parallel read-only replay lanes against `build/phased-selfhost-p4-v5/p4-from-p3b/bin/simple`:
    - `V2-B1`: Bootstrap / Stage 2–4 / Provider ABI (`46` W1 bugs + `43` W1 TODOs)
    - `V2-B2`: Compiler MIR / HIR / Interp / Parser (`22` W3 bugs + `6` W3 TODOs, incl. C51–C60)
    - `V2-B3`: Stdlib / Runtime / Crypto (`21` W4 bugs + `7` W4 TODOs, incl. `secret_memory.shs`)
    - `V2-B4`: Seed / Nativeall (`10` W2 bugs) & App / SDK / CLI (`12` W5 bugs + `13` W5 TODOs)
    - `V2-B5`: SimpleOS in-tree `vp` (`8` W6 bugs + `5` W6 TODOs — compile/unit checks now, QEMU boot in W6)
  - Each lane emits structured receipt + evidence markdown (`doc/08_tracking/evidence/p4_v2_batch_*.md`) and classifies every item as `CLOSE (passing P4 receipt)` or `REOPEN/FIX (exact failure repro)`.
  - Single-writer sync PR `W1-SYNC` updates `bug_db.sdn` + `todo_db.sdn` and reseals both.
- **Lanes `W1-FIX-1..3` (Remaining `open`/`fixing` W1 Bootstrap Bugs & TODOs):**
  - Close P1s: `stage4_provider_abi_producer_source_skew_2026-12-16`, `native_build_fresh_hir_cache_dir_parse_shard_segfault_2026-11-12` (verify superseded by default `file -> obj` + close or fix), `stage2_compiler_mcp_entry_native_build_blocked_2026-11-11`, `hir_lambda_param_hint_outlives_module_scope_2026-11-14`, `phase2_struct_dict_key_copy_identity_hash_2026-11-18`, `stale_merge_reverted_august_fixes_audit_2026-11-15`.
  - Audit & drain all `101` open + `46` blocked W1 bootstrap/package TODOs (close satisfied ones with P4 receipts; fix genuine gaps; convert superseded Phase-2 shard TODOs via honest `obsolete`/`completed` disposition with evidence).

### Wave 2 — Rust Seed, Nativeall & C Runtime Backfill (`29` bugs, `1` TODO)
*Stabilize seed/runtime exports so both bootstrap and native binaries have zero missing symbols or ABI mismatches.*

- **Lane `W2-NATIVEALL-P1`:** Fix & close `nativeall_process_capture_tuple_provider_missing_2026_11_06`, `nativeall_stdio_facade_exports_missing_2026_11_07`, `llvm_process_tuple_facade_not_selected_2026-11-14`.
- **Lane `W2-SEED-P2P3`:** Triage & fix remaining `19` open `compiler_rust` / `runtime` P2/P3 bugs (or close if seed-only and superseded/already fixed on current `release/1.0.0` with targeted Rust unit + native spec receipts).
- **Rebuild staged `build/seed-runtime/*.a`** if any `runtime`/`nativeall`/`backfill` symbol changes, and verify P4 re-link stays green.

### Wave 3 — Pure-Simple Compiler (`77` bugs, `65` TODOs)
*Close all open/fixing frontend, HIR, type-checker, MIR, codegen, and JIT bugs & compiler TODOs in parallel by non-overlapping compiler layer.*

- **Lane `W3-FRONT-HIR` (`10.frontend`, `20.hir`, `30.types`, `35.semantics`):**
  - P1s: `lambda_parameter_loses_against_function_imported_by_caller_2026-12-24`, `option_pattern_accepted_on_non_option_scrutinee_2026-07-27`, `declared_return_type_not_enforced_2026-08-09` (re-check unblock condition post-P4).
  - Remaining P2/P3 parser/resolver/typecheck bugs & compiler frontend TODOs (`1426`, `1429`, `1462`, `1191`, etc.).
- **Lane `W3-MIR-CODEGEN` (`50.mir`, `70.backend`, `80.driver`):**
  - P1s: `primitive_receiver_trait_impl_dispatch_2026-08-07`, `text_index_char_compiler_codegen_switch_held_2026-11-03` (held until Phase 3 passes — now unblocked after W0!).
  - Remaining P2/P3 MIR lowering, LLVM/Cranelift backend, C backend, and `returned_struct_free_v1` (`todo:1477`) TODOs.
- **Lane `W3-JIT-INTERP` (`src/compiler/70.backend/jit`, `hir_eval`):**
  - Close remaining JIT & self-hosted interpreter bugs and `12` JIT TODOs (verify with `simple_test_runner` + P4 native specs).
- **Post-Wave-3 Gate:** Incrementally refresh P4 binary (`--compile-mode=file`) and batch-verify all W3 closures on the refreshed P4 binary before closing in `bug_db.sdn`/`todo_db.sdn`.

### Wave 4 — Stdlib, Runtime, Crypto, Net, UI / Graphics / Web Render (`52` bugs, `35` TODOs)
*Parallel non-overlapping subsystem lanes.*

- **Lane `W4-NET-CRYPTO-IO`:**
  - P1: `ftp_client_step_blocks_in_connect_and_lookup_2026-12-24`.
  - Crypto secret-memory bugs (`credential_store_key_list_never_wiped_2026-12-24`, `credential_password_returned_as_unwipeable_text_2026-12-24`), TLS/HTTP/DNS/file-ops bugs, and `9` crypto TODOs.
- **Lane `W4-STDLIB-COLLECTIONS`:**
  - Remaining `src/lib/common`, `src/lib/nogc_sync_mut`, `src/lib/nogc_async_mut` bugs & TODOs.
- **Lane `W4-UI-GRAPHICS-WEBRENDER`:**
  - P1: `wm_guest_css_var_unresolved_blocks_material_admission_2026-08-09` (`src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer.spl`).
  - Software Engine2D / web-render / headless GUI bugs & TODOs runnable on Linux without external display hardware (install `xvfb` if X11 oracle calibration is needed, otherwise keep X11-dependent oracle items honestly scoped).

### Wave 5 — App, SDK, CLI, Package, Test Runner & Tracking Infra (`65` bugs, `88` TODOs)
- **Lane `W5-CLI-SDK-PKG`:** `src/app/cli`, `spm`, `simple_build_runner`, `simple_mcp_server`, `simple_lsp_mcp_server`, `23` package TODOs, `10` build TODOs.
- **Lane `W5-TEST-CHECK-INFRA`:** `simple_test_runner`, `scripts/check/*`, `13` testing TODOs, `8` maintenance TODOs, `8` bug-tracker hygiene TODOs, `todo:1583` (`Resolve release structural CI failures`).
- **Lane `W5-CONTAINER-ORCH`:** Non-frozen container/orchestrator contract & provider bugs/TODOs (`9` container TODOs, `16` orchestrator TODOs; note live Podman `todo:491` requires host `podman` install or stays blocked honestly until provisioned).

### Wave 6 — SimpleOS & QEMU In-Tree Closure (`22` bugs, `40` TODOs)
*Split into Phase 6A (immediate in-tree compiler/target/stub fixes, no QEMU needed) and Phase 6B (live QEMU guest boot verification once QEMU+OVMF is installed).*

- **Host Provisioning Gate (for Phase 6B):**
  ```bash
  sudo apt-get update && sudo apt-get install -y \
    qemu-system-x86 qemu-system-misc qemu-system-arm qemu-utils ovmf
  ```
  Verify `qemu-system-x86_64 --version`, `qemu-system-riscv64 --version`, `qemu-system-aarch64 --version`, `/dev/kvm` r/w access, and OVMF firmware paths.
- **Lane `W6A-INTREE-COMPILER-TARGET` (runs immediately in parallel with W3–W5):**
  - P1s:
    - `baremetal_entry_closure_class_instantiation_fault_2026-07-06` (`src/app/cli/native_build_main.spl`)
    - `self_hosted_simpleos_target_native_build_crash_2026-07-11` (`src/app/cli/native_build_main.spl`)
    - `bytespan_starts_with_dropped_from_kernel_closure_weak_nil_stub_2026-07-28` (`src/compiler_rust/.../stubs.rs`)
    - `simpleos_native_build_entry_closure_codegen_defects_2026-07-17` (`src/compiler_rust/.../lowering_core.rs`)
    - `simpleos_freestanding_nil_array_init_optimizer_guard_fold` (`scripts/os/fsexec_mkimg_simple.spl`)
  - Remaining `17` in-tree SimpleOS/QEMU P2/P3 bugs + `todo:1397` (Stage 3 native AST cache replay).
- **Lane `W6B-QEMU-LIVE-BOOT` (runs as soon as QEMU+OVMF is available on host):**
  - SimpleOS `x86_64` QEMU boot & HAL specs (`todo:1246`, `test/01_unit/os/kernel/arch/x86_runtime_hal_boundary_spec.spl`).
  - SimpleOS `riscv64` OpenSBI guest boot SPipe specs (`todo:1215`, `test/03_system/app/simpleos/feature/simpleos_rv64_opensbi_guest_boot_spec.spl`).
  - SimpleOS `aarch64` QEMU AAVMF boot layout (`todo:1190`).
  - SimpleOS WM QEMU render provenance (`todo:1276`) & SOSIX unification rows (`todo:187`).
  - FreeBSD QEMU bootstrap verification from Linux host (`todo:319`, `todo:961`, `todo:345`, `todo:374`) via canonical `sh scripts/check/check-freebsd-bootstrap-qemu.shs --smoke` and `--full`.

### Wave 7 — SimpleOS Frozen Repo Closure (`42` bugs in `ormastes/simple-os`)
*Respects `config/check/frozen_migrated_sources.sdn` (`simple-os`, `simple-os-examples`).*

1. Clone/sync a dedicated checkout of **`https://github.com/ormastes/simple-os`** (e.g., `/home/yoon/dev/simple-os`), pointing its compiler toolchain at our freshly built P4 `simple` binary.
2. Execute parallel SimpleOS kernel/driver/compositor fix lanes in `ormastes/simple-os`:
   - **Lane `W7-ARCH-BOOT` (P1s):** `rv64_web_gate_arm64_import_leak_and_storage_2026-06-15`, `simpleos_x86_64_baremetal_link_ud2_fault_symbol_2026-07-17`, `x64_freestanding_char_code_at_dynamic_text`, `simpleos_scenario_runner_no_selfhosted_binary_deployed_2026-08-06`.
   - **Lane `W7-GUI-VIRTIO` (P1s):** `compositor_backend_duplicate_trait_owner_2026-11-07`, `virtio_gpu_dma_sync_lost_in_transplant_2026-11-07`.
   - **Lane `W7-P2P3`:** Remaining `36` `src/os` / `examples/09_embedded/simple_os` P2/P3 bugs.
3. Land PRs in `ormastes/simple-os`, run QEMU verification against each fix, and for release-1.0.0 compatibility either:
   - Close tracking entries in `ormastes/simple` referencing the verified upstream `ormastes/simple-os` PR + QEMU receipt, OR
   - Backport minimal compatibility fixes with `Allow-Frozen-Legacy-Update: simple-os` + upstream commit ref where `ormastes/simple` tests still execute the frozen copy.

### Wave 8 — Other Frozen Standalone Product Closure (`5` bugs, `2` TODOs)
- Check out **`https://github.com/ormastes/simple-caret-suite`** (`5` bugs + `1` TODO, incl. `caret_cs_jit_lane_never_frees_rss_growth_2026-11-14`) and **`https://github.com/ormastes/simple-ide`** (`1` TODO).
- Fix, verify with the new P4 `simple` binary, land upstream PRs, and close/sync tracking entries in `ormastes/simple`.

### Wave 9 — Hardware / External Lab / Cross-OS Audit & Honest Disposition (`22` bugs, `19` TODOs)
- **Locally verifiable on this host:** Linux Vulkan software/hardware checks (`vulkaninfo` available) and simulator-backed specs (GHDL/Verilator if installed).
- **Physically absent hardware / external OSes:** Cosmos+ NVMe firmware (`todo:185`), CUDA GPU hardware (`todo:1578`), physical Lauterbach T32 / JTAG / RPi / A9 board, Windows/macOS-only performance matrices (`todo:735`, `todo:1579`, `todo:870`).
  - **Strict honesty rule:** Re-verify applicability & blockers (`bug_blockers` / `todo_blockers`), reclassify any mis-tagged Windows/macOS-only rows out of `common` into `platform_specific` with `confidence=reviewed`, and keep physically unverifiable hardware items explicitly `blocked` with concrete resume conditions — NEVER mark hardware-untested items `fixed`/`closed`.

---

## 3. Execution Protocol & Single-Writer Tracking Loop

1. **Per-Lane Workflow (all waves):**
   - Branch from `origin/release/1.0.0` in an isolated worktree (`/home/yoon/dev/wt-rel100-<lane>`).
   - Reproduce bug / verify acceptance criterion on P4 `simple` (`--compile-mode=file`).
   - Implement minimal fix + real regression spec (`>= 2` distinct `_spec.spl` paths for every bug closure).
   - Run all 7 mandatory gates + exact-head self-review (`0 P0 / 0 P1`).
   - Emit per-lane tracking receipt file (`doc/08_tracking/evidence/<lane>_receipts_2026-12-27.md`) when running in parallel; merge code PR immediately.
2. **Single-Writer DB Sync Cadence (end of every wave/batch):**
   - One dedicated sync PR ingests all batch receipts, updates `doc/08_tracking/bug/bug_db.sdn` and `doc/08_tracking/todo/todo_db.sdn` (preserving frozen primary table widths: `bugs=10`, `todos=11`, plus v2 side tables), runs `sh scripts/check/reseal-sdn-crc32.shs` one file per call, deletes superseded `.xxh3_*.csm` seals, validates `check-sdn-crc32-sealed.shs` + `check-bug-close-evidence.shs`, and updates the live scorecard below.
3. **Final Closure Scorecard Targets:**
   - **Wave 0:** Full Linux `x86_64` `P3b -> P4a -> P4b -> Stage 5 -> check-slim-core-acceptance.shs` GREEN in default `--compile-mode=file` without `SIMPLE_MIR_FN_SCOPE_CHECKPOINT_INTERVAL=0`.
   - **Waves 1–5 (In-tree Linux + Common):** `0` open P0/P1 bugs, `0` stale `verification_pending` items, all actionable P2/P3 bugs (`297`) and TODOs (`379`) closed with P4 receipts.
   - **Wave 6 (In-tree SimpleOS + QEMU):** All `22` bugs + `40` TODOs fixed and QEMU-verified (once host QEMU+OVMF is provisioned).
   - **Waves 7–8 (Frozen standalone repos):** All `47` bugs + `2` TODOs fixed & verified in `ormastes/simple-os`, `ormastes/simple-caret-suite`, and `ormastes/simple-ide` and reconciled in `ormastes/simple`.
   - **Wave 9 (HW/External Lab):** `100%` v2-reviewed; all locally verifiable items closed, physically absent hardware items honestly documented under `blocked` with zero fabricated receipts.

---

## 4. Final Closure Scorecard & Honest Status Update (2026-12-29 at `e0b8367e96`)

- **Wave 0 (`P3b -> P4a -> P4b -> P4b-selfhost -> 9/9 Stage 5 Essentials -> check-slim-core-acceptance.shs -> P4b:internal-linker-gate`):** **100% PASS** strictly in canonical **`--compile-mode=file` (`file -> obj`)** WITHOUT `SIMPLE_MIR_FN_SCOPE_CHECKPOINT_INTERVAL=0`.
  - `P4a` `bin/simple-debug`: `114,781,744` B (`sha256=39d35631a6334059c68cd28314a25c418d5d27da346c01d123d975e3c702f561`) + `9/9` debug `.so` + `G-P4A-DYN-SPY-SANITY` PASS
  - `P4b` `bin/simple`: `54,234,432` B (`sha256=0cab0412b8886e9ccb4e320bea38ee8e56e44a77e63d925c07504747406108b1`) + `9/9` release `.so` + `9/9` Stage 5 tools + `check-slim-core-acceptance.shs` PASS
  - `P4b -> P4b` `bin/simple-ilg` (with PR `#22072`): `34,350,624` B (`sha256=84dcad547913e9c8e42a783c8cd4d34b6fae52234698abe77bc48d3416ab5444`)
  - `P4b:internal-linker-gate` `internal-linker/simple` (`SIMPLE_LINKER=internal`, `[linker] engine=internal:elf`): `102,453,568` B (`sha256=ff1110befa9fffff5c466369d99cfdb69d26cb6f4df5ae7d23d916132a838969`), `--version` -> `Simple v1.0.0-rc.1`, default Hello (`26,280` B, `b10a79dd...` -> `hello`) and `SIMPLE_LINKER=internal` Hello (`65,456` B, `22caa946...` -> `hello`) both **PASS**.
  - Full 34-artifact SHA-256 ledger recorded in companion plan `doc/03_plan/release/1.0.0/x86_64_linux_bootstrap_sdk_compiler_lib_carbon_plan_2026-12-25.md`.
- **Final Repo-Wide Tracking Counts on `release/1.0.0` (`e0b8367e96`):**
  - **Bugs (`4,648` total):** **`4,160` closed**, **`0` open P0**, **`0` open P1**, `488` non-closed across all platforms/HW/QEMU/frozen repos (`252` open: `124` P2, `127` P3, `1` P4; `230` `verification_pending`: `3` P0, `53` P1, `118` P2, `56` P3; `6` blocked).
  - **TODOs (`1,332` total):** **`918` closed**, `414` non-closed across all platforms/HW/QEMU/frozen repos (`274` open, `131` `verification_pending`, `9` blocked).
- **Key Closures Landed in This Final Carbon Campaign (`2026-12-28`..`2026-12-29`):**
  - **Zero open P0/P1 bugs achieved:** Closed last open P1 `native_field_of_untyped_object_reads_slot_zero_2026-12-23` (`#22038`), 3 P1 SMF + 1 P1 SCV bugs (`#21962` Batch V40 via `check-smf-image-native.shs` 22/22 PASS), 4 P1 `vp` bugs (`#22050` Batch V41), 11+ P2 compiler/seed/SimpleOS bugs (`#21923`, `#21926`, `#22064` + `ormastes/simple-os#671`, `#22067`, `#22074`, `#22076`, `#22080`, `#22096`, `#22098`, `#22116`, `#22119`), and 5 P1 TODOs (`#448`, `#1269`, `#905`, `#913`, `#790` via `#21925`, `#21927`, `#21931`, `#21947`), plus unblocked `P4b:internal-linker-gate` (`#21990`, `#22072`, `#22195`) and fixed live `coff_link_spec.spl` 48/48 PASS (`#22041`).
- **Remaining Honest Blockers (Unchanged Host/Policy Reality):**
  - **Wave 6B (QEMU/OVMF Live Boot):** Host lacks `qemu-system-{x86_64,riscv64,aarch64}` and `/usr/share/OVMF`; requires host provisioning or QEMU-enabled Linux runner.
  - **Waves 7–8 (Frozen Standalone Products):** Remaining `src/os`, `simple-caret-suite`, `simple-ide`, and `simple-browser` items require upstream fixes in their dedicated repositories per `config/check/frozen_migrated_sources.sdn` (`ormastes/simple-os#671` demonstrated and completed the upstream-first + backport-trailer flow for `python_style_format_specs_literal_on_self_hosted_2026-12-23`).
  - **Wave 9 & Real Live Residuals:** Physical baremetal board, non-Linux OSes (Windows/macOS/FreeBSD/aarch64), Decision 44 (`native_mut_parameter_replacement_lost_2026-12-24`), FullCLI 7,005-module `MemoryMax=50G` & `THREADS=1` MIR section slope profiles, erased struct/tuple `any`-boxing residual in `spec.spl`, and `#1513` >6 GiB TUI spec RSS remain honestly open/`verification_pending`.
