# Thor (`linux_aarch64`) Full Remains Closure Ledger — 2026-12-28

**Host:** `thor` (`linux_aarch64`, 14 CPUs, 122 GiB RAM, **0 B swap**)
**Build Policy:** Strict `file -> obj` ONLY (`SIMPLE_FILE_WORKERS=1`; no phased HIR/MIR/OBJ).
**Toolchains Used:** Pure-Simple `W16` (`/tmp/carbon-selfhost-w16/phase3-a/simple`, LLVM-23, `sha256: 4dc73a35...`, built from `6b81229f0ba`), `RC87`, `W17-B` SMF tools (`/tmp/w17-smf/simple_smf_run`, `/tmp/w17-smf/obj2smf`), and Dec 24 Rust seed (`sha256: fdfad87d...`, seed-only / interpreter fallback).
**Baseline Commit:** `5ec19947926`
**Post-`W18-C` Snapshot Commit:** `37eb495080c` (PR `#21879` merged on `release/1.0.0`)

---

## 1. Exact Before vs After Counts (`UNPARSED=0`, `MALFORMED=0`)

### Bug Shards (`4,648` `.sdn` files, parsing BOTH `bugs |` and `bugs_active |`)

| Status | `5ec19947926` | `37eb495080c` | Delta | Severity Breakdown at `37eb495080c` |
|---|---:|---:|---:|---|
| `closed` | 3,860 | 4,005 | **+145** | P0: 46, P1: 1,154, P2: 1,512, P3: 1,283, P4: 10 |
| `fixed` (terminal) | 51 | 13 | **-38** | P2: 11, P3: 2 |
| **Total Terminal (`closed` + `fixed`)** | **3,911** | **4,018** | **+107** | — |
| `verification_pending` | 403 | 302 | **-101** | P0: 5, P1: 77, P2: 153, P3: 67 |
| `open` | 307 | 303 | **-4** | P1: 15, P2: 163, P3: 124, P4: 1 |
| `blocked` | 26 | 24 | **-2** | P0: 1, P1: 4, P2: 12, P3: 7 |
| `verification` | 1 | 1 | 0 | P2: 1 (`web_wm_entry_native_build_fails_2026-12-25`) |
| **Total (`UNPARSED=0`)** | **4,648** | **4,648** | **0** | `4,018` terminal + `630` non-terminal |

The 13 shards currently in `status=fixed` at `37eb495080c` are all terminal/verified (distinguished explicitly from `status=closed`):
- `W17-B` SMF closures (5 P2): `smf_image_loader_runs_x86_64_only_2026-12-25`, `smf_image_relro_data_stays_writable_2026-12-24`, `smf_package_refuses_aarch64_mapping_symbols_2026-12-25`, `smf_package_refuses_module_without_code_2026-12-23`, `smf_unknown_machine_byte_read_as_x86_64_2026-12-25`.
- `W19-A` compiler/runtime closures (4 P2, 2 P3): `native_equality_with_untyped_mixed_literal_2026-12-24`, `native_unwrap_of_optional_generic_struct_forgets_type_2026-12-24`, `private_stdlib_imports_refused_outside_baseline_checkout_2026-12-23`, `selfhosted_unparsable_hole_in_text_kept_without_message_2026-12-26`, `table_aes_remaining_in_c_runtime_2026-12-23`, `ufcs_free_function_call_unresolved_run_2026-12-23`.
- Upstream seed memory closures (2 P2): `seed_array_option_local_memory_growth_2026-12-11`, `seed_live_scope_object_retention_2026-12-11`.

### TODO Database (`doc/08_tracking/todo/todo_db.sdn`, `1,344` rows, `MALFORMED=0`)

| Status | `5ec19947926` | `37eb495080c` | Delta | Priority Breakdown at `37eb495080c` |
|---|---:|---:|---:|---|
| `closed` | 892 | 903 | **+11** | P0: 2, P1: 100, P2: 384, P3: 416, P4: 1 |
| `open` | 218 | 216 | **-2** | P2: 123, P3: 93 (`N2 -> P2` fixed in `#21830`) |
| `verification_pending` | 98 | 90 | **-8** | P0: 1, P1: 47, P2: 19, P3: 23 |
| `blocked` | 136 | 135 | **-1** | P0: 3, P1: 95, P2: 26, P3: 11 |
| **Total (`MALFORMED=0`)** | **1,344** | **1,344** | **0** | `903` closed + `441` non-closed |

---

## 2. PRs Merged by This Campaign on `release/1.0.0`

| Wave | PR | Merge Commit | Summary & Verified Closures |
|---|---|---|---|
| `W17-A` | `#21818` | `7256fb36b8a` | Closed **33 net-new** verified shards (post-`#21814`): last baseline `status=fixed` shard (`seed_four_ownership_tests_fail_on_release_2026-12-23`), 9 P1s (`ctor_misspelt`, `gradients`, `native_font_atlas`, `native_object_key`, `software_frame`, `test_db_struct_name_collision`, `web_paint`, `web_unchanged`, `wffi_with_bytes`), and 23 P2/P3 `VP` shards. |
| `W17-D` | `#21819` | `0cbaffba454` | Implemented 8 shared-file RV64 user-mode hooks (`user_address_space.spl`, `scheduler_task_mgmt.spl`, `scheduler_lifecycle.spl`, `irq_routing.spl`, `syscall_device.spl`, `arch/riscv64/interrupt.spl`, `os_main.spl`, `arch/riscv64/boot.spl`); verified `riscv64_boot_allocator_contract_spec.spl` + 6 x86_64 C tests. |
| `W17-C` | `#21822` | `07072daaba6` | Wired ARM64 FAT32 cache refresh into `one_writer_probe_entry.spl` & `vfs_boot_state.spl`; updated `arm64_one_writer.shs`; routed `linker_limine.ld` to `freestanding_runtime.c` with 17 AArch64 `mrs`/`msr`/barrier wrappers (`clang -target aarch64-unknown-none-elf` PASS, 30/30 `rt_*`). |
| `W18-A` | `#21824` | `7d45e0e099c` | Added `"runtime_any_ops"` to `native_program_run.spl` and `generic_add_wide_native_spec.spl` (1/1 PASS); triaged all 15 open P1 shards live on `W16` LLVM-23 (pinpointed `inference_expr.spl:1792` skipping `StringLit` interp typecheck). |
| `W19-B` | `#21825` | `dc232051b2b` | Closed **10** live-verified P2/P3 non-compiler `VP` shards (`assistant_history_path`, `dashboard_assistant_views`, `dom_republish`, `draw_ir_covered_check`, `draw_ir_shadow_knockout`, `gui_shell_core`, `hand_written_constant_time_loops`, `mcp_nogc_async_lazy_server`, `signal_trap_without_exit`, `specs_compare_a_text_with_itself`). |
| `W18-B` | `#21827` | `c7f83cd54ec` | Closed **7** live-verified P1 `VP` shards (`native_none_payload_of_if_val_reads_not_nil`, `selfhosted_float_pow_answers_one`, `selfhosted_top_level_overload_runs_last_definition`, `selfhosted_method_overload_runs_last_definition`, `native_u64_array_copy_reads_an_eighth`, `native_u64_optional_payload_read_as_box`, `check_command_rejects_every_file_cold_hir_mismatch`). |
| `W17-B` | `#21829` | `0c118117d17` | Implemented AArch64 whole-object-image SMF relocation wire types `6..15`, 24-byte call/trap veneers, `.data.rel.ro` `PROT_READ` hardware RELRO sealing, and 1532/1532 host symbol table; `check-smf-image-native.shs` PASS 23/23; closed **5** SMF P2 shards; bumped `compiler_codegen` `2.111.0`, `compiler_driver` `1.124.0`. |
| `W19-Sync-A` | `#21830` | `2074d0ca053` | Repaired 19 orphan malformed rows in `todo_db.sdn` (`0` malformed); normalized `#417` (`N2 -> P2`); closed **4** TODOs (`#1231`, `#1232`, `#1504`, `#1560`), unblocked `#377` & `#1513`, refreshed 18 stale notes. |
| `W19-A` | `#21831` | `21d3667bb30` | Closed **6** live-verified P2/P3 compiler/runtime `VP` shards (`private_stdlib_imports_refused_outside_baseline_checkout`, `table_aes_remaining_in_c_runtime`, `ufcs_free_function_call_unresolved_run`, `native_equality_with_untyped_mixed_literal`, `native_unwrap_of_optional_generic_struct_forgets_type`, `selfhosted_unparsable_hole_in_text_kept_without_message`). |
| `W18-C` | `#21879` | `37eb495080c` | Fixed sole Phase-3 self-hosting blocker from `W18` Run 4 (`src/compiler/50.mir/hir_declaration_decoder_v1.spl`, 18 `[ERROR]` / 37 `error[E1003] [E-OPTION-INTO-PLAIN]`); added `hir_declaration_decoder_v1_option_plain_spec.spl` (2/2 PASS; `native_mir_shard_export_spec.spl` 5/5 PASS); bumped `compiler_mir` `2.219.0 -> 2.220.0`; recorded honest Run 3/4 RSS telemetry (`63.02/67.55 GiB` tree, `25.15/25.58 GiB` single, `1706/1768` `.done`, `0` `[E-RETURN-TYPE]` hits) and live `W16`/Seed verifications across 9 bug shards. |
| `W19-Sync-B` | *(this PR)* | *(pending merge)* | Refreshed TODO `#439` and `#1606` with `W18-C` telemetry and landed this closure ledger. |

**Our campaign direct closures:** **+61 net-new bug closures** (`33 + 10 + 7 + 5 + 6`) + **4 TODO closures** (`#1231`, `#1232`, `#1504`, `#1560`), plus the `hir_declaration_decoder_v1.spl` self-hosting fix, AArch64 SMF wire types `6..15`, RV64 shared user-mode hooks, and ARM64 FAT32/Limine runtime wiring.

**Concurrent upstream `release/1.0.0` closures landed during this window** (attributed separately, not double-counted in our `+61`): `#21814` (baseline `fixed` cleanup), `#21859` (`compiler_mir 2.219.0`), `#21861` (`Result::Err` decode), `#21862` (`compiler_hir 3.118.0` `StringLit` interp typecheck), `#21864`, `#21865` (RSS-CAP sibling abort/retry), `#21866` (Batch V34, 19 Linux x86_64 bugs), `#21868` (Batch T3, 7 TODOs), `#21869` (Batch V35, 3 bugs), `#21871` (Metal buffer lifetime), `#21872` (Darwin/backend_c/spm), `#21873` (Win MSVC), `#21876` (VP Batch 5, 7 P1 compiler bugs), `#21877` (ARM64 virtio-net/rng/DMA).

---

## 3. Categorized Remaining Non-Closed Items at `37eb495080c`

No remaining item was force-closed. Every item below stays honestly `open`, `verification_pending`, `verification`, or `blocked` for a concrete technical or host-capability reason on `thor` (`linux_aarch64`, 0 B swap).

### Remaining Non-Terminal Bugs (`630` total: `open=303`, `verification_pending=302`, `blocked=24`, `verification=1`)

| Category | Count | Why Not Closable on `thor` Today |
|---|---:|---|
| Windows / MSVC / PE-COFF off-host | 205 | Requires Windows host + MSVC/`clang-cl` toolchain |
| External tools / GPU / FPGA / physical HW / missing sysroot | 158 | Requires missing tools (`lean`, `ghdl`, `openocd`, `vivado`, `verilator`, `grub-efi-amd64-bin`, `sshpass`, `rv32` sysroot) or physical boards / GPUs / non-coherent DMA hardware |
| Stage-3/4 self-hosted bootstrap / SMF direct-compile gated | 73 | Requires an admitted post-`W17-B` / post-`#21879` Stage-3/Phase-4 compiler binary (e.g., `selfhosted_run_refuses_smf_it_compiled_2026-12-23` verified `W16` emits pre-`W17-B` reloc type 5; `declared_return_type_not_enforced_2026-08-09` awaits post-`1a4e912dd670` bootstrap replay; `web_wm_entry_native_build_fails_2026-12-25` awaits Phase-4 RC) |
| SimpleOS / QEMU / multi-arch target verification & fixes | 68 | Requires remaining guest/OS fixes (e.g., `arm64_mount_table_shows_old_data_2026-12-24` `mutex.spl` `SPL-PAT-001` under `W16`, x86_64 fork syscall 57, HDA preflight) or full multi-arch QEMU boot slots |
| Compiler / MIR / HIR / Rust-seed live defects & VP | 42 | Live-reproduced bugs needing deeper compiler/seed fixes (e.g., `native_struct_or_list_bound_from_unwrapped_place_aliases_it`, `native_mut_parameter_replacement_lost`, `seed_jit_accessor_of_result_or_own_test_method_element_reads_as_option`, 15 open P1s) |
| macOS / Darwin / Metal / Mach-O off-host | 33 | Requires macOS/Apple Silicon host + Metal/AppKit/codesign |
| Cranelift backend (aarch64 host uses LLVM) | 27 | Cranelift-specific routes/JIT PLT x86_64-only paths |
| Stage-2/3 RSS cap & memory-growth verification | 12 | `W18` Run 3/4 measured `63.02 / 67.55 GiB` tree RSS (exceeds `63.5 GiB` cap at 8 workers) and `25.15 / 25.58 GiB` single-worker RSS (exceeds `16 GiB` criterion); plus `verification-campaign-test.shs` `FAIL: failure-status-89` |
| Other / general compiler, runtime, stdlib, or tooling | 7 | Deeper design/owner decisions (e.g., `editor_gui_spec_reads_moved_definitions_in_old_files_2026-12-24` now 79/80 + awaiting spec-only close policy) |
| FreeBSD guest VM off-host | 4 | Requires FreeBSD 14.4 guest `--full` run (`bootstrap_portability_prefix_owner_drift_2026_10_12` etc.) |
| GUI / Web / UI / Editor / Browser verification & fixes | 1 | Awaiting Phase-4 / live-screen verification |
| **Total Non-Terminal Bugs** | **630** | Exact partition (`4,005 closed + 13 fixed + 630 = 4,648`) |

### Remaining Non-Closed TODOs (`441` total: `open=216`, `blocked=135`, `verification_pending=90`)

| Category | Count | Why Not Closable on `thor` Today |
|---|---:|---|
| External tools / GPU / FPGA / physical HW | 155 | Missing external toolchains, GPUs, FPGAs, or hardware |
| Stage-3/4 bootstrap / Phase-4 / RSS gated | 138 | Awaits admitted Stage-3/Phase-4 compiler & RSS reduction (`#439`, `#1606`, etc.) |
| Windows / MSVC off-host | 86 | Requires Windows host / MSVC |
| macOS / Darwin / Metal / iOS off-host | 24 | Requires macOS / iOS host |
| SimpleOS / QEMU / multi-arch | 17 | Remaining SimpleOS multi-arch work & QEMU E2E gates |
| Compiler / backend / linker / SMF | 11 | Deferred compiler/backend/SMF epics |
| FreeBSD guest VM off-host | 5 | Requires FreeBSD guest VM |
| Other / general feature, tooling, docs, or cleanup | 4 | Policy/owner decisions & backlog cleanup |
| GUI / Web / UI / Editor / Browser | 1 | Live-screen/UI verification |
| **Total Non-Closed TODOs** | **441** | Exact partition (`903 closed + 441 = 1,344`) |

---

## 4. `W18` Build Telemetry Summary (`file -> obj`, `SIMPLE_FILE_WORKERS=1`, `0 B` Swap)

| Run | Mode / Budget | Duration | Result | Peak Tree RSS | Peak Single RSS | Min Avail RAM | Cache Reached |
|---|---|---:|---|---:|---:|---:|---|
| Run 1 | `threads=4`, default 6 GiB (under concurrent `rc-full`) | 1,200s | `rc=124` | 2.86 GiB | 2.31 GiB | 59.5 GiB | 64 `.o` |
| Run 2 | `threads=6`, 60 GiB budget (idle `thor`) | 1,800s | `rc=124` | 21.0 GiB | 4.0 GiB | 98.9 GiB | 693 `.hir`, 151 `.o` |
| Run 3 | `threads=8`, 75 GiB budget (idle `thor`) | 7,200s | `rc=124` | 63.02 GiB | 25.15 GiB | 54.1 GiB | 1,811 `.hir`, 759 `.o`, 899 `.done` |
| Run 4 | `threads=8`, 75 GiB budget (idle `thor`) | 12,600s | `rc=124` | 67.55 GiB | 25.58 GiB | 50.7 GiB | 3,276 `.hir`, 1,475 `.o`, **1,706/1,768 `.done`** |

Run 4 completed with **0** `[E-RETURN-TYPE]` hits and exactly **1** failing module (`compiler.mir.hir_declaration_decoder_v1`), fixed and regression-tested in PR `#21879`.
