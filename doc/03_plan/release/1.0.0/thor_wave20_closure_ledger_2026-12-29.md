# Thor (`linux_aarch64`) Wave 20 Closure Ledger — 2026-12-29

**Host:** `thor` (`linux_aarch64`, 14 CPUs, 122 GiB RAM, **0 B swap**)
**Build Policy:** Strict `file -> obj` ONLY (`SIMPLE_FILE_WORKERS=1`; no phased HIR/MIR/OBJ).
**Toolchains Used:**
- Fresh LLVM-23.1.8 Rust seed (`8dd3226e444`, `sha256: def3fb0b15849e33d2f91f02b4465069fc71e38675cf422bd349dc12b6449d3c`)
- Pure-Simple `W16` (`/tmp/carbon-selfhost-w16/phase3-a/simple`, LLVM-23, `sha256: 4dc73a35...`, built from `6b81229f0ba`)
- Upstream `P4b` (`linux_x86_64`, `sha256: 0cab0412b8886e9ccb4e320bea38ee8e56e44a77e63d925c07504747406108b1`, source `903f4d0145`) cited via merged Batch V36/V37 evidence
**Baselines:** `26cd118c5cb` (post-`W19-Sync-B`) and `e2b722b8799` (post-`#21896`/`#21898`, pre-Wave-20)
**Post-Wave-20 Snapshot:** `dac6f838e6a` + W20-E (`#1374`, `#1520` closed in `doc/08_tracking/todo/todo_db.sdn`)

---

## 1. Exact Before vs After Counts (`UNPARSED=0`, `MALFORMED=0`, `DUPLICATES=0`)

### Bug Shards (`4,648` `.sdn` files, parsing BOTH `bugs |` and `bugs_active |`)

| Status | `26cd118c5cb` | `e2b722b8799` | `HEAD` (`dac6f838e6a`) | Delta vs `26cd118c5cb` | Delta vs `e2b722b8799` | Severity Breakdown at `HEAD` |
|---|---:|---:|---:|---:|---:|---|
| `closed` | 4,005 | 4,012 | **4,057** | **+52** | **+45** | P0: 49, P1: 1,171, P2: 1,539, P3: 1,288, P4: 10 |
| `fixed` (terminal) | 13 | 13 | 13 | 0 | 0 | P2: 11, P3: 2 |
| **Total Terminal (`closed` + `fixed`)** | **4,018** | **4,025** | **4,070** | **+52** | **+45** | — |
| `verification_pending` | 302 | 295 | **250** | **-52** | **-45** | P0: 2, P1: 60, P2: 126, P3: 62 |
| `open` | 303 | 303 | 303 | 0 | 0 | P1: 15, P2: 163, P3: 124, P4: 1 |
| `blocked` | 24 | 24 | 24 | 0 | 0 | P0: 1, P1: 4, P2: 12, P3: 7 |
| `verification` | 1 | 1 | 1 | 0 | 0 | P2: 1 (`web_wm_entry_native_build_fails_2026-12-25`) |
| **Total (`UNPARSED=0`)** | **4,648** | **4,648** | **4,648** | **0** | **0** | `4,070` terminal + `578` non-terminal |

### TODO Database (`doc/08_tracking/todo/todo_db.sdn`, `1,344` rows, `MALFORMED=0`, `0` orphan blank lines, strictly `1` `.xxh3_*.csm` sidecar)

| Status | `26cd118c5cb` | `e2b722b8799` | `dac6f838e6a` | Post-W20-E (`HEAD`) | Delta vs `26cd118c5cb` / `e2b722b8799` | Priority Breakdown Post-W20-E |
|---|---:|---:|---:|---:|---:|---|
| `closed` | 903 | 903 | 911 | **913** | **+10** | P0: 2, P1: 102, P2: 386, P3: 422, P4: 1 |
| `open` | 216 | 216 | 216 | **214** | **-2** | P2: 121, P3: 93 |
| `verification_pending` | 90 | 90 | 82 | **82** | **-8** | P0: 1, P1: 45, P2: 19, P3: 17 |
| `blocked` | 135 | 135 | 135 | 135 | 0 | P0: 3, P1: 95, P2: 26, P3: 11 |
| **Total (`MALFORMED=0`)** | **1,344** | **1,344** | **1,344** | **1,344** | **0** | `913` closed + `431` non-closed |

---

## 2. Wave 20 PRs Merged on `release/1.0.0`

| Lane | PR | Merge Commit | Summary & Verified Outcomes |
|---|---|---|---|
| `W20-B` | `#21905` | `ad19a150657` | Fresh LLVM-23.1.8 Rust seed (`sha256: def3fb0b1584...`, `8dd3226e444`); **7** Rust-seed bug shards closed (`seed_accessor_assigned_to_plain_variable_unchecked`, `seed_any_join_raw_scalar_arm`, `seed_interp_large_u64_assignment_and_list_signed`, `seed_jit_char_accessor_equals_nil_false_on_empty_array`, `seed_named_enum_payload_args_bound_by_position`, `seed_native_tested_accessor_of_text_array_refused`, `seed_interpreter_float_modulo_zero_stops`), 2 LLVM P1 closures corroborated (`#21902`/V36: `seed_llvm_empty_float_accessor_present`, `seed_llvm_generic_instance_method_prints_address`), 4 held honestly. |
| `W20-C` | `#21906` | `39b8a388ad0` | Native MIR/LLVM VP sweep on `W16` LLVM-23; **9** P2 bugs closed (`native_if_val_on_option_binder_reuses_outer_presence`, `native_list_of_optional_float_and_integer_literal_crashes`, `native_match_optional_read_unsupported_arm`, `native_min_max_of_text_list_refused`, `native_present_own_none_taken_by_some_arm`, `native_result_var_reads_an_err_of_another_record`, `native_u8_range_slice_loses_packed_backing`, `native_untyped_result_f32_tuple_payload_exits_97`, `untyped_parameter_beside_default_not_tagged_from_surface`), 1 upstream (`native_build_failed_link_discards_compiled_objects`, closed in `6a4c7e57882`), `native_struct_or_list_bound_from_unwrapped_place_aliases_it` P1 root cause pinned (`init_is_postfix_unwrap` at `mir_lowering_stmts.spl:1650-1657`, deferred for PR `#21895`), 4 held honestly. |
| `W20-A` | `#21908` | `ae39a778d23` | **5** bugs closed (`cli_depgraph_routed_to_missing_app`, `module_level_assert_refused_by_self_hosted_parser`, `parser_case_none_with_guard_rejected`, `none_refused_for_any_parameter_on_flat_parser_route`, `transient_walk_misses_text_pointer_below_64k`), `pure_transient_scope_reused_array_address` P1 corroborated on `W16` (closed upstream in `6a4c7e57882`), `test/03_system/gui/editor_gui_spec.spl:749` fixed (`80/80 PASS`), `verification-campaign-test.shs` PASS receipt recorded on `stage2_compiler_tests_rss_cap_memory_growth`, 12 held honestly (10 P2/P3 VP + `editor_gui_spec_reads_moved_definitions_in_old_files` + `pure_transient_scope_reused_array_address` `rg` tool check). |
| `W20-D` | `#21909` | `dac6f838e6a` | Fixed `src/lib/nogc_sync_mut/concurrent/mutex.spl` (`: i64?` annotations at lines 151, 244, 261, 286; `simple_nogc_sync_mut 1.198.0 -> 1.198.1`), `arm64_one_writer.shs` 0 errors / 0 `SPL-PAT-001` (86 `.o` cached), implemented `rt_tagged_add` in all 4 freestanding SimpleOS C runtimes (`riscv64`, `aarch64`, `arm64`, `x86_64`; all compile cleanly with `clang-23 -ffreestanding -c`), updated 5 shards honestly (`arm64_mount_table_shows_old_data` held `blocked`; `native_generic_add_past_60_bits` kept `open`; `simpleos_dma_clear`, `x86_64_fault`, `starfive_clock` held `verification_pending`). |
| `W20-E` | *(this PR)* | *(pending merge)* | Post-merge TODO DB sweep: closed **2** newly unblocked TODOs (`#1374` via Batch V36 `6a4c7e57882` / PR `#21902`, `#1520` via Batch V37 `d0581b7dc8d` / `fc329665183` / PR `#21907`), appended `todo_acceptance_receipts` + `todo_disposition` rows, resealed `todo_db.sdn` (`xxh3_1889aa7870800f66`, strictly 1 sidecar), verified zero TODO rows reference `mutex.spl`/`arm64_mount_table_shows_old_data`/`native_generic_add_past_60_bits`/`rt_tagged_add`, and landed this ledger. |

**Exact `+52` bug-closure reconciliation (`26cd118c5cb..dac6f838e6a`):**
- **Wave 20 direct closures (21):** `W20-B` (`#21905`): `7` + `W20-C` (`#21906`): `9` + `W20-A` (`#21908`): `5` = **`21`**.
- **Concurrent upstream `release/1.0.0` closures (31):**
  - Batch V36 (`#21902`, `6a4c7e57882`): `19`
  - Batch V37 (`#21907`, `d0581b7dc8d` / `fc329665183`): `5` (3 P0 + 2 P2)
  - VP Batch 8 (`#21898`, `e7c2a01a7cb` / `825f8f8d960`): `2`
  - VP Batch 7 (`d9f3710d046`): `2`
  - VP Batch 6 (`d26772b136d`): `1`
  - `check_exits_2_without_message_under_selfhosted_run_2026-12-24` (`ae1465b3d62`): `1`
  - `mcp_native_source_form_gaps_2026_10_11` (`b2c1000c5e9`): `1`
  - *(Note: `#21904` / `fc1e9346714` refreshed the PRSB script disposition registry; 0 bug shards closed.)*
- **Total:** `21 + 31 = 52`.

**Exact `+10` TODO-closure reconciliation (`26cd118c5cb..HEAD`):**
- Batch T4 (`#21903`, `126f4af6980`): `8` (`verification_pending -> closed`)
- `W20-E` (this PR): `2` (`open -> closed`: `#1374`, `#1520`)
- **Total:** `8 + 2 = 10` (`903 -> 913`).

### W20-E TODO Sweep Notes
- **Closed (2):**
  - **`#1374`** (`pure_hosted_tui_missing_runtime_abi_2026-12-13`, P2, `open -> closed`): Batch V36 (`6a4c7e57882`, PR `#21902`, `doc/08_tracking/evidence/p4b_v36_verified_closures_2026-12-29.md`) closed the linked bug with `check-simple-core-runtime-smoke.shs` PASS (all `simple_core` archive parts + 8/8 smoke binaries) on `P4b` (`0cab0412b8886e9c`, `linux_x86_64`, source `903f4d0145`), corroborated on `W16` by W20-A (`ae39a778d23`). Historical pre-fix `rc74-spk` receipt `rcpt_l1e_1374_rc74_fail_20261218` retained unchanged as superseded history.
  - **`#1520`** (`seed_unwrapped_optional_dict_index_field_type_any_2026-12-16`, P2, `open -> closed`): Batch V37 (`d0581b7dc8d` / `fc329665183`, PR `#21907`, `doc/08_tracking/evidence/p4b_v37_p0_verified_closures_2026-12-29.md`) closed the linked bug with `src/app/compiler_entrypoint/inventory_events.spl` compiled cleanly into `P4b` (`0cab0412b8886e9c`, `aot-ef4f9627d8444625865c76feca7ab45ff301768f8f8ae677a9669238480eb54a.o`) alongside 631/631 Rust HIR unit tests PASS.
- **50 pre-existing non-closed TODOs whose primary linked bug is `closed`/`fixed`:** All audited and honestly held because each still has explicit unverified broader scope (Stage-4 qualification, Windows KAT, `SLANG_LIVE=1`, frozen `simple-caret-devhub`, `O(1)` linear dispatch chain, etc.).
- **No-hit check for W20-D / W20-A / W20-C cross-links:** Zero TODO rows in `todo_db.sdn` reference `mutex.spl`, `arm64_mount_table_shows_old_data`, `native_generic_add_past_60_bits`, `rt_tagged_add`, `arm64_one_writer`, `simpleos_dma_clear`, `starfive_clock`, or `unwaited_program` (`#919` is Windows release acceptance; `#1455` is `optimization_passes.spl:74` `fn_self`).

---

## 3. Residual Non-Terminal Bug Breakdown on `origin/release/1.0.0` (`578` total)

Primary classification uses `bug_scope_selectors`, `bug_blockers`, `bug_classification.component_id`, slug, and title (strictly avoiding false hits from historical investigation logs mentioning unrelated hosts). Note that earlier `thor_full_remains_closure_ledger_2026-12-28.md` used broader investigation-log keyword matching.

| Category | Count | `open` | `verification_pending` | `blocked` | `verification` | Severity Breakdown |
|---|---:|---:|---:|---:|---:|---|
| Compiler / MIR / HIR / Rust-seed | 214 | 175 | 35 | 4 | 0 | P1: 15, P2: 129, P3: 69, P4: 1 |
| Stage-3/4 / SMF-direct gated | 115 | 31 | 83 | 1 | 0 | P1: 25, P2: 58, P3: 32 |
| Policy / general *(incl. `web_wm_entry_native_build_fails`)* | 82 | 64 | 17 | 0 | 1 | P1: 1, P2: 38, P3: 43 |
| Windows / MSVC | 42 | 2 | 39 | 1 | 0 | P1: 17, P2: 16, P3: 9 |
| External tools / GPU / FPGA / HW *(incl. Lean 4.30 / board)* | 32 | 10 | 16 | 6 | 0 | P0: 2, P1: 2, P2: 12, P3: 16 |
| SimpleOS / QEMU / multi-arch | 26 | 2 | 16 | 8 | 0 | P1: 5, P2: 19, P3: 2 |
| RSS cap | 26 | 10 | 15 | 1 | 0 | P1: 9, P2: 8, P3: 9 |
| macOS / Darwin | 16 | 2 | 13 | 1 | 0 | P0: 1, P1: 2, P2: 7, P3: 6 |
| Cranelift | 16 | 6 | 9 | 1 | 0 | P1: 1, P2: 10, P3: 5 |
| FreeBSD | 9 | 1 | 7 | 1 | 0 | P1: 2, P2: 5, P3: 2 |
| **Total Non-Terminal Bugs** | **578** | **303** | **250** | **24** | **1** | Exact (`4,070 + 578 = 4,648`) |

### Remaining Non-Terminal `P0` Shards (`3` total)
1. `isolated_thread_raw_worker_argument_heuristic_flake_2026-08-12` (`verification_pending`): awaits physical board `crit_board_native_thread_spawn`.
2. `ownership_flow_transfer_refinement_verification_2026-11-07` (`blocked`): awaits Lean 4.30.0 `FV-OWN-02` refinement proof **and** Stage-4 replay of 3 ownership specs.
3. `stage3_macos_full_graph_hir_sigsegv_2026_09_21` (`verification_pending`): awaits macOS arm64 Stage 2 -> Stage 3 full-graph HIR pass receipt.

---

## 4. Concrete Next-Wave Recommendations (Wave 21)

1. **Fix `init_is_postfix_unwrap` (post-PR `#21895` merge):** Patch `mir_lowering_stmts.spl:1650-1657` so `HirExprKind.Unwrap(_)` runs `maybe_copy_struct_value`, eliminating the decimal-carry aliasing bug in `native_struct_or_list_bound_from_unwrapped_place_aliases_it_2026-12-24` (P1, diagnosed in W20-C `#21906`).
2. **Fresh post-`#21879`/`#21894`/`#21895`/`#21909` pure-Simple Phase-3a rebuild on `thor`:** Replace pre-`W17-B` `W16` to unlock:
   - SMF direct-compile relocation types `6..15` (`selfhosted_run_refuses_smf_it_compiled_2026-12-23` and related Stage-3/4 SMF-gated shards),
   - ARM64 Limine / `arm64_mount_table_shows_old_data_2026-12-24` (now unblocked past `SPL-PAT-001` via `#21909`),
   - Stage-3/4 P0/P1 verification closures (including `ownership_flow_transfer_refinement_verification_2026-11-07`'s Stage-4 replay leg and `pure_transient_scope_reused_array_address` local `thor` `rg` smoke check).
3. **Close remaining P3 Rust-unit-test-only shards:** Add minimal `_spec.spl` reproducer/prevention wrappers for Rust-seed shards held solely for missing SSpec close-evidence wrappers (e.g., W20-B/W20-C holds such as `exists_check_on_plain_number_is_false_for_three_2026-12-25` and the W20-B held seed shards).
4. **Keep off-host / physical-hardware queues honest:** Route the 42 Windows/MSVC, 16 macOS/Darwin, 9 FreeBSD, and 32 external-tool/GPU/FPGA/board shards to their owning host lanes without force-closing on `thor`.
