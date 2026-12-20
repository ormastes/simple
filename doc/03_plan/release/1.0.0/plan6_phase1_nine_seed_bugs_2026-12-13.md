# Simple release/1.0.0 — Phase 1 Nine Seed Bugs & Mem/Perf Execution Plan (plan6)

**Pinned baseline (`release/1.0.0` at plan start):** `f2081baebd234ef2cecde1319cf934f86b865d46`
**Reconciled upstream base (`release/1.0.0` after PR #16820 & #16821):** `94a5870ece92`
**Host & Toolchain:** Windows x86_64 (`rustc +nightly-2026-09-15-x86_64-pc-windows-gnu` + `llvm-mingw-20260922-ucrt-x86_64` clang)
**Sibling plans:** `plan2_p0_p1_release_priority_parallel_2026-12-11.md`, `plan3_special_environment_bootstrap_2026-12-11.md`, `plan4_common_bootstrap_linux_plan_2026-12-11.md`, `plan5_windows_two_lane_execution_2026-12-12.md`.

---

## 1. Scope and Upstream Reconciliation

Nine open Rust seed compiler/codegen and interpreter records were scoped for Phase 1 execution: four compiler/codegen/test rows (Lane A: rows 1, 2, 5, 9) and five interpreter/backend-consumer rows (Lane B: rows 3, 4, 6, 7, 8).

Explicit exclusions:
- Exclude `phase_ladder_linux_phase2_stage1_sigsegv_hir_2026-11-26` (Phase 1->2 HIR transition).
- Exclude Phase 2–7 self-hosted bootstrap execution (no Stage 2–7 claims from Phase 1 seed builds; no writes over `bin/release/**`).
- Exclude unrelated historical `verification_pending` records except where explicitly scheduled in Wave 2 / Wave 3.

### Status of the 9 Records After Upstream PR #16820 & #16821 (`94a5870ece92`)

| # | Priority | Lane | Bug ID | Upstream Status (`94a5870ece92`) | Action / Residual Scope in `plan6` |
|---:|---|---|---|---|---|
| 1 | P2 | A | `cargo_test_lib_129_failures_triage_2026-08-10` | `closed` (PR #16820 ARM64 `--lib` closure) | Record Windows GNU `--lib` census (`5862/5/13; 49 jit_sandbox_native skipped`); fix remaining Windows-only child shards in Wave 3 |
| 2 | P2 | A | `seed_to_be_none_lowered_to_nil_compare_2026-12-09` | `closed` (PR #16820) | Re-verified on Windows Phase 1 RC (`seed` interp/JIT) |
| 3 | P2 | B | `seed_option_equality_unwraps_inconsistently_2026-12-09` | `closed` (PR #15855/#16207/#16820) | Re-verified on Windows Phase 1 RC |
| 4 | P2 | B | `parse_family_strips_option_jit_native_2026-08-02` | `closed` (PR #16821 `be8dac19a64f`) | Fix residual raw-`f64` `Option::Some` display/erasure (`RT_ENUM_FLAG_RAW_F64_PAYLOAD`) + make `jit_erased_option_text_form_spec.spl` & `jit_parse_family_erased_parity_spec.spl` pass natively on Windows in Wave 1 PR #16784 |
| 5 | P2 | A | `seed_typed_f64_option_some_heap_allocates_per_some_never_released_2026-11-27` | `closed` (PR #16821 `be8dac19a64f`) | Fix residual direct `Option<f64>` / container / `rt_box_tagged_option_for_any` raw IEEE-754 decoding + make `f64_option_inline_layout_spec.spl` & `f64_option_escaping_lifetime_spec.spl` cross-platform (`rt_process_hwm_kib`) on Windows |
| 6 | P3 | B | `block_enum_static_frame_inherits_caller_table_2026-12-05` | `closed` (PR #16820) | Upstream CU-015 specs landed (`block_enum_lexical_static_scope_*_spec.spl`) |
| 7 | P3 | B | `block_enum_use_before_declaration_half_hoisted_2026-12-05` | `closed` (PR #16820) | Upstream CU-015 specs landed (`block_enum_tdz_use_before_decl_*_spec.spl`) |
| 8 | P2 | B | `text_len_codepoint_switch_2026-11-03` | `open` (`HOLD`) | Re-verified on Windows RC (`interpreter_utf8_slice_boundary` 6/6 PASS, 5 text-len SSpecs PASS); `HOLD` `char_code_at` ruling, 609 pure-Simple callers, Stage 2/3 bootstrap |
| 9 | P2 | A | `jit_error_paths_followups_2026-12-03` | `closed` (`fdca0206c8b3` / PR #16820) | Re-verified on Windows Phase 1 RC (`1/1`, `2/2`, `4/4` PASS) |

---

## 2. Three-Wave Execution Plan onto `release/1.0.0`

### Wave 1 (`work/rel100-plan6-phase1-seed-bugs-20261213` — PR #16784)
1. Reconcile onto `origin/release/1.0.0@94a5870ece92` without duplicate bug-shard edits after PR #16820/#16821.
2. Fix post-#16821 residual `Option<f64>` / `f64?` raw-bits formatting & erasure defect:
   - Stamp raw IEEE-754 `Option::Some` payloads with `RT_ENUM_FLAG_RAW_F64_PAYLOAD` (`objects.rs`, `runtime_native.c`, Cranelift `result.rs`, LLVM `functions.rs`) and route `is_f64_optional` display/print (`lowering_expr_builtin.rs`, `lowering_expr_call.rs`, `io_print.rs`, `runtime_native.c`) cleanly — fixing direct `"{opt}"`, `[Some(1.5)]`, `(Some(1.5),)`, and `rt_box_tagged_option_for_any`.
3. Make the 4 Option / `f64?` lifetime SSpecs pass natively on both Windows and Linux (replacing `/bin/sh`, `/proc/self/status`, `TMPDIR`-only paths, and `env_set` with `rt_process_hwm_kib`, `env_set_process`/`env_remove_process`, and `TEMP`/`TMPDIR`/`TMP` lookup):
   - `test/01_unit/compiler/jit_erased_option_text_form_spec.spl`
   - `test/01_unit/compiler/jit_parse_family_erased_parity_spec.spl`
   - `test/01_unit/language/f64_option_inline_layout_spec.spl`
   - `test/01_unit/language/f64_option_escaping_lifetime_spec.spl`
4. Verify Rust runtime + compiler unit/integration tests, rebuild Windows Phase 1 seed (`bin/local/simple.exe`, non-committed), run all 4 SSpecs on Windows, run Carbon review (`Model: "pro"` + local Carbon pack/repo gates), and merge PR #16784.

### Wave 2 (`work/rel100-phase1-mem-perf-20261213`) — Phase 1 Memory & CPU Performance
1. `seed_array_option_local_memory_growth_2026-12-11` (`open`): audit post-`1004e771fbc7`/`be8dac19a64f` residual array/Option local memory growth and verify 200k vs 2M strict-JIT RSS + CU-015 evidence.
2. Verify & close `verification_pending` Phase 1 mem/perf bugs on rebuilt seed with CU-015 spec pairs:
   - `seed_jit_erased_float_arg_heap_box_per_call_never_released_2026-11-27`
   - `seed_f64_option_inline_pass_compile_cost_on_option_dense_input_2026-11-28`
   - `jit_u8_repeat_literal_copy_push_leak_2026-11-27`
3. Profile & fix Phase 1 CPU regressions:
   - `seed_2bf12145_compiler_spec_cpu_regression_2026-12-12` (`02c60c366cd..2bf12145c3f`)
   - `leak_check_source_hir_spec_timeout_900s_2026_12_12`
4. Rebuild Phase 1 seed, record before/after CPU/RSS receipts, reseal shards, pass Carbon review, and merge PR 2 into `release/1.0.0`.

### Wave 3 (`work/rel100-phase1-win-lib-planned-20261213`) — Windows `--lib` Zero-Failure & `plan5` Actionable Items
1. Fix the remaining open Windows `simple-compiler --lib` child shards & Windows GNU census items:
   - `wsffi_backend_plugin_bridge_lld_link_subsystem_undefined_win_2026-12-13`
   - `compiler_lib_order_flakes_condvar_snapshot_discriminants_2026-12-13`
   - `jit_sandbox_native_windows_fault_guard_stub_aborts_test_process_2026-12-13` (`_WIN32` VEH + `SIGABRT` guard in `jit_sandbox_trampoline.c` + `step_limit_is_exact_across_slice_refill_with_calls`)
   - Inspect/triage `cache_host::windows_open_root_fails_closed_even_for_a_real_directory`, `linker_tests::in_process_coff_globals_match_nm_including_weak_external`, and `native_project::test_stage4_c_runtime_archive_includes_hosted_font_and_sqlite`.
2. Verify native Windows PASS across the full `cargo test -p simple-compiler --lib` suite (including `jit_sandbox_native`) and close verified child shards with CU-015 spec pairs.
3. Verify/advance remaining `plan5` seed/Windows items (`TODO 1156`, `BUG-RT-TUPLE-LEN-UNBACKED-SEED-20261102`, `TODO 934(c)`, `TODO 1152`), update `plan5` and this plan, pass Carbon review, merge PR 3 into `release/1.0.0`, and clean up temporary worktrees.

---

## 3. Baseline & Wave 1 Verification Receipts (Windows x86_64 GNU)

- **Baseline Seed (`f2081baebd23`, `bin/local/simple-baseline.exe`):** `45,133,312` bytes, SHA-256 `c60c06d6efa4b07dcb4cb508feaf1e6fcfc707bcdecefac3fb761026d451bb71`
  - `hello_interp`: `rc=0`, `wall_ms=882.5`, `cpu_ms=62.5`, `peak_kib=10504`
  - `hello_jit`: `rc=0`, `wall_ms=100.7`, `cpu_ms=78.1`, `peak_kib=22584`
  - `f64_ret_unpack_200k -> 2m`: `234.4 -> 1890.6 ms`, `31196 -> 133788 KiB` (`+102,592 KiB` leak)
  - `parse_loop_200k -> 2m`: `140.6 -> 796.9 ms`, `22904 -> 22904 KiB`
  - Windows GNU `--lib` baseline census (`--skip jit_sandbox_native --test-threads=4`, sparse-expanded): `5862 passed; 5 failed; 13 ignored; 49 jit_sandbox_native filtered out`.
- **Reconciled Wave 1 Verification (`94a5870ece92` + PR #16784):**
  - Rebuilt Windows Phase 1 seed `bin/local/simple.exe` (`800,295,936` bytes, SHA-256 `C0A3FA867C72B5FFA349D1E5579E7A01A4D190B28D9766C490811B742763997C`; includes `codegen/common_backend.rs` `"rt_option_float_pack"` codegen-root registration + `RT_ENUM_FLAG_RAW_F64_PAYLOAD`).
  - `clang -fsyntax-only -Wall src/runtime/runtime_native.c`: `0` errors.
  - `cargo +nightly-2026-09-15-x86_64-pc-windows-gnu test -p simple-runtime --lib value::objects`: `56 passed; 0 failed` (`raw_f64_option_flag_formats_and_boxes_for_any` included).
  - `cargo +nightly-2026-09-15-x86_64-pc-windows-gnu test -p simple-runtime --test f64_option_print_sink`: `2 passed; 0 failed`.
  - `cargo +nightly-2026-09-15-x86_64-pc-windows-gnu test -p simple-compiler --test scope_object_release`: `6 passed; 0 failed` (`raw_f64_option_displays_directly_in_containers_and_across_any` included; also note `jit_erased_option_text_form_spec.spl` + `f64_option_escaping_lifetime_spec.spl` cover JIT end-to-end).
  - Windows `--mode=interpreter` SSpecs on rebuilt `bin/local/simple.exe` (`C0A3FA86...`):
    - `test/01_unit/compiler/jit_erased_option_text_form_spec.spl`: `4 passed, 0 failed`
    - `test/01_unit/compiler/jit_parse_family_erased_parity_spec.spl`: `3 passed, 0 failed`
    - `test/01_unit/language/f64_option_inline_layout_spec.spl`: `7 passed, 0 failed`
    - `test/01_unit/language/f64_option_escaping_lifetime_spec.spl`: `3 passed, 0 failed` (strict JIT)
    - `test/01_unit/lib/text/text_len_codepoint_spec.spl`: `7 passed, 0 failed` (Row 8 seed check; status remains `open` / `HOLD` per specification).

### Wave 2 Verification Receipts (PR #17049, merged `58df38705423` / `d2aaaba5b899`)
- `seed_array_option_local_memory_growth_2026-12-11` (`open`): strict-JIT 200k vs 2M RSS delta (base -> after): wide `i64` `+73648 KiB -> +4 KiB` (`25276 -> 25280 KiB`), `u64` `+171484 KiB -> +4 KiB` (`25224 -> 25228 KiB`), narrow Option `+4 KiB` (`26160 -> 26164 KiB`), local `[i,i+1,i+2]` array `+4 KiB` (`25244 -> 25248 KiB`); `object_tests` `2/2`, `scope_object_release` `7/7`.
- `jit_u8_repeat_literal_copy_push_leak_2026-11-27` (`fixed` via CU-015 `u8_repeat_literal_copy_push_spec.spl` + `pbkdf2_u8_repeat_prevention_spec.spl`): `jit_u8_repeat_literal_copy_push` `4/4`, 20000-iter `pbkdf2_sha256_bytes` peak HWM `106108 KiB` (`103.6 MB`).
- `seed_f64_option_inline_pass_compile_cost_on_option_dense_input_2026-11-28` (`fixed` via CU-015 `f64_option_inline_compile_cost_{repro,prevention}_spec.spl`): `float_option_inline::tests` `9/9`, 3000-fn `f64?` strict-JIT ON `1.184s / 114944 KiB (112.3 MB)` vs `SIMPLE_NO_F64_OPTION_INLINE=1` `1.337s / 114748 KiB (112.1 MB)` (`+196 KiB` / `+0.17%`).
- `seed_jit_erased_float_arg_heap_box_per_call_never_released_2026-11-27` (`verification_pending`): `erased_float_arg_release` `4/4`, `erased_float_arg_release_repro_spec.spl` `1/1` strict JIT, prevention spec `1/2` in interp (checks old helper name), 80k `f64?` match loop `+7160 KiB`.
- `seed_2bf12145_compiler_spec_cpu_regression_2026-12-12` (`open`): Windows `--release` interpret A/B: `smf_cache_manager_cardinality_spec.spl` `2.270s wall / 2.156s CPU / 137.5MB -> 2.145s wall / 2.109s CPU / 138.1MB` (`-5.5% wall`, `-2.2% CPU`); `compat_loader_local_reloc_target_spec.spl` `81.101s wall / 80.281s CPU / 2298.7MB -> 79.246s wall / 79.031s CPU / 2298.1MB` (`-2.3% wall`, `-1.6% CPU`).
- `leak_check_source_hir_spec_timeout_900s_2026_12_12` (`open`): queue dedup + `leak_check_source_hir_closure_bound_spec.spl` (`2/2 PASS`); full closure remains >156 modules (`module_surfaces_from_modules` `3079s` on 18 modules).

### Wave 3 Verification Receipts (Windows x86_64 GNU `--lib` & `plan5` Checks, `work/rel100-phase1-win-lib-planned-20261213`)
- **Target `--lib` Child Shards (remains `open` per CU-015 — no `*_spec.spl` pair / MSVC `clang-cl` verification pending where noted):**
  - `wsffi_backend_plugin_bridge_lld_link_subsystem_undefined_win_2026-12-13` (`src/compiler_rust/compiler/src/interpreter_extern/wsffi.rs`): fixed Windows DLL compile+link flags for both MSVC `clang-cl` (`/nologo /std:c11 /LD /link /IMPLIB:...`) and GNU `clang` (`-std=c11 -shared`), plus temp artifact cleanup. Verified: `wsffi::tests` (`CC=clang`) `12 passed, 0 failed`; `backend_plugin_bridge_runs_real_v1_fixture_and_packs_canonical_envelope` (`CC=clang-cl`) `1 passed, 0 failed`.
  - `compiler_lib_order_flakes_condvar_snapshot_discriminants_2026-12-13` (`src/compiler_rust/compiler/src/interpreter_extern/concurrency.rs`): upstream `3aec83937f0b` landed registry mutex, condvar handshake, subprocess isolation, and builtin discriminant priority (`runtime/src/value/objects.rs`); Wave 3 added `lock_test_registry()` guards to the 3 `backend_aware_spawn_tests`. Verified (`--test-threads=8`): `concurrency::` `10 passed, 0 failed`; `interpreter_sffi::tests::test_definition_snapshot_seeds_worker_thread` `1 passed, 0 failed`; `simple-runtime --lib value::objects::tests` `57 passed, 0 failed`.
  - `jit_sandbox_native_windows_fault_guard_stub_aborts_test_process_2026-12-13` (`src/compiler_rust/compiler/csrc/jit_sandbox_trampoline.c`, `jit_sandbox_native_tests.rs`): implemented `_WIN32` VEH + `SIGABRT` fault guard (`EXCEPTION_STACK_OVERFLOW` with `SetThreadStackGuarantee` + `_resetstkoflw()` after context `longjmp`, `EXCEPTION_ACCESS_VIOLATION`/`IN_PAGE_ERROR`, `INT_DIVIDE_BY_ZERO`, `ILLEGAL_INSTRUCTION`/`PRIV_INSTRUCTION`, plus `0x20474343` / `0xE06D7363` panic-unwind interception when `spl_sandbox_panic_pending` so non-unwinding panics return cleanly before `__fastfail`) and tuned `step_limit_is_exact_across_slice_refill_with_calls` call depth (`200 * 100`, `20_401 > FUEL_SLICE 16_384`) to fit `SANDBOX_STACK_BYTES`. Verified (`--test-threads=8`): `jit_sandbox_native::tests` `47 passed, 0 failed, 2 ignored` (was process abort `0xC0000409`/`0xC00000FD` + `1 failed`).
- **Additional Windows GNU `--lib` Fixes:**
  - `fs_probe::tests::project_fixture_masks_only_outer_markers_until_drop` (`src/compiler_rust/compiler/src/fs_probe.rs`): masked `outer/src` via test-only `MASKED_OUTER_MARKERS` instead of polluting `PATH_KIND_CACHE`, `5 passed, 0 failed`.
  - `cache_host::tests::windows_open_root_fails_closed_even_for_a_real_directory` (`src/compiler_rust/compiler/src/interpreter_extern/cache_host.rs`): updated stale negative test to match ported `cache_host_authority_v1` (TODO 934d), `3 passed, 0 failed`; `simple-runtime --lib cache_host` `4 passed, 0 failed`.
  - `linker_tests::in_process_coff_globals_match_nm_including_weak_external` (`src/compiler_rust/compiler/src/pipeline/native_project/linker.rs`): pass `-o <obj>` for GNU `clang` instead of `-Fo<obj>`, `1 passed, 0 failed` (`clang` and `clang-cl`).
  - `native_project::tools` (`src/compiler_rust/compiler/src/pipeline/native_project/tools.rs`): widened `stage_windows_sqlite_header_include` to `#[cfg(target_os = "windows")]` so `test_stage4_c_runtime_archive_includes_hosted_font_and_sqlite` passes (`1 passed, 0 failed`).
  - `pipeline::execution::tests::native_*`: `5 passed, 0 failed` with `$llvm\bin` on `PATH` and `LIBRARY_PATH=C:/dev/simple/build/plan6-seed-target/gcc-shim`.
- **Full Windows `--lib` Census Summary (`cargo +nightly-2026-09-15-x86_64-pc-windows-gnu test -p simple-compiler --release --lib`):**
  - Baseline (before Wave 3 edits, skipping `jit_sandbox_native` & `early_return_is_none_guard_narrows_option_local_for_struct_and_trait_slots`, without `LIBRARY_PATH`): `5905 passed; 8 failed; 12 ignored; 50 filtered out` (plus `jit_sandbox_native`: 3 process-abort failures + `43 passed; 1 failed; 2 ignored` when those 3 were skipped).
  - Wave 3 After (`--test-threads=8 --skip early_return_is_none_guard_narrows_option_local_for_struct_and_trait_slots`, WITH `jit_sandbox_native` included): `5956 passed; 5 failed; 14 ignored; 1 filtered out`.
  - Isolated check of the 4 parallel-timing/global-counter flakes (`repeated_import_of_the_same_module_parses_it_exactly_once`, `scope_read_dispatch_rich_dicts_refuse_without_heap_materialization_and_arity_errors`, `builder_push_reclaims_its_temporary_runtime_string`, `test_future_value_is_ready`): `4 passed; 0 failed` (`--test-threads=1`).
  - Remaining pre-existing baseline failures (2): `codegen::jit::tests::early_return_is_none_guard_narrows_option_local_for_struct_and_trait_slots` (exits `70`: `Method 'vtable slot 0 in dispatch' not found on type '<receiver without a trait vtable>'`) and `interpreter::interpreter_extern::jit_jir::tests::a_long_chain_of_checked_divisions_skips_the_quadratic_outline_walk` (`29.84s` on host vs `< 25s` threshold).
- **`plan5` Seed/Windows Items Status on `origin/release/1.0.0`:**
  - `BUG-RT-TUPLE-LEN-UNBACKED-SEED-20261102`: `fixed` (confirmed in shard).
  - `TODO 934(d)` (`cache_host_authority_v1`): ported (`4d67d102d50c`, `ad91b227843b`) and verified via `simple-runtime` + `simple-compiler` tests.
  - `TODO 1156`: seed code landed (`1615b129c54c`), shard `fix-implemented-verification-pending`.
  - `TODO 934(c)` (root) and `TODO 1152`: remain open (outside `--lib` Phase 1 scope).
