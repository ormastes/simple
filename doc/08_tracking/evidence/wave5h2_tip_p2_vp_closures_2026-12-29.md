# Wave 5H-2: Fresh Tip Native Compiler Fast P2 Verification-Pending Closure Sweep (2026-12-29)

- **Branch:** `work/close-tip-p2-vp-wave5h2-20261229`
- **Base HEAD (`origin/release/1.0.0`):** `2e2d49539ffdab62122758c775dafe45d22b4703`
- **Host:** `linux_x86_64`
- **Tip native compiler (`TIP_BIN`, stage1):** `/home/yoon/dev/wt-tip-stage1-file-obj/build/bootstrap/stage1/simple`
  - **Source SHA:** `de200d5e0bd1efb3d1fc730e710e35bc090655a4` (verified ancestor of HEAD)
  - **Binary SHA256:** `9ef49f3ad0dfdead886a8eb68e6da45e0ec177fb14d6b40b4d779c48d5268bcf`
  - **Version:** `Simple v1.0.2`
- **Fresh Rust seed (`SEED`, stage0/seed):** `/home/yoon/.gemini/antigravity-cli/brain/23ebe0f2-f747-49f1-b586-954ad47829fe/scratch/fresh-seed-bin/simple`
  - **Binary SHA256:** `bb5668539aaa64c751060858f82138a55f6cb5c2dfca253e6be86461ea6ed395`
- **Safety wrapper:** Every compiler, seed, and probe invocation ran sequentially inside `systemd-run --user --scope -p MemoryMax=6G -- timeout ...`. No phased HIR/MIR/OBJ builds and no `cargo build` were run.

## Summary Table (15 Candidates)

| # | Bug ID | Verdict | Summary |
|---|---|---|---|
| 1 | `native_list_enumerate_refused_2026-12-24` | **CLOSED** | `TIP_BIN` native LLVM PASS (`en=9 empty=0 mixed=0:1 1:a 2:true`, RC=0); `list_enumerate_any_elements_spec.spl` 7/7 PASS, `array_literal_enumerate_elem_type_spec.spl` 7/7 PASS. Dry-run: `allowed_route_complete`. |
| 2 | `native_map_result_first_unresolved_2026-12-24` | **CLOSED** | `TIP_BIN` native LLVM PASS (`c=3 id=7 fn=11 list=42`, RC=0); `map_filter_first_result_spec.spl` 8/8 PASS, `mapped_list_item_beside_nil_native_spec.spl` 1/1 PASS. Dry-run: `allowed_route_complete`. |
| 3 | `native_list_field_store_leaks_copy_and_replaced_list_2026-12-24` | **CLOSED** | `TIP_BIN` native LLVM hardened PASS across 20k x 1k default (8/8 cases: `VmHWM` 1768-2120 KiB) and `SIMPLE_NATIVE_TEXT_RC=3` (5/5 cases: `VmHWM` 1800-2132 KiB); 4 MIR specs PASS (1/1, 2/2, 2/2, 2/2). Dry-run: `allowed_route_complete`. |
| 4 | `native_text_list_store_leaks_replaced_element_2026-12-24` | **CLOSED** | `TIP_BIN` native LLVM hardened PASS: 1M fresh text stores `VmHWM=1728 KiB`, 200x1000 dropped `[text]` lists `VmHWM=1856 KiB`; all 4 acceptance specs PASS (2/2, 2/2, 4/4, 2/2). Dry-run: `allowed_route_complete`. |
| 5 | `native_text_rc3_keeps_more_for_some_forms_2026-12-26` | **CLOSED** | `TIP_BIN` native LLVM `SIMPLE_NATIVE_TEXT_RC=3` on `forms.spl` (1M calls x 2 steps, hardened): all 4 forms `0 and 0 bytes per call`; `rc_stage3_four_forms_no_extra_bytes_spec.spl` 2/2 PASS, `native_rc_level3_redundancy_spec.spl` 5/5 PASS. Dry-run: `allowed_route_complete`. |
| 6 | `interp_range_bound_accessor_stops_2026-12-24` | **HELD** (`verification_pending`) | Live `TIP_BIN` (`stage1`) `run` PASS 3/3 (`012|123` RC=0; `first on empty array` RC=1; `pop: element is None` RC=1) and specs PASS (7/7, 4/4). Held strictly on reviewed `stage2_run` selector and `blk_wave5f3_stage2_post_950816924b` requiring an admitted Stage-2/3 binary (`stage1 != stage2`). |
| 7 | `parser_nested_block_do_import_typed_var_gaps_2026_11_07` | **HELD** (`verification_pending`) | Live `TIP_BIN` (`stage1`) probes PASS 4/4 (`do=42` in `run` + `native-build`; `var new: [i64]`, `use provider.{items as new}`, `use provider.{new}` all refused with `E0002`, RC=1). Held because acceptance criterion `crit_unsupported_loud` (`flat_expr_unsupported_loud_spec.spl`) FAILS 3/4 (RC=1) on HEAD (`tag=45 EXPR_ATOM` is now supported in `convert_nodes.spl`). |
| 8 | `native_equality_with_untyped_mixed_literal_2026-12-24` | **HELD** (`verification_pending`) | Live `TIP_BIN` (`stage1`) `native-build --backend llvm` on `open_mixed_literal.spl` PASS (`typed true` / `untyped true`, RC=0). Held strictly on reviewed `stage2_native` (`specific_env`) selector and `blk_p4_stage2_native_receipt` requiring a `stage2` receipt or owner supersession. |
| 9 | `native_unwrap_of_optional_generic_struct_forgets_type_2026-12-24` | **HELD** (`verification_pending`) | Live `TIP_BIN` (`stage1`) `native-build --backend llvm` PASS (`unwrap_optional_generic_struct.spl` -> `7 7`, RC=0; bound optional + `o!` probe -> `7 7 7 7`, RC=0). Held strictly on reviewed `stage2_native` (`specific_env`) selector and `blk_p4_stage2_native_receipt` requiring a `stage2` receipt or owner supersession. |
| 10 | `selfhosted_unparsable_hole_in_text_kept_without_message_2026-12-26` | **HELD** (`verification_pending`) | Live `TIP_BIN` (`stage1`) `run`, `check`, and `native-build --backend llvm` on `unparsable_hole.spl` ALL emit `warning[W-STR-BRACE-001]: line 5, col 13: {s[1..}` while keeping CSS `p { color: red; }` quiet (RC=0). Held strictly on reviewed `stage2_cli` (`specific_env`) selector and `blk_p4_stage2_cli_receipt` requiring a `stage2` receipt or owner supersession. |
| 11 | `unit_values_never_print_their_value_2026-12-24` | **HELD** (`verification_pending`) | **GENUINE NATIVE REGRESSION REPRODUCED ON TIP:** `TIP_BIN run` prints `plain=5 dbg=Dist(5) list=[5, 6] listdbg=[Dist(5), Dist(6)]`, but `TIP_BIN native-build --backend llvm` prints `plain=5 dbg=Dist(5) list=[40, 48] listdbg=[Dist(40), Dist(48)]` (tagged-int words `5<<3=40`, `6<<3=48`). `unit_newtype_print_render_spec.spl` also FAILS 9/10 (RC=1) on fresh `$SEED`. |
| 12 | `smf_packaging_refuses_match_jump_table_2026-12-24` | **HELD** (`verification_pending`) | `TIP_BIN compile` of `std.io_runtime` probe (83 modules incl. `lib.common.process.observation_v4`) succeeded (`7,311,067` bytes, RC=0) and all 14 SMF programs in `check-smf-image-native.shs` ran cleanly. Held because `check-smf-image-native.shs` FAILED (`RC=1`, `failed: name-table`: 20 listed runtime symbols absent in `simple_smf_run`) and executing `p12_ioruntime.smf` via `simple_smf_run` timed out (`RC=143` at 60s). |
| 13 | `selfhosted_run_refuses_smf_it_compiled_2026-12-23` | **HELD** (`verification_pending`) | `TIP_BIN compile hello.spl -o hello.smf` succeeded (`1,461` bytes, RC=0) and both `simple_smf_run hello.smf` and `TIP_BIN smf-run hello.smf` printed `hello native` (RC=0, no `Invalid SMF magic`). Held because `TIP_BIN run hello.smf` prints `nil` and exits `1` (even with `SIMPLE_TOOL_DIR` and `PATH` set), and `blk_r2b_stage2` requires an admitted Stage-2 `$C run`. |
| 14 | `text_accum_release_walk_grows_cfg_2026-12-24` | **HELD** (`verification_pending`) | Verbatim 6-arg `tar_site_reachable` (from `text_accum_release_v1.spl:222`) compiled natively with `TIP_BIN` passed 1000-block backward/forward/cyclic/unreachable CFG invariance (`ok=true max_len=1 bad_edge=0 l2000=1 l2001=0`, RC=0). Held because acceptance spec `text_accum_release_spec.spl` FAILS 0/15 (`no examples executed`, RC=1) on fresh `$SEED` due to 5-arg vs 6-arg signature drift (`resets: [TarSite]`). |
| 15 | `match_literal_of_another_kind_is_not_refused_2026-12-26` | **CLOSED** | All 5 mismatched literal kinds refused with `error[E1003] [E-MATCH-LITERAL-KIND]` (RC=1) across `TIP_BIN native-build`, `TIP_BIN run`, `$SEED run --mode=interpreter`, and `$SEED run --mode=jit`; valid control prints `two ok200` (RC=0); `match_literal_kind_spec.spl` 5/5 PASS and `seed_match_literal_kind_spec.spl` 2/2 PASS (interpreter + JIT). Dry-run: `allowed_common_global`. |

## Detailed Evidence

### 1. `native_list_enumerate_refused_2026-12-24` — CLOSED
- **Tip native LLVM (`stage1`):** `TIP_BIN native-build --backend llvm --entry build/wave5h2_probes/p1_enum.spl -o build/wave5h2_probes/p1_enum` (`BUILD_RC=0`), executed binary -> `en=9 empty=0 mixed=0:1 1:a 2:true` (`RUN_RC=0`).
- **Fresh Seed Specs:**
  - `test/01_unit/compiler/mir/list_enumerate_any_elements_spec.spl`: `7 total, 7 passed, 0 failed` (`RC=0`).
  - `test/01_unit/compiler/mir/array_literal_enumerate_elem_type_spec.spl`: `7 total, 7 passed, 0 failed` (`RC=0`).

### 2. `native_map_result_first_unresolved_2026-12-24` — CLOSED
- **Tip native LLVM (`stage1`):** `TIP_BIN native-build --backend llvm --entry build/wave5h2_probes/p2_map_first.spl -o build/wave5h2_probes/p2_map_first` (`BUILD_RC=0`), executed binary -> `c=3 id=7 fn=11 list=42` (`RUN_RC=0`).
- **Fresh Seed Specs:**
  - `test/01_unit/compiler/mir/map_filter_first_result_spec.spl`: `8 total, 8 passed, 0 failed` (`RC=0`).
  - `test/01_unit/compiler/mir/mapped_list_item_beside_nil_native_spec.spl`: `1 total, 1 passed, 0 failed` (`RC=0`).

### 3. `native_list_field_store_leaks_copy_and_replaced_list_2026-12-24` — CLOSED
- **Tip native LLVM (`stage1`, hardened `SIMPLE_MEM_HARDEN=1 SIMPLE_ARRAY_FREE_QUARANTINE=1 MALLOC_PERTURB_=165`):**
  - Default mode (`p3_list_field`, 20,000 x 1,000 iterations, `sum=20000000`):
    `i64` 1768 KiB, `wide_i64` 2060 KiB, `f64` 1932 KiB, `u8` 1808 KiB, `u64` 1796 KiB, `wide_u64` 2120 KiB, `text` 1792 KiB, `combined` 2096 KiB.
  - `SIMPLE_NATIVE_TEXT_RC=3` (`p3_list_field_rc3`, 20,000 x 1,000 iterations, `sum=20000000`):
    `wide_i64` 2120 KiB, `f64` 1936 KiB, `u8` 1824 KiB, `wide_u64` 2132 KiB, `text` 1800 KiB.
- **Fresh Seed Specs:**
  - `test/01_unit/compiler/mir/native_list_field_store_release_repro_spec.spl`: `1 total, 1 passed, 0 failed` (`RC=0`).
  - `test/01_unit/compiler/mir/native_list_field_store_release_prevention_spec.spl`: `2 total, 2 passed, 0 failed` (`RC=0`).
  - `test/01_unit/compiler/mir/native_list_field_store_rc3_and_copy_repro_spec.spl`: `2 total, 2 passed, 0 failed` (`RC=0`).
  - `test/01_unit/compiler/mir/native_list_field_store_rc3_and_copy_prevention_spec.spl`: `2 total, 2 passed, 0 failed` (`RC=0`).

### 4. `native_text_list_store_leaks_replaced_element_2026-12-24` — CLOSED
- **Tip native LLVM (`stage1`, hardened `SIMPLE_MEM_HARDEN=1 SIMPLE_ARRAY_FREE_QUARANTINE=1 MALLOC_PERTURB_=165`):**
  - 1,000,000 fresh text stores (`p4a_text_replace`, 5 categories x 200k): `o1=n199999-0123456789012345678901234 o2=m199999-0123456789012345678901234 o3=hello world 01234567890123456789 o5=r199999-0123456789012345678901234 hwm_kib=1728` (`RC=0`).
  - 200 x 1,000 dropped `[text]` lists (`p4b_text_drop`): `total=200000 hwm_kib=1856` (`RC=0`).
- **Fresh Seed Specs:**
  - `test/01_unit/compiler/mir/native_text_list_store_release_repro_spec.spl`: `2 total, 2 passed, 0 failed` (`RC=0`).
  - `test/01_unit/compiler/mir/native_text_list_store_release_prevention_spec.spl`: `2 total, 2 passed, 0 failed` (`RC=0`).
  - `test/01_unit/compiler/mir/array_store_shared_text_native_spec.spl`: `4 total, 4 passed, 0 failed` (`RC=0`).
  - `test/01_unit/runtime/simple_core_string_shared_free_spec.spl`: `2 total, 2 passed, 0 failed` (`RC=0`).

### 5. `native_text_rc3_keeps_more_for_some_forms_2026-12-26` — CLOSED
- **Tip native LLVM (`stage1`, `SIMPLE_NATIVE_TEXT_RC=3`, hardened `SIMPLE_MEM_HARDEN=1 SIMPLE_ARRAY_FREE_QUARANTINE=1 MALLOC_PERTURB_=165`):**
  - Built `test/fixtures/repro/native_kept_memory/forms.spl` (`BLD5_RC=0`) and ran each of the 4 previously leaking forms at 1,000,000 calls x 2 steps:
    - `class and method: 0 and 0 bytes per call`
    - `byte slice: 0 and 0 bytes per call`
    - `enum with a value: 0 and 0 bytes per call`
    - `bytes + bytes: 0 and 0 bytes per call`
- **Fresh Seed Specs:**
  - `test/01_unit/compiler/50.mir/rc_stage3_four_forms_no_extra_bytes_spec.spl`: `2 total, 2 passed, 0 failed` (`RC=0`).
  - `test/01_unit/compiler/50.mir/native_rc_level3_redundancy_spec.spl`: `5 total, 5 passed, 0 failed` (`RC=0`).

### 6. `interp_range_bound_accessor_stops_2026-12-24` — HELD (`verification_pending`)
- **Tip `stage1` `run`:** `0..xs.pop()` + `xs.first()..:` -> `012|123` (`RC=0`); `es.first()..:` -> `first on empty array` (`RC=1`); `0..ns.pop()` -> `pop: element is None` (`RC=1`).
- **Fresh Seed Specs:** `interpreter_range_bound_accessor_spec.spl` 7/7 PASS, `interpreter_range_bound_accessor_prevention_spec.spl` 4/4 PASS.
- **Hold reason:** Reviewed `stage2_run` selector and active blocker `blk_wave5f3_stage2_post_950816924b` explicitly require an admitted `stage2` binary (`TIP_BIN` is `stage1`).

### 7. `parser_nested_block_do_import_typed_var_gaps_2026_11_07` — HELD (`verification_pending`)
- **Tip `stage1`:** `p7a_do.spl` -> `do=42` (`run` RC=0, `native-build` RC=0); `p7b_noinit_arr.spl` -> `error[E0002]: a dynamic array needs an initial value: write '= []' for an empty array` (RC=1); `p7c_import_alias_new.spl` -> `error[E0002]: an import cannot be renamed to 'new'; choose another alias` (RC=1); `p7d_import_unaliased_new.spl` -> `error[E0002]: an import cannot bind 'new'; rename it with 'as <alias>'` (RC=1).
- **Hold reason:** Acceptance criterion `crit_unsupported_loud` (`test/01_unit/compiler/frontend/flat_bridge_coverage/flat_expr_unsupported_loud_spec.spl`) FAILED `3/4` (`RC=1`) on fresh `$SEED` because `tag=45 EXPR_ATOM` is now supported in `convert_nodes.spl`.

### 8. `native_equality_with_untyped_mixed_literal_2026-12-24` — HELD (`verification_pending`)
- **Tip native LLVM (`stage1`):** `TIP_BIN native-build --backend llvm --entry test/fixtures/compiler/trait_object_equality/open_mixed_literal.spl` (`BUILD_RC=0`), executed binary -> `typed true` / `untyped true` (`RUN_RC=0`).
- **Hold reason:** Reviewed `stage2_native` (`specific_env`) acceptance criterion `ac_p4_native_replay` and active blocker `blk_p4_stage2_native_receipt` explicitly require a `stage2` receipt or owner supersession (`TIP_BIN` is `stage1`).

### 9. `native_unwrap_of_optional_generic_struct_forgets_type_2026-12-24` — HELD (`verification_pending`)
- **Tip native LLVM (`stage1`):** `TIP_BIN native-build --backend llvm --entry test/fixtures/repro/vpclean_r2d/unwrap_optional_generic_struct.spl` (`BUILD_RC=0`, output `7 7`, `RUN_RC=0`) and bound optional + `o!` probe (`BUILD_BANG_RC=0`, output `7 7 7 7`, `RUN_BANG_RC=0`).
- **Hold reason:** Reviewed `stage2_native` (`specific_env`) acceptance criterion `ac_p4_native_replay` and active blocker `blk_p4_stage2_native_receipt` explicitly require a `stage2` receipt or owner supersession (`TIP_BIN` is `stage1`).

### 10. `selfhosted_unparsable_hole_in_text_kept_without_message_2026-12-26` — HELD (`verification_pending`)
- **Tip CLI (`stage1`):** `run`, `check`, and `native-build --backend llvm` on `test/fixtures/repro/slice_search_faults/unparsable_hole.spl` all emitted `warning[W-STR-BRACE-001]: line 5, col 13: {s[1..}` while keeping `p { color: red; }` quiet (`RC=0`; native binary printed both lines).
- **Hold reason:** Reviewed `stage2_cli` (`specific_env`) acceptance criterion `ac_p4_cli_unparsable_hole_stderr` and active blocker `blk_p4_stage2_cli_receipt` explicitly require a `stage2` receipt or owner supersession (`TIP_BIN` is `stage1`).

### 11. `unit_values_never_print_their_value_2026-12-24` — HELD (`verification_pending`)
- **Live tip regression:** `TIP_BIN run build/wave5h2_probes/p11_unit.spl` printed `plain=5 dbg=Dist(5) list=[5, 6] listdbg=[Dist(5), Dist(6)]` (`RC=0`), but `TIP_BIN native-build --backend llvm --entry build/wave5h2_probes/p11_unit.spl` produced a binary printing **`plain=5 dbg=Dist(5) list=[40, 48] listdbg=[Dist(40), Dist(48)]`** (`RC=0` — tagged-int words `5<<3=40` and `6<<3=48` instead of `5` and `6`).
- **Fresh Seed Spec:** `test/01_unit/compiler/50.mir/unit_newtype_print_render_spec.spl` FAILED `9/10` (`RC=1`), confirming a real native `[Dist]` rendering regression on HEAD.

### 12. `smf_packaging_refuses_match_jump_table_2026-12-24` — HELD (`verification_pending`)
- **Tip SMF compile (`stage1`, linux_x86_64):** `TIP_BIN compile build/wave5h2_probes/p12_ioruntime.spl -o build/wave5h2_probes/p12_ioruntime.smf` (83 modules reaching `lib.common.process.observation_v4`) succeeded (`RC=0`, `7,311,067` bytes, `smf_package state=complete`).
- **Tip `simple_smf_run` + `check-smf-image-native.shs`:** Built `simple_smf_run` from `src/app/smf_run/main.spl` (`BLD_SMF_RUN_RC=0`). All 14 SMF programs + library + wrong-arch + 3 damaged checks passed, **but** `check-smf-image-native.shs` FAILED (`RC=1`, `failed: name-table`) because 20 listed runtime symbols (`rt_collection_get`, `rt_dict_has`, `rt_object_field_get`, `rt_string_hash`, `rt_term_enable_ansi`, `rt_value_*`) had no address in `simple_smf_run`, and executing `p12_ioruntime.smf` via `simple_smf_run` timed out (`RC=143` at 60s).

### 13. `selfhosted_run_refuses_smf_it_compiled_2026-12-23` — HELD (`verification_pending`)
- **Tip `stage1`:** `TIP_BIN compile test/fixtures/repro/rel100_c21f_b/hello.spl -o build/wave5h2_probes/hello.smf` succeeded (`RC=0`, `1,461` bytes). Direct `simple_smf_run hello.smf` printed `hello native` (`RC=0`) and `TIP_BIN smf-run hello.smf` (with `SIMPLE_TOOL_DIR`) printed `hello native` (`RC=0`, confirming no `Invalid SMF magic`).
- **Hold reason:** `TIP_BIN run hello.smf` exited `1` printing `nil` (both without and with `SIMPLE_TOOL_DIR` / `PATH`), failing the exact `$C run h.smf` blocker condition in `blk_r2b_stage2` (which also requires an admitted Stage-2 binary).

### 14. `text_accum_release_walk_grows_cfg_2026-12-24` — HELD (`verification_pending`)
- **Tip native LLVM (`stage1`):** Verbatim 6-argument `tar_site_reachable` (from `src/compiler/50.mir/array_move/text_accum_release_v1.spl:222`) compiled natively (`BLD14V_RC=0`) and passed 1000-block backward/forward/cyclic/unreachable CFG invariance (`ok=true max_len=1 bad_edge=0 l2000=1 l2001=0`, `RC=0`).
- **Hold reason:** Acceptance spec `test/01_unit/compiler/mir/text_accum_release_spec.spl` FAILED `0/15` (`no examples executed`, `RC=1`) on fresh `$SEED` because its call sites still pass 5 arguments after `resets: [TarSite]` was added as a 6th parameter.

### 15. `match_literal_of_another_kind_is_not_refused_2026-12-26` — CLOSED
- **Tip `stage1` + Fresh Seed (`interpreter` + `jit`):** All 5 mismatched literal probes (`"a"` over `i64`, `true` over `i64?`, `1` over `bool?`, `3` over `f64`, `300` over `u8?`) failed with `error[E1003] [E-MATCH-LITERAL-KIND]` (`RC=1`) across `TIP_BIN native-build`, `TIP_BIN run`, `$SEED run --mode=interpreter`, and `$SEED run --mode=jit`. Valid control `p15_good_valid.spl` compiled and printed `two ok200` (`RC=0`).
- **Fresh Seed Specs:**
  - `test/01_unit/compiler/type_infer/match_literal_kind_spec.spl`: `5 total, 5 passed, 0 failed` (`RC=0`).
  - `test/01_unit/bugs/seed_match_literal_kind_spec.spl`: `2 total, 2 passed, 0 failed` (`RC=0`, covers both interpreter and Cranelift JIT across 10 mismatched cases and full valid matrix).
