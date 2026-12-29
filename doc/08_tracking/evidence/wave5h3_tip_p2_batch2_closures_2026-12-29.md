# Wave 5H-3 — Fresh Tip Native Compiler Fast P2 Batch 2 Verification & Closure Evidence (2026-12-29)

## Environment & Compiler Identity

- **Host:** `linux_x86_64`
- **Checkout Base:** `origin/release/1.0.0` (`43e19a5bc254a812abfe8750c1a9f1308c9c778b`)
- **Tip Native Compiler (`TIP_BIN`, stage1):** `/home/yoon/dev/wt-tip-stage1-file-obj/build/bootstrap/stage1/simple`
  - **Source SHA:** `de200d5e0bd1efb3d1fc730e710e35bc090655a4`
  - **Binary SHA256:** `9ef49f3ad0dfdead886a8eb68e6da45e0ec177fb14d6b40b4d779c48d5268bcf`
  - **Stage Identity:** `stage=stage1`, pure seed-native `file -> obj` build (NO `stage2-provenance.receipt`; matches `doc/08_tracking/evidence/wave5h2_tip_p2_vp_closures_2026-12-29.md:6-8`). Does **not** satisfy `stage=stage2` selectors or rebuilt Stage-3a self-hosted compiler blockers. `backend=llvm` / `cranelift` for native builds; `backend=interpreter` for `TIP_BIN run` (`execution_mode=interpreter`). `environment_id=linux_x86_64`.
  - **Scope-reuse hygiene check:** `scripts/check/check-stage2-interp-scope-reuse.shs --stage2 "$TIP_BIN"` -> `PASS - 7 of 7 form(s) compared, no name of a finished call is visible` (`RC=0`)
- **Fresh Seed (`SEED`):** `/home/yoon/.gemini/antigravity-cli/brain/23ebe0f2-f747-49f1-b586-954ad47829fe/scratch/fresh-seed-bin/simple`
  - **Binary SHA256:** `bb5668539aaa64c751060858f82138a55f6cb5c2dfca253e6be86461ea6ed395`
- **Execution Guard:** Every `TIP_BIN` and `SEED` invocation ran sequentially inside `systemd-run --user --scope -p MemoryMax=6G -- timeout 120s ...`.

## Summary Table (16 Candidates)

| # | Bug ID | Verdict | Summary of Measured Evidence |
|---|---|---|---|
| 1 | `host_compositor_draw_ir_frame_residue_2026-12-03` | HELD `verification_pending` | `TIP_BIN` has no `libvulkan` linked and native binaries return `rt_is_jit_runtime()=false` while `host_compositor_gui_frame_memory_spec.spl:131` asserts `rt_is_jit_runtime()==true`; Vulkan HW native lane unexercised. |
| 2 | `gui_content_software_window_rss_growth_26mb_per_frame_2026-11-30` | HELD `verification_pending` | Selector is `execution=jit`; `TIP_BIN` native binaries report `rt_is_jit_runtime()=false`, and seed JIT still grows ~559 KB/frame (+27.98 MB / 50f) from non-array object retention. |
| 3 | `interp_frontend_hir_lowering_rss_over_6gb_2026-12-14` | HELD `verification_pending` | On `TIP_BIN`: `interpreter_mut_param_copyout_spec.spl` peaked at `3,405,368 KiB` (70.30s), while `interpreter_backend_index_store_owned_spec.spl` hit `5,016,236 KiB` at 42/546 modules (120s timeout) and `interpreter_backend_walker_slice4_spec.spl` hit `5,022,648 KiB` at 53/546 modules (120s timeout). |
| 4 | `option_narrow_trait_field_assign_empty_owner_2026-11-29` | **CLOSED** | `SIMPLE_SPEC_COMPILER="$TIP_BIN"` `option_narrow_trait_field_native_spec.spl` **7/7 PASS** (`RC=0`); `option_unguarded_assign_advisory_gate_spec.spl` **9/9 PASS** (`RC=0`). |
| 5 | `hir_rejects_return_unit_in_untyped_main_2026-09-01` | HELD `verification_pending` | Tiny `return ()` probe passes `TIP_BIN run` (`RET_UNIT_OK`, `RC=0`) and `native-build --backend llvm` (`RC=0`); `admin_transport_check.spl` lowered all 165 modules with 0 `untyped function returns a value` errors and passed 20+ runtime checks before 120s timeout (`RC=143`). |
| 6 | `native_sspec_four_failures_exit_zero_2026-09-29` | HELD `verification_pending` | Direct `rt_bdd_record_result(false)` probe native-built by `TIP_BIN` printed `RECORDED_FAIL` and exited 1 (`RC=1`), confirming runtime fix, but `native_spec_exit_code_spec.spl` (2x 113-module `std.spec` builds) timed out at 120s (`RC=124`). |
| 7 | `shb_cache_process_file_never_parses_the_source_2026-12-25` | HELD `verification_pending` | Compiled Stage-2 SHB probe (`256`-module closure) reached 59/256 HIR modules before 120s timeout (`RC=124`); compiled Stage-2 proof requires a longer-timeout run. |
| 8 | `shb_extractor_puts_type_numbers_into_text_fields_2026-12-25` | HELD `verification_pending` | Same compiled Stage-2 SHB probe (`256`-module closure) reached 59/256 HIR modules before 120s timeout (`RC=124`). |
| 9 | `selfhosted_nested_fn_self_call_unresolved_2026-12-22` | HELD `verification_pending` | `TIP_BIN` passed `check-stage2-interp-scope-reuse.shs` (7/7) and nested `fact(5)` -> `120` on `run`, LLVM, and Cranelift (`RC=0`), but `persistent_sorted_map_spec.spl` failed at line 240 (`m.min_entry()` -> `indexing requires an array`, `RC=1`). |
| 10 | `native_build_shared_hir_cache_provider_entry_vanishes_2026-12-23` | HELD `verification_pending` | Exact `blk_r2b_stage2` concurrent sweep on `TIP_BIN` triggered 30 `[unit-tldr] import interface-hir vanished path=` recoveries with 0 `E-UNIT-TLDR-PROVIDER-METADATA` errors, but MIR shard phase failed with `ICE[mir_lower]: MIR lowering missing HIR module` and timed out (`RC=124`). |
| 11 | `core_interpreter_star_import_misses_reexported_names_2026-12-26` | HELD `verification_pending` | Compiled Stage-2 `core_jit_interpret` star-import probe (`261`-module closure) reached 39/261 HIR modules before 120s timeout (`RC=124`). |
| 12 | `dict_var_copy_interp_copies_native_aliases_2026-12-24` | HELD `verification_pending` | `TIP_BIN` (`stage1`) `native-build --backend llvm` on mutable Dict copy/reassignment probe exited 0 and printed `a=1 b=2 c=77 has_extra=false` (`RC=0`); `dict_var_copy_native_spec.spl` **4/4 PASS** and `closure_capture_array_dict_snapshot_spec.spl` **3/3 PASS**. Held strictly on `blk_stage3a_native_verify_20261229` and `stage=stage2` selector (`stage1 != stage2`). |
| 13 | `interp_omitted_optional_field_missing_2026-12-26` | **CLOSED** | `TIP_BIN` (`stage1`) `run` (`execution_mode=interpreter`, `backend=interpreter`) on inline 2-struct/class probe (`S(b: 2).v ?? 40`, `C(name: "ok").note ?? "none"`) printed `s=2 x=40 c=ok y=none tag=7` (`RC=0`); `interpreter_omitted_optional_field_spec.spl` **6/6 PASS** and `interpreter_omitted_optional_field_prevention_spec.spl` **6/6 PASS**. |
| 14 | `native_closure_index_write_reaches_captured_array_2026-12-22` | HELD `verification_pending` | `TIP_BIN` (`stage1`) `native-build` on captured var array & dict snapshot probe passed on BOTH `--backend llvm` (`a! 6 a:v1? outer=new:99`, `RC=0`) and `--backend cranelift` (`a! 6 a:v1? outer=new:99`, `RC=0`), and rejected `xs[0] = 9` inside closure with HIR error (`RC=1`); `closure_captured_write_spec.spl` **14/14 PASS** and `closure_capture_array_dict_snapshot_spec.spl` **3/3 PASS**. Held strictly on `blk_stage3a_native_verify_20261229` and `stage=stage2` selectors (`stage1 != stage2`). |
| 15 | `native_method_on_coalesced_optional_unresolved_2026-12-25` | HELD `verification_pending` | `TIP_BIN` (`stage1`) `native-build --backend llvm` on `fn f(q: i64?) -> i64: (q ?? 0).abs()` and `f64?` coalesce probe exited 0 and printed `3 0 2.5` (`RC=0`); `coalesced_optional_numeric_method_spec.spl` **9/9 PASS** and `coalesced_receiver_identity_spec.spl` **5/5 PASS**. Held strictly on `blk_stage3a_native_llvm_coalesce_method` and `stage=stage2` selector (`stage1 != stage2`). |
| 16 | `native_result_unwrap_or_refuses_bool_and_named_payloads_2026-12-24` | HELD `verification_pending` | `TIP_BIN` (`stage1`) `native-build --backend llvm` built & ran `test/fixtures/repro/result_unwrap_or_bool/main.spl` (`true false`, `RC=0`) and an all-payloads probe covering Bool, Optional, Dict, Tuple, Struct, Class, Enum, and TypeAlias (`bool=true,false opt=7,99 dict=1,8 tup=3,9 st=1,8 cls=9,4 en=R,B al=5,0`, `RC=0`); `result_payload_shape_gaps_spec.spl` **13/13 PASS** and `result_unwrap_or_all_payloads_spec.spl` **9/9 PASS**. Held strictly on `blk_stage3a_native_result_unwrap_or` and `stage=stage2` selector (`stage1 != stage2`). |

## Detailed Evidence for Closed and Re-Held Bugs (6)

### 1. `option_narrow_trait_field_assign_empty_owner_2026-11-29` (CLOSED, `stage=stage1`)

- **Tip Native (`stage1`) Spec Replay:**
  ```
  SIMPLE_LIB=$PWD/src SIMPLE_BINARY=$SEED SIMPLE_SPEC_COMPILER=$TIP_BIN \
    $SEED test test/01_unit/compiler/codegen/option_narrow_trait_field_native_spec.spl --mode=interpreter
  ```
  Result: `SPEC FILE VERDICT: test/01_unit/compiler/codegen/option_narrow_trait_field_native_spec.spl outcome=OK declared>=7 executed=7 passed=7 failed=0 skipped=0 blocked=0 dropped=0` (`RC=0`). All 7 cases passed on `TIP_BIN` (`var`, `val`, `trait_opt`, `trait_opt_call`, `guarded_none`, `none_traps` static rejection `E-OPTION-UNGUARDED-ASSIGN`, and `call_arg_rejected`).
- **Prevention Spec Replay:**
  ```
  SIMPLE_LIB=$PWD/src SIMPLE_BINARY=$SEED \
    $SEED test test/01_unit/compiler/driver/option_unguarded_assign_advisory_gate_spec.spl --mode=interpreter
  ```
  Result: `outcome=OK declared>=9 executed=9 passed=9 failed=0` (`RC=0`).

### 2. `dict_var_copy_interp_copies_native_aliases_2026-12-24` (HELD `verification_pending`, `stage1` probe logged)

- **Tip Native (`stage1`) LLVM Build & Run:**
  Probe (`var a = {"k": 1}; var b = a; b["k"] = 2; b["extra"] = 99; var c = {"x": 10}; c = a; c["k"] = 77`) compiled with:
  ```
  SIMPLE_LIB=$PWD/src SIMPLE_BINARY=$TIP_BIN \
    $TIP_BIN native-build --backend llvm --entry build/wave5h3_probes/p12_dict_var_copy.spl -o build/wave5h3_probes/p12_bin
  ```
  Result: `BUILD_RC=0`, runtime stdout `a=1 b=2 c=77 has_extra=false`, `RUN_RC=0`.
- **Reproducer & Prevention Specs (`SEED`):**
  - `test/01_unit/compiler/mir/dict_var_copy_native_spec.spl`: `outcome=OK declared>=4 executed=4 passed=4 failed=0` (`RC=0`).
  - `test/01_unit/compiler/mir/closure_capture_array_dict_snapshot_spec.spl`: `outcome=OK declared>=3 executed=3 passed=3 failed=0` (`RC=0`).
- **Hold Reason:** Blocker `blk_stage3a_native_verify_20261229` and `stage=stage2` selector require a rebuilt Stage-3a self-hosted native compiler / `stage2` receipt (`TIP_BIN` is `stage1`).

### 3. `interp_omitted_optional_field_missing_2026-12-26` (CLOSED, `stage=stage1`, `backend=interpreter`)

- **Tip (`stage1`) Self-Hosted Interpreter Run (inline 2-struct/class probe):**
  Inline probe constructing `struct S { b: i64, v: i64? }` with `S(b: 2)` and `class C { name: text, note: text?, tag: i64 = 7 }` with `C(name: "ok")`, reading `s.v ?? 40` and `c.note ?? "none"` (not a full `_spec.spl` replay under `TIP_BIN`):
  ```
  SIMPLE_LIB=$PWD/src $TIP_BIN run build/wave5h3_probes/p13_omitted_opt.spl
  ```
  Result: stdout `s=2 x=40 c=ok y=none tag=7`, `RC=0` (`execution_mode=interpreter`, `backend=interpreter`, `stage=stage1`, `executed_count=2`).
- **Reproducer & Prevention Specs (`SEED`):**
  - `test/01_unit/compiler/backend/interpreter_omitted_optional_field_spec.spl`: `outcome=OK declared>=6 executed=6 passed=6 failed=0` (`RC=0`).
  - `test/01_unit/compiler/backend/interpreter_omitted_optional_field_prevention_spec.spl`: `outcome=OK declared>=6 executed=6 passed=6 failed=0` (`RC=0`).

### 4. `native_closure_index_write_reaches_captured_array_2026-12-22` (HELD `verification_pending`, `stage1` probe logged)

- **Tip Native (`stage1`) LLVM & Cranelift Build & Run:**
  - Snapshot probe (inlined, local, and escaping closures capturing `var xs` array and `var d` dict before outer mutations):
    - `--backend llvm`: `BUILD_RC=0`, stdout `a! 6 a:v1? outer=new:99`, `RUN_RC=0`.
    - `--backend cranelift`: `BUILD_RC=0`, stdout `a! 6 a:v1? outer=new:99`, `RUN_RC=0`.
  - Direct capture-write probe (`xs[0] = 9` inside closure):
    - `--backend llvm`: `BUILD_RC=1`, HIR error `cannot assign to captured variable xs inside a closure (line 4): closures capture enclosing locals by value and are read-only`.
- **Reproducer & Prevention Specs (`SEED`):**
  - `test/01_unit/compiler/20.hir/closure_captured_write_spec.spl`: `outcome=OK declared>=14 executed=14 passed=14 failed=0` (`RC=0`).
  - `test/01_unit/compiler/mir/closure_capture_array_dict_snapshot_spec.spl`: `outcome=OK declared>=3 executed=3 passed=3 failed=0` (`RC=0`).
- **Hold Reason:** Blocker `blk_stage3a_native_verify_20261229` and `stage=stage2` selectors require a rebuilt Stage-3a self-hosted native compiler / `stage2` receipt (`TIP_BIN` is `stage1`).

### 5. `native_method_on_coalesced_optional_unresolved_2026-12-25` (HELD `verification_pending`, `stage1` probe logged)

- **Tip Native (`stage1`) LLVM Build & Run:**
  Probe (`fn f(q: i64?) -> i64: (q ?? 0).abs()` and `fn g(q: f64?) -> f64: (q ?? -2.5).abs()`) compiled with:
  ```
  SIMPLE_LIB=$PWD/src SIMPLE_BINARY=$TIP_BIN \
    $TIP_BIN native-build --backend llvm --entry build/wave5h3_probes/p15_coalesce_abs.spl -o build/wave5h3_probes/p15_bin
  ```
  Result: `BUILD_RC=0`, stdout `3 0 2.5`, `RUN_RC=0`.
- **Reproducer & Prevention Specs (`SEED`):**
  - `test/01_unit/compiler/mir/coalesced_optional_numeric_method_spec.spl`: `outcome=OK declared>=9 executed=9 passed=9 failed=0` (`RC=0`).
  - `test/01_unit/compiler/mir/coalesced_receiver_identity_spec.spl`: `outcome=OK declared>=5 executed=5 passed=5 failed=0` (`RC=0`).
- **Hold Reason:** Blocker `blk_stage3a_native_llvm_coalesce_method` and `stage=stage2` selector require a rebuilt Stage-3a self-hosted native compiler / `stage2` receipt (`TIP_BIN` is `stage1`).

### 6. `native_result_unwrap_or_refuses_bool_and_named_payloads_2026-12-24` (HELD `verification_pending`, `stage1` probe logged)

- **Tip Native (`stage1`) LLVM Build & Run:**
  - `test/fixtures/repro/result_unwrap_or_bool/main.spl`: `BUILD_RC=0`, stdout `true false`, `RUN_RC=0`.
  - All-payloads probe (Bool, Optional, Dict, Tuple, Struct, Class, Enum, TypeAlias): `BUILD_RC=0`, stdout `bool=true,false opt=7,99 dict=1,8 tup=3,9 st=1,8 cls=9,4 en=R,B al=5,0`, `RUN_RC=0`.
- **Reproducer & Prevention Specs (`SEED`):**
  - `test/01_unit/compiler/mir/result_payload_shape_gaps_spec.spl`: `outcome=OK declared>=13 executed=13 passed=13 failed=0` (`RC=0`).
  - `test/01_unit/compiler/mir/result_unwrap_or_all_payloads_spec.spl`: `outcome=OK declared>=8 executed=9 passed=9 failed=0` (`RC=0`).
- **Hold Reason:** Blocker `blk_stage3a_native_result_unwrap_or` and `stage=stage2` selector require a rebuilt Stage-3a self-hosted native compiler / `stage2` receipt (`TIP_BIN` is `stage1`).
