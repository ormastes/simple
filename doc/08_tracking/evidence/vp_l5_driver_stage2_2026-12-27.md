# Lane VP-L5 Verification Evidence — Driver & Stage-2 Batch (2026-12-27)

- **Lane:** `VP-L5` (`work/rel100-vp-l5-driver-stage2-20261227`)
- **Base SHA:** `1224139c659904c737009910f86a85f791d1b580`
- **Host Environment:** `linux_aarch64` (`clang` `/usr/lib/llvm-18/bin/clang`, `cc` `/usr/bin/cc`)
- **Seed Binary:** `/home/yoon/dev/simple/bin/local/simple`
  - SHA-256: `8fa24ec3f70f7103e1b59f238edf6d55e88568f2faa5bcbda5d64ee35d58eb11`
- **Admitted Stage-2 Binary:** `/home/yoon/.cache/rel100-boot/out/stage3/aarch64-unknown-linux-gnu/stage2-admitted/simple`
  - SHA-256: `058249da04f49b2f6206e256aa301aa6cf440cb0d9f674a5cc67857a14352779`
  - Source SHA: `b4765dcc2d56fc09a4574cf05ff552e1090870c7` (ancestor of `1224139c659904c737009910f86a85f791d1b580`)

---

## 1. Closed Bug Shards (4)

### 1.1 `native_any_dict_merges_records_of_two_types_2026-12-25`
- **Spec fix:** Converted embedded test program snippets in `test/01_unit/compiler/mir/any_dict_struct_key_refused_native_spec.spl` to raw `r"""..."""` strings so `{Sym(id: 5): 1}` and `{1: 2}` are not lexed as outer format-specifier string interpolations.
- **Prevention spec added:** `test/01_unit/compiler/mir/any_dict_struct_key_prevention_spec.spl` (0 stubs/placeholders; verifies `u64` single-field struct and `u64` unit refusal, `Option`/`Result` wrapper refusal, mixed module-global + mutable module-global store + default parameter refusal, positional & named call argument refusal, and native key separation across unitless enums, two distinct enums, `bool` vs `i64`, `i64` vs `f64`, and `text` vs `i64`).
- **Seed test results (`8fa24ec3f70f`):**
  - `test/01_unit/compiler/mir/any_dict_struct_key_refused_native_spec.spl`: `6 total, 6 passed, 0 failed` (`RC=0`)
  - `test/01_unit/compiler/mir/any_dict_struct_key_prevention_spec.spl`: `5 total, 5 passed, 0 failed` (`RC=0`)
- **Admitted Stage-2 LLVM native replay (`058249da04f4`, source `b4765dcc2d56`):**
  - Negative builds (`d[Sym(id: 5)] = 1; d[Oth(n: 5)] = 2`, mixed `{Sym(id: 5): 1, Oth(n: 5): 2}`, `Box(d: {Sym(id: 5): 1})`, default parameter `d: Dict<any, i64> = {Sym(id: 5): 1}`, mixed module global `val G: Dict<any, i64> = {Sym(id: 5): 1, Oth(n: 5): 2}`): all refused with `E-MIR-STRUCT-DICT-KEY` (`RC=1`).
  - Positive control (`{Sym(id: 5): 1, Sym(id: 6): 2}` + `da[(1, 2)] = 3` + `Wrap.D(d: {1: 2})`): built cleanly (`RC=0`, ELF SHA-256 `404e51b6b2581acc4aecc86cd0d66bffe8df5d8ac164382f2743b9ec8ce17ec3`) and printed `typed=2:1 tuple=1:3 wrap=2` (`RUN_RC=0`).

### 1.2 `native_build_fabricates_weak_stub_for_unimplemented_extern_2026-08-18`
- **Gate script fix:** Updated `probe_build()` (and its `--selftest` mock compiler) in `scripts/check/check-native-extern-fabrication.shs` to unset `SIMPLE_HIR_SHARDING` and `SIMPLE_MIR_SHARDING` while keeping `SIMPLE_FILE_WORKERS=1` (`--threads 1`), aligning with the mandatory `file -> obj`-only driver gate (`src/app/cli/native_build_output_plan.spl`).
- **Seed test results (`8fa24ec3f70f`, `73/73 PASS`):**
  - `test/01_unit/compiler/linker/hosted_extern_fabrication_fence_spec.spl`: `33/33 PASS`
  - `test/01_unit/compiler/driver/native_executable_input_drift_spec.spl`: `8/8 PASS`
  - `test/01_unit/compiler/driver/native_link_receipt_temp_output_spec.spl`: `2/2 PASS`
  - `test/01_unit/compiler/driver/native_link_thin_receipt_spec.spl`: `1/1 PASS`
  - `test/01_unit/compiler/driver/native_link_receipt_v1_spec.spl`: `12/12 PASS`
  - `test/01_unit/compiler/linker/hosted_elf_weak_symbol_spec.spl`: `8/8 PASS`
  - `test/01_unit/compiler/linker/hosted_extern_scan_failure_spec.spl`: `6/6 PASS`
  - `test/01_unit/compiler/frontend/bare_extern_declaration_spec.spl`: `2/2 PASS`
  - `test/01_unit/compiler/linker/native_extern_guard_control_spec.spl`: `1/1 PASS`
- **Admitted Stage-2 LLVM native verification (`058249da04f4`, source `b4765dcc2d56` >= `2ee98c0cfa8f` >= `4287e4e670e8` >= `a27f5390548`):**
  - `sh scripts/check/check-native-extern-fabrication.shs --selftest`: `50/50 PASS` (`RC=0`).
  - Live `SIMPLE_BINARY=<stage2> sh scripts/check/check-native-extern-fabrication.shs`: `PASS` (`RC=0`; control ran `ctrl-ok` exit 7, and `[default]`, `[strict]`, `[attribute-default]`, `[attribute-strict]` all diagnosed `lane_definitely_absent_probe` and left no output).
  - Receipt-path extern guard + output preservation (`SIMPLE_LINK_RECEIPT=1` on `test/fixtures/repro/bugclose_c1/absent_extern.spl`): fresh output refused (`RC=1`, `EXISTS=NO`, named `lane_c1_absent_function`); pre-existing executable at `-o` preserved intact (`RC=1`, `PRIOR_OUT=preserved-prior-exe`, `PRIOR_RCPT_EXISTS=NO`).
  - Live `SIMPLE_LINK_RECEIPT=1` warm cache-hit verification (`test/fixtures/repro/bugclose_c1/link_receipt_program.spl` across two isolated build caches to the same `-o` output): `RC1=0`, `RC2=0`, `<out>.link-receipt` published (`RECEIPT_EXISTS=YES`), `0` `.tmp.link-receipt` files left behind (`TMP_RECEIPTS=0`), second build hit `[link-receipt] hit:` (`HIT=1`), and output ELF (`bee7fcdc4ffcc731e9466c05d4fec1871d453e42e16ba30abe05995d2ce76e4c`) printed `receipt program 42` (`RUN_RC=0`).

### 1.3 `native_generic_result_of_optional_element_coalesce_is_address_2026-12-24`
- **Prevention spec added:** `test/01_unit/compiler/mir/generic_nested_optional_coalesce_prevention_spec.spl` (0 stubs/placeholders; verifies single-level `T??` coalesce for `[text?]`, `[bool?]`, `[f64?]`, and two-step chained `[i64?]` carrying sentinel values `0` and `3`).
- **Seed test results (`8fa24ec3f70f`):**
  - `test/01_unit/compiler/mir/optional_coalesce_and_cast_native_spec.spl`: `8 total, 8 passed, 0 failed` (`RC=0`)
  - `test/01_unit/compiler/mir/generic_nested_optional_coalesce_prevention_spec.spl`: `2 total, 2 passed, 0 failed` (`RC=0`)
- **Admitted Stage-2 LLVM native replay (`058249da04f4`, source `b4765dcc2d56`):**
  - Compiled and ran `head<T>(xs: [T]) -> T?` + `with_param`/`with_nil`/`with_sentinel(3)` over `[i64]` and `[i64?]` (`RC=0`, ELF SHA-256 `0903bb574c3e61685795d9c5ff6b96acd432d4c4a3a4bbfa6dd1e1bdd34ec55d`): printed exact `plain=5,9 some=5,true,5 none=nil,true,0 empty=9,3 sent3=3,true,3 nil=true inner_none=true` (`RUN_RC=0`).

### 1.4 `native_item_of_mapped_list_beside_nil_reads_three_as_nil_2026-12-26`
- **Seed test results (`8fa24ec3f70f`):**
  - `test/01_unit/compiler/mir/mapped_list_item_beside_nil_native_spec.spl`: `1 total, 1 passed, 0 failed` (`RC=0`)
  - `test/01_unit/compiler/mir/unknown_word_beside_float_spec.spl`: `10 total, 10 passed, 0 failed` (`RC=0`)
- **Admitted Stage-2 LLVM native replay (`058249da04f4`, source `b4765dcc2d56`):**
  - Compiled and ran `l.map(\x: x + 0)` and loop variable `i` beside `nil` over `[1, 0, 3]` and `[-1, 0, 3]` (`RC=0`, `0` `W-JOIN-UNTYPED-WORD` diagnostics, ELF SHA-256 `66184c75f697b1c2729616c36a88102f70c1febaaad559dd3b99b2bb4f57b076`): printed exact `mapped=77 0 3 direct=77 0 3 copied=77 0 3` (`RUN_RC=0`).

---

## 2. Kept `verification_pending` Shards (7)

1. **`check_exits_2_without_message_under_selfhosted_run_2026-12-24`:**
   - Seed `check_without_scope_support_spec.spl` `2/2 PASS`, `check_scope_failure_message_spec.spl` `3/3 PASS`.
   - Cold Stage-2 (`058249da04f4`, source `b4765dcc2d56` containing `96a9f450df2` + `725739fa879`) `run test/01_unit/app/check/check_without_scope_support_spec.spl` lowered `86/472` HIR modules cleanly (`failed=0`) before hitting the 180s lane cap (`rc=124`, log SHA-256 `ea6f7a3daf67d7fccddb6ea4fa08744be429c71d14ebb4e7e5e25b86441c739e`) while the host `stage2-compiler-tests` campaign was running. Held on `blk_selfhosted_spec_run` pending an uncontested ~40-min Stage-2 `run` slot.
2. **`mir_dict_read_bare_struct_provenance_2026-11-07`:**
   - Seed `dict_read_struct_owner_provenance_spec.spl` `8/8 PASS`, `dict_read_struct_owner_prevention_spec.spl` `3/3 PASS`.
   - Admitted Stage-2 (`058249da04f4`) LLVM native-build of `test/fixtures/compiler/dict_read_struct_owner_provenance/main.spl` `PASS` (`dict-read-struct-owner-provenance-ok`, ELF SHA-256 `32518b117abc0991f85361d05a0eb5317b06da644dac6510c7b1820b0c97956f`); Stage-2 `compiler_cli_build.log` had `0` ambiguous struct/class owner errors.
   - Held on `blk_stage3_compiler_cli`: Stage-2 `compiler_cli_build` timed out (`result=TIMEOUT`, `status=124` at `10802s`) and no Stage-3 binary / Stage-3 `compiler_cli_build` exists yet.
3. **`mir_null_coalesce_third_module_method_default_2026-12-24`:**
   - Seed `third_module_method_coalesce_default_spec.spl` `4/4 PASS`.
   - Admitted Stage-2 (`058249da04f4`, source `b4765dcc2d56` containing `a34ca747018`) LLVM native-build of `test/fixtures/repro/vpclean_r2d/third_module_default/main.spl` `PASS` (`10 20 -1`, ELF SHA-256 `8bd9cabb4cdb784987eb54000eaa5c49bc1201349d40d6fea8213b0a8aa7ff39`); `compiler_cli_build.log` had `0` null-coalesce fallback errors.
   - Held on `blk_stage2_with_fix`: Stage-2 `compiler_cli_build` ended with `result=TIMEOUT` (`status=124` at `10802s`) rather than `result=PASS`.
4. **`native_build_tree_rss_no_default_budget_2026-12-16`:**
   - Seed `shard_tree_default_budget_spec.spl` `12/12 PASS`, `shard_tree_nested_grant_spec.spl` `21/21 PASS` (`33/33 PASS`).
   - Held on `blk_full_cli_6gb_remeasure_20261225`: Stage-2 `058249da04f4` `compiler_cli_build` (`--threads 4`) logged `[codegen] 15/15 rss_mib=7107` (> 6 GiB) and `result=TIMEOUT` (`status=124` at `10802s`).
5. **`phase2_matrix_hir_cache_decode_refusal_missing_module_surface_2026-11-12`:**
   - Seed `hir_cache_store_selfcheck_real_modules_spec.spl` `4/4 PASS`.
   - Stage-2 `058249da04f4` `compiler_cli_build.log` logged `0` HIR-cache decode refusals (`refused=0 io_failed=0` across all 14 store-rate windows) and `0` missing-surface errors, but `compiler_cli_build` ended with `result=TIMEOUT` (`status=124` at `10802s`) and `test_runner_build` is still running. Held on `blk_stage2_cold_matrix_rerun`.
6. **`smf_object_spool_name_over_name_max_2026-12-23`:**
   - Seed `smf_object_spool_spec.spl` `10/10 PASS`.
   - Stage-2 `058249da04f4` (`b4765dcc2d56`, contains `f08f418f3b540968b6106afbbecef7a3af723681`) `compiler_cli_build.log` had `0` `File name too long` / spool write errors across SCV snapshot paths, but `compiler_cli_build` ended with `result=TIMEOUT` (`status=124` at `10802s`). Held on `blk_stage2_compiler_test_gate_rerun`.
7. **`jit_class_mutation_drop_characterization_2026-07-04`:**
   - Seed `interp_value_semantics_b35_spec.spl` `14/14 PASS`, `class_element_reference_spec.spl` `4/4 PASS` (`18/18 PASS`).
   - Held on `blk_w3_l2_stage3_interp_runner`: no admitted Stage-3/4 self-hosted `test`/interpreter runner is available on this host yet, and TODO 1217 plain-parameter mutation migration baseline remains `open` (~10,146 sites).
