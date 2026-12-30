# Wave 5F-3: Stale Verification-Pending Spec Fixes and Bug Closures (2026-12-29)

Host: `linux_x86_64`
Worktree: `/home/yoon/dev/wt-wave5f3-vp-spec-fixes` (branch `work/fix-5-stale-vp-specs-wave5f3-20261229`)
Base commit: `92ac90ea9029b149e0db33171fea2c4396a6be10`
Memory guard: every Simple invocation ran sequentially under `systemd-run --user --scope -p MemoryMax=5G -- ...`.
Source edits under `src/`: **0**.

## Verified Binaries

| Label | Path | `source_sha` | `sha256sum` |
|---|---|---|---|
| Fresh local seed | `.../scratch/fresh-seed-bin/simple` | `7ceca7d5543f57c0c3ddada936494fdb983cd3fe` | `bb5668539aaa64c751060858f82138a55f6cb5c2dfca253e6be86461ea6ed395` |
| Admitted Stage-2 `rc.86` | `.../simple-bootstrap-1.0.0-rc.86-linux-x86_64/bin/simple-runtime` | `4c7b648b53d18a2c19e631a76b28204191ebf08c` | `0314897dd5bc847f11696cc7af0ca54b3c6daad219ca74337dae3b35b9f06930` |

## Ancestry Check Against Admitted Stage-2 `rc.86` (`4c7b648b53d18a2c19e631a76b28204191ebf08c`)

| Bug ID | Fix / Decision Commit(s) | In `rc.86`? |
|---|---|---|
| `hir_interpreter_reports_waiting_val_not_root_error_2026-12-23` | `71c8c77602c50c25098112037c829ab27db22530`, `d732f22ae7` | **YES** |
| `selfhosted_array_literal_of_instances_untyped_2026-12-23` | `69d668415c` | **YES** (`4e0ebf6274` landed later; verified on tip via seed) |
| `interp_range_bound_accessor_stops_2026-12-24` | `623e8cefbf1` (YES), `163793600e` (NO), `950816924b` (NO) | **PARTIAL (NO for `eval_for_open` empty-array & `element is None`)** |
| `dotq_as_bool_function_result_refused_2026-12-24` | `d9c1394e29` | **YES** (`f1052870db` landed later; verified on tip via seed) |
| `wlink_not_found_text_too_wide_2026-12-23` | Test-spec only (`remote_baremetal_runtime_spec.spl`) | N/A (spec + submodule fixture) |

## Per-Bug Summary & Receipts

### 1. `hir_interpreter_reports_waiting_val_not_root_error_2026-12-23` — **CLOSED**

- **Spec update**: `test/01_unit/compiler/backend/hir_interpreter_root_init_error_spec.spl`
  - Updated single-module `cyc_miss` expectation for Decision 28 (`d732f22ae7`) HIR cycle rejection:
    `"hir error in cyc_miss: the module values \`a\` and \`b\` need each other for their first value"`.
  - Added cross-module missing-binding cycle example (`cyc_m1` uses `cyc_m2.b`; `cyc_m2` uses `cyc_m1.a`) directly exercising `src/compiler/70.backend/backend/interpreter.spl:668-675` (`"err: cyc_m1.a: undefined variable"`).
- **Fresh seed receipts** (`bb5668539aaa64c751060858f82138a55f6cb5c2dfca253e6be86461ea6ed395`, tip `92ac90ea9029b149e0db33171fea2c4396a6be10`):
  - `test/01_unit/compiler/backend/hir_interpreter_root_init_error_spec.spl`: **5/5 PASS (RC=0)**
  - `test/01_unit/compiler/backend/imported_module_statements_run_spec.spl`: **17/17 PASS (RC=0)**
- **Admitted Stage-2 `rc.86` receipts** (`0314897dd5bc847f11696cc7af0ca54b3c6daad219ca74337dae3b35b9f06930`, `source_sha=4c7b648b53d18a2c19e631a76b28204191ebf08c`, contains `71c8c77602c50c25098112037c829ab27db22530`):
  - `SIMPLE_LIB=src simple-runtime run test/fixtures/repro/vpclean_r2c/root_init_error.spl`: **RC=1**, `Runtime error in test/fixtures/repro/vpclean_r2c/root_init_error.spl: Interpret error in test.fixtures.repro.vpclean_r2c.root_init_error: test.fixtures.repro.vpclean_r2c.root_init_error_bad.bad: division by zero at test/fixtures/repro/vpclean_r2c/root_init_error_bad.spl:4:11` (no waiting message).
  - `SIMPLE_LIB=src simple-runtime run test/fixtures/repro/vpclean_r2c/root_init_error_same_module.spl`: **RC=1**, `Runtime error in test/fixtures/repro/vpclean_r2c/root_init_error_same_module.spl: Interpret error in test.fixtures.repro.vpclean_r2c.root_init_error_same_module: test.fixtures.repro.vpclean_r2c.root_init_error_same_module.bad: division by zero at test/fixtures/repro/vpclean_r2c/root_init_error_same_module.spl:6:11` (no `invalid operands for +`).
- **Close evidence**:
  - `reproducer=test/01_unit/compiler/backend/hir_interpreter_root_init_error_spec.spl`
  - `prevention=test/01_unit/compiler/backend/imported_module_statements_run_spec.spl`

### 2. `selfhosted_array_literal_of_instances_untyped_2026-12-23` — **CLOSED**

- **Spec update**: `test/01_unit/compiler/hir/array_literal_of_instances_type_spec.spl`
  - Updated `val gen = [Box(v: 1), Box(v: 2)]` expectation to `"Array(Box)"` matching `4e0ebf6274` (`instantiated_constructor_type`).
  - Added unsettled generic negative control `val gen_unsettled = [Box(v: [])]` asserting `"Infer"` to pin the guard at `src/compiler/20.hir/hir_lowering/statements.spl:896`.
- **Fresh seed receipts** (`bb5668539aaa64c751060858f82138a55f6cb5c2dfca253e6be86461ea6ed395`):
  - `test/01_unit/compiler/hir/array_literal_of_instances_type_spec.spl`: **3/3 PASS (RC=0)**
  - `test/01_unit/compiler/hir/declared_call_binding_type_spec.spl`: **3/3 PASS (RC=0)**
  - `test/01_unit/compiler/hir/if_arm_tuple_empty_array_prevention_spec.spl`: **2/2 PASS (RC=0)**
- **Admitted Stage-2 `rc.86` receipt** (`0314897dd5bc847f11696cc7af0ca54b3c6daad219ca74337dae3b35b9f06930`, `source_sha=4c7b648b53d18a2c19e631a76b28204191ebf08c`, contains `69d668415c`):
  - `SIMPLE_LIB=src simple-runtime run test/fixtures/repro/bugclose_r1/array_literal_of_instances_u64.spl`: **RC=0**, stdout:
    ```
    declared 15
    inferred 15
    field 15
    loop 15
    ```
- **Close evidence**:
  - `reproducer=test/01_unit/compiler/hir/array_literal_of_instances_type_spec.spl`
  - `prevention=test/01_unit/compiler/hir/declared_call_binding_type_spec.spl`

### 3. `interp_range_bound_accessor_stops_2026-12-24` — **HELD `verification_pending`**

- **Spec update & new prevention spec**:
  - Updated `test/01_unit/compiler/backend/interpreter_range_bound_accessor_spec.spl:72` from `"err:unwrap called on None"` to `"err:pop: element is None"` matching `950816924b`.
  - Added distinct prevention spec `test/01_unit/compiler/backend/interpreter_range_bound_accessor_prevention_spec.spl` covering `first`, `last`, `pop`, and `at` in `0..xs.<acc>()`, `xs.<acc>()..n`, and `xs.<acc>()..:` across present values, empty arrays, and stored `None` elements.
- **Fresh seed receipts** (`bb5668539aaa64c751060858f82138a55f6cb5c2dfca253e6be86461ea6ed395`):
  - `test/01_unit/compiler/backend/interpreter_range_bound_accessor_spec.spl`: **7/7 PASS (RC=0)**
  - `test/01_unit/compiler/backend/interpreter_range_bound_accessor_prevention_spec.spl`: **4/4 PASS (RC=0)**
- **Honest Stage-2 `rc.86` blocker finding**:
  - `rc.86` (`source_sha=4c7b648b53d18a2c19e631a76b28204191ebf08c`) contains `623e8cefbf1` (bounded ranges & non-empty open range work: probe `0..xs.pop()` + `xs.first()..:` prints `012|123`, RC=0), **but predates** `163793600e` (`eval_for_open` `interp_open_accessor`) and `950816924b` (`<method>: element is None`).
  - Direct `rc.86` probes confirmed:
    - `for i in es.first()..:` on `[]` -> `RC=1`, `unwrap called on None` (expected after `163793600e`: `first on empty array`).
    - `for i in 0..ns.pop():` on `[Some(1), None]` -> `RC=1`, `unwrap called on None` (expected after `950816924b`: `pop: element is None`).
  - Held `verification_pending` on `blk_wave5f3_stage2_post_950816924b` awaiting an admitted Stage-2/3 binary whose source includes both `163793600e` and `950816924b`.

### 4. `dotq_as_bool_function_result_refused_2026-12-24` — **CLOSED**

- **Spec update**: `test/01_unit/compiler/type_infer/bool_return_optional_text_repro_spec.spl`
  - Updated the 6 `fn ... -> bool/text/bool?/text?` return-mismatch checks in examples 8 & 9 for Decision 51 (`f1052870db`) mandatory `[E-RETURN-TYPE]` + `E-TYPE-BOOL-TEXT` (`errors.len() == 2`, checking `errors.join("\n")` contains both `"[E-RETURN-TYPE]"` and `"E-TYPE-BOOL-TEXT"` plus `"|||NOTE:in fn ..."`).
  - Updated the 2 array-element invariance cases (`arr_b_ot` and `arr_t_ob`, where expected element is non-optional `bool`/`text` and found is optional `text?`/`bool?`) for Decision 20 promoted `[W-TYPE-ARRAY-ELEM]` + `E-TYPE-BOOL-TEXT` (`errors.len() == 2`), while keeping `arr_ot_b` and `arr_ob_t` at `errors.len() == 1`.
- **Fresh seed receipts** (`bb5668539aaa64c751060858f82138a55f6cb5c2dfca253e6be86461ea6ed395`):
  - `test/01_unit/compiler/type_infer/bool_return_optional_text_repro_spec.spl`: **12/12 PASS (RC=0)**
  - `test/01_unit/compiler/mir/native_exists_bool_places_prevention_spec.spl`: **1/1 PASS (RC=0)**
  - `test/01_unit/compiler/hir/w10f_exists_bool_places_spec.spl`: **5/5 PASS (RC=0)**
  - `test/01_unit/compiler/mir/native_exists_bool_places_repro_spec.spl`: **1/1 PASS (RC=0)**
- **Admitted Stage-2 `rc.86` receipts** (`0314897dd5bc847f11696cc7af0ca54b3c6daad219ca74337dae3b35b9f06930`, `source_sha=4c7b648b53d18a2c19e631a76b28204191ebf08c`, contains `d9c1394e29`):
  - `SIMPLE_LIB=src simple-runtime run test/fixtures/repro/rel100_c21f/exists_bool_results.spl`: **RC=0**, empty stdout (0 wrong lines).
  - `SIMPLE_LIB=src simple-runtime native-build --backend llvm --entry-closure --entry test/fixtures/repro/rel100_c21f/exists_bool_results.spl -o <scratch>/exists_bool_results_rc86` + execute: **BUILD_RC=0, EXEC_RC=0**, empty stdout (0 wrong lines), corroborating W20-A's Phase-3a W16 LLVM native-build PASS (`BUILD_RC=0, EXEC_RC=0`).
- **Close evidence**:
  - `reproducer=test/01_unit/compiler/type_infer/bool_return_optional_text_repro_spec.spl`
  - `prevention=test/01_unit/compiler/mir/native_exists_bool_places_prevention_spec.spl`

### 5. `wlink_not_found_text_too_wide_2026-12-23` — **CLOSED**

- **Submodule fixture initialized**: `examples/09_embedded/baremetal` checked out at pinned commit `6449daa871632a455b6e270e77bd482f33c37dc9` (unchanged gitlink), providing `examples/09_embedded/baremetal/baremetal/riscv32_test/test_riscv32_intensive.elf`.
- **Fresh seed receipts** (`bb5668539aaa64c751060858f82138a55f6cb5c2dfca253e6be86461ea6ed395`):
  - `test/03_system/feature/app/remote_baremetal/remote_baremetal_runtime_spec.spl`: **7/7 PASS, 0 failed, 12 hardware-probe skipped (RC=0)**
  - `test/01_unit/app/debug/remote/wlink_error_guard_prevention_spec.spl`: **2/2 PASS (RC=0)**
- **Close evidence**:
  - `reproducer=test/03_system/feature/app/remote_baremetal/remote_baremetal_runtime_spec.spl`
  - `prevention=test/01_unit/app/debug/remote/wlink_error_guard_prevention_spec.spl`
