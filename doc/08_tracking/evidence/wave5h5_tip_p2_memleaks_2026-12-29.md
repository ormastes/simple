# Wave 5H-5 — Tip Native Compiler (`stage1`) P2 Memory-Leak & Verification-Pending Sweep (2026-12-29)

## Environment & Compiler Identity

- **Host:** `linux-x86_64`
- **Checkout Base (`HEAD^` / `origin/release/1.0.0`):** `408e45f47800bc6f43711725b9e4021ef246a70e` (probes executed on `63b748753d1e2e3ea34d63c0bbac730bddae9138` and rebased onto `408e45f47800bc6f43711725b9e4021ef246a70e`)
- **Tip Native Compiler (`TIP_BIN`, `stage=stage1`):** `/home/yoon/dev/wt-tip-stage1-file-obj/build/bootstrap/stage1/simple`
  - **Source SHA:** `de200d5e0bd1efb3d1fc730e710e35bc090655a4`
  - **Binary SHA256:** `9ef49f3ad0dfdead886a8eb68e6da45e0ec177fb14d6b40b4d779c48d5268bcf`
  - **Stage Identity:** `stage=stage1`, pure seed-native `file -> obj` build (NO `stage2-provenance.receipt`). Does **not** satisfy `stage=stage2` or `stage=stage3` selectors or rebuilt Stage-2/Stage-3a self-hosted compiler blockers. `backend=llvm` for `TIP_BIN native-build --backend llvm`; `backend=interpreter` for `TIP_BIN run`. `environment_id=linux-x86_64`.
- **Fresh Seed (`SEED`):** `/home/yoon/.gemini/antigravity-cli/brain/23ebe0f2-f747-49f1-b586-954ad47829fe/scratch/fresh-seed-bin/simple`
  - **Binary SHA256:** `bb5668539aaa64c751060858f82138a55f6cb5c2dfca253e6be86461ea6ed395`
- **Execution Guard:** Every `TIP_BIN` and `SEED` invocation ran sequentially inside `systemd-run --user --scope -p MemoryMax=5G -p TasksMax=256 timeout 120s ...`. Zero Cargo builds and zero phased HIR/MIR/OBJ builds were executed.

## Fix Ancestry Check against `TIP_BIN` (`de200d5e0b`)

- `840f9a04ec` (`lambda_made_in_loop_not_freed_natively_2026-12-25`): ancestor of `de200d5e0b` (OK)
- `3a3131038e` & `ac8fe54a3e` (`native_enum_and_result_with_a_value_never_freed_2026-12-26`): ancestors of `de200d5e0b` (OK)
- `743b2edc07` (Wave 5D-2, `native_mut_parameter_replacement_keeps_old_block_2026-12-25`): ancestor of `de200d5e0b` (OK)
- `6b81229f0b` (`native_plain_match_arm_on_optional_misses_2026-12-26`): ancestor of `de200d5e0b` (OK)
- `1aa9ef6380` (`change_to_a_temporary_is_lost_without_message_2026-12-26`): ancestor of `de200d5e0b` (OK)
- `6486e1fd8d` (`native_build_threads1_specs_vs_fail_closed_pool_2026-12-22`): ancestor of `de200d5e0b` (OK)
- `2ebc6176ce` (`mir_text_bytes_unresolved_inferred_trim_receiver_2026-10-23`, `sdn/parser.spl` workaround retired): ancestor of `de200d5e0b` (OK)

## Summary Table (8 Audited Shards)

| # | Bug ID | Initial Status | Verdict | Measured Evidence Summary |
|---|---|---|---|---|
| 1 | `lambda_made_in_loop_not_freed_natively_2026-12-25` | `verification_pending` | HELD `verification_pending` (`stage1` PASS logged) | `TIP_BIN` (`stage1`) LLVM AOT 2M `lc(kb)` + 500k direct/transitive + 500k nested/branch loop under `M_PERTURB=165 SIMPLE_MEM_HARDEN=1 SIMPLE_ARRAY_FREE_QUARANTINE=1`: `BUILD_RC=0`, `RUN_RC=0`, `hwm1=1640`, `hwm2=1764`, `hwm3=1764` KiB, `RSS_KB=1172` (flat vs 130 MB before); `SEED` repro 3/3 + prev 1/1 PASS (`RC=0`). Held on `crit_stage3a_repro` (`stage=stage3`). |
| 2 | `native_enum_and_result_with_a_value_never_freed_2026-12-26` | `verification_pending` | HELD `verification_pending` (`stage1` PASS logged) | `TIP_BIN` (`stage1`) LLVM AOT PASS on both default and `SIMPLE_NATIVE_TEXT_RC=3`: 500k-iter probe `hwm=2384` KiB / `RSS_KB=2000` (default) and `hwm=2400` KiB / `RSS_KB=1880` (`RC=3`, hardened `M_PERTURB=165`); `forms.spl` (1M x 2 steps) prints `0 and 0 bytes per call` for both `Result of a record` (`RSS_KB=1380` def, `1640` `RC=3`) and `enum with a value` (`RSS_KB=2200` def, `2148` `RC=3`); all 4 `SEED` specs PASS (3/3, 1/1, 2/2, 4/4). Held on `crit_stage3a_forms` (`stage=stage3`). |
| 3 | `native_mut_parameter_replacement_keeps_old_block_2026-12-25` | `verification_pending` | HELD `verification_pending` (LIVE FAILURES + `stage3a` logged) | `TIP_BIN` (`stage1`) LLVM AOT hardened: 5/6 RSS modes flat (`[i64]` 800k `hwm=1860`/`RSS_KB=1372`, `[text]` 200k `1864`/`1372`, `Dict` 200k `1880`/`1372`, `Row` 200k `1996`/`1628`, `repeat+calls` 200k `2004`/`1692`) and alias-safety PASS (`alias-safe-ok`, `RC=0`), BUT `[f64]` 200k regressed to `hwm=25592` KiB (`RSS_KB=25592`; `26420` KiB on `SEED`, > `16384` KiB budget -> `mut_parameter_replacement_leak_prevention_spec.spl` 1/2 FAIL), and `mut_parameter_replaced_native_spec.spl` failed 2/3 (`mut_replaced_whole` Dict holder printed `at the caller a1,` vs expected `x7,y8,` after `a881deea65` Dict copy semantics). Also requires `stage3a_self_hosted_rebuild` and applicability triage. |
| 4 | `native_plain_match_arm_on_optional_misses_2026-12-26` | `verification_pending` | HELD `verification_pending` (6/7 PASS incl. `Own.None` fix; 1/7 `hamt_node` typecheck FAIL) | `TIP_BIN` (`stage1`) LLVM AOT: `FORMS` matches 14/14 lines including line 12 `o own full nil \| other full nil` (fixed since `6b81229f0b`), `THREE` 15/15 PASS, `READS` 5/5 PASS, `EMPTY` traps as expected (`green` + force unwrap panic, `RC=1`), `NOT_OPTIONAL` refused in MIR (`RC=1`, no `nil`), `VEC` (`rrb_node.spl`) 5/5 PASS. HOWEVER, `MAP` (`hamt_node.spl` + `MAP_MAIN`) fails `TIP_BIN` typecheck (`BUILD_RC=1`) at `hamt_node.spl:159:28` (`Optional` cannot satisfy non-optional return type of `hamt_set`), and `SEED` `plain_arm_on_optional_native_spec.spl` timed out at 120s (`RC=124`). |
| 5 | `change_to_a_temporary_is_lost_without_message_2026-12-26` | `verification_pending` | HELD `verification_pending` (`stage1` PASS with `SIMPLE_TYPECHECK_WARN=1` logged) | `TIP_BIN` (`stage1`) with `SIMPLE_TYPECHECK_WARN=1` emits all 4 expected `SPL-USE-003` warnings (`push`, `push`, `push`, `add`) on `test/fixtures/repro/slice_search_faults/change_a_temporary.spl` in `check` (`RC=0`), `native-build --backend llvm` (`BUILD_RC=0`, binary prints `3 1`, `RUN_RC=0`), and `run` (4 warnings before interpreter runtime error on `v[0..2]` range index, `RC=1`); default invocation without `SIMPLE_TYPECHECK_WARN=1` emits 0 warnings. `SEED` repro 2/2 and prev 6/6 PASS (`RC=0`). Held on `blk_stage2_temp_mut` (Stage-2 rebuild + language-owner ruling on `f()[0] = 5`). |
| 6 | `native_build_threads1_specs_vs_fail_closed_pool_2026-12-22` | `verification_pending` | HELD `verification_pending` (`stage1` lightweight probe + `SEED` policy specs PASS logged) | `TIP_BIN` (`stage1`) lightweight single-file `native-build --backend llvm --threads 1` built and ran `p6_hello.spl` (`BUILD_RC=0`, stdout `hi`, `RUN_RC=0`, confirming `57f8649f445` 1-worker file->obj admission); `SEED` `native_build_pool_refusal_spec.spl` 20/20 PASS (`RC=0`) and `file_worker_pool_address_space_spec.spl` 17/17 PASS (`RC=0`). `native_build_hir_sharding_spec.spl` skipped (requires phased HIR sharding). Held on `nested_stage2` (`stage=stage2`), `windows` (`host_os=windows`), and all 3 active blockers. |
| 7 | `native_list_add_needs_core_c_bundle_2026-12-23` | `open` | SKIPPED (status is `open`) | Shard status is `open`, not `verification_pending`; skipped untouched per wave instructions. |
| 8 | `mir_text_bytes_unresolved_inferred_trim_receiver_2026-10-23` | `verification_pending` | HELD `verification_pending` (`stage1` lightweight probe + `SEED` spec PASS logged) | Workaround retired at `src/lib/common/sdn/parser.spl:33` (`2ebc6176ce`); `TIP_BIN` (`stage1`) LLVM AOT 6-module probe importing `std.common.sdn.parser.{parse}` built & ran (`BUILD_RC=0`, stdout `trim_len=3 b0=97 b2=99 sdn_ok=true`, `RUN_RC=0`); `SEED` `text_bytes_inferred_trim_receiver_spec.spl` 3/3 PASS (`RC=0`). Skipped full `test_runner_build` (>90s). Held on `stage=stage2` and `blk_c21fb_textbytes`. |

## Detailed Measurements

### 1. `lambda_made_in_loop_not_freed_natively_2026-12-25` (HELD `verification_pending`)

- **Tip Native (`stage1`) LLVM Build & Hardened High-Iteration Run:**
  - Probe: 2,000,000 rounds of `lc(kb)` (`apb(\x: f(x))`), followed by 500,000 rounds of direct + transitive-borrowing capturing lambdas, followed by 500,000 rounds of nested outer+inner capturing lambdas with branch.
  - Build: `SIMPLE_LIB=$PWD/src SIMPLE_BINARY=$TIP_BIN $TIP_BIN native-build --backend llvm --entry build/wave5h5_probes/p1_loop_lambda.spl -o build/wave5h5_probes/p1_bin` -> `BUILD_RC=0`.
  - Run: `M_PERTURB=165 SIMPLE_MEM_HARDEN=1 SIMPLE_ARRAY_FREE_QUARANTINE=1 /usr/bin/time -f "RSS_KB=%M" ./build/wave5h5_probes/p1_bin`
    - stdout: `sum1=2000000 hwm1=1640 sum2=7499982 hwm2=1764 sum3=1250000 hwm3=1764`
    - stderr: `RSS_KB=1172`
    - `RUN_RC=0`
- **`SEED` Reproducer & Prevention Specs:**
  - `test/01_unit/compiler/mir/native_loop_lambda_m6_release_repro_spec.spl`: `outcome=OK executed=3 passed=3 failed=0` (`RC=0`).
  - `test/01_unit/compiler/mir/native_loop_lambda_m6_release_prevention_spec.spl`: `outcome=OK executed=1 passed=1 failed=0` (`RC=0`).
- **Canonical Dry-Run (`SEED`):** `verdict: verification_pending`, `missing_criteria: crit_stage3a_repro` (`RC=1`). `TIP_BIN` is `stage1` and cannot satisfy `stage=stage3`.

### 2. `native_enum_and_result_with_a_value_never_freed_2026-12-26` (HELD `verification_pending`)

- **Tip Native (`stage1`) LLVM Build & Hardened 500k Loop Probe:**
  - Default mode: `BUILD_DEF_RC=0`, stdout `sum1=124999750000 hwm1=1940 sum2=124999750000 hwm2=2380 sum3=249999500000 hwm3=2384`, `RSS_KB=2000`, `RUN_DEF_RC=0` (under `M_PERTURB=165 SIMPLE_MEM_HARDEN=1 SIMPLE_ARRAY_FREE_QUARANTINE=1`).
  - `SIMPLE_NATIVE_TEXT_RC=3` mode: `BUILD_RC3_RC=0`, stdout `sum1=124999750000 hwm1=1932 sum2=124999750000 hwm2=2400 sum3=249999500000 hwm3=2400`, `RSS_KB=1880`, `RUN_RC3_RC=0` (under `M_PERTURB=165 SIMPLE_MEM_HARDEN=1 SIMPLE_ARRAY_FREE_QUARANTINE=1`).
- **Tip Native (`stage1`) LLVM `test/fixtures/repro/native_kept_memory/forms.spl` (1,000,000 calls x 2 steps):**
  - Default mode (`BUILD_FORMS_DEF_RC=0`):
    - `KEPT_FORM="Result of a record"`: `Result of a record: 0 and 0 bytes per call`, `RSS_KB=1380`, `RC=0` (was 130 bytes/call).
    - `KEPT_FORM="enum with a value"`: `enum with a value: 0 and 0 bytes per call`, `RSS_KB=2200`, `RC=0` (was 64 bytes/call).
  - `SIMPLE_NATIVE_TEXT_RC=3` mode (`BUILD_FORMS_RC3_RC=0`):
    - `KEPT_FORM="Result of a record"`: `Result of a record: 0 and 0 bytes per call`, `RSS_KB=1640`, `RC=0` (was 65 bytes/call).
    - `KEPT_FORM="enum with a value"`: `enum with a value: 0 and 0 bytes per call`, `RSS_KB=2148`, `RC=0` (was 89 bytes/call).
- **`SEED` Reproducer & Prevention Specs:**
  - `test/01_unit/compiler/mir/native_enum_result_m6_release_repro_spec.spl`: `3/3 PASS` (`RC=0`).
  - `test/01_unit/compiler/mir/native_enum_result_m6_release_prevention_spec.spl`: `1/1 PASS` (`RC=0`).
  - `test/01_unit/compiler/mir/native_enum_and_result_with_a_value_never_freed_repro_spec.spl`: `2/2 PASS` (`RC=0`).
  - `test/01_unit/compiler/mir/native_enum_and_result_with_a_value_never_freed_prevention_spec.spl`: `4/4 PASS` (`RC=0`).
- **Canonical Dry-Run (`SEED`):** `verdict: verification_pending`, `missing_criteria: crit_stage3a_forms` (`RC=1`). `TIP_BIN` is `stage1` and cannot satisfy `stage=stage3`.

### 3. `native_mut_parameter_replacement_keeps_old_block_2026-12-25` (HELD `verification_pending`)

- **Tip Native (`stage1`) LLVM Build & Hardened High-Iteration RSS Probe (`M_PERTURB=165 SIMPLE_MEM_HARDEN=1 SIMPLE_ARRAY_FREE_QUARANTINE=1`):**
  - `P3_BUILD_RC=0`
  - Mode 1 (`[i64]`, 800,000 iters): `mode=1_i64_800k ok=true hwm=1860`, `RSS_KB=1372`, `RC=0` (flat vs 93 MB before).
  - Mode 2 (`[f64]`, 200,000 iters): **`mode=2_f64_200k ok=true hwm=25592`, `RSS_KB=25592`, `RC=0`** (**LIVE REGRESSION**: exceeds `16384` KiB budget; was `8476` KiB in Wave 5D-2).
  - Mode 3 (`[text]`, 200,000 iters): `mode=3_text_200k ok=true hwm=1864`, `RSS_KB=1372`, `RC=0`.
  - Mode 4 (`Dict<text, text>`, 200,000 iters): `mode=4_dict_200k ok=true hwm=1880`, `RSS_KB=1372`, `RC=0`.
  - Mode 5 (`Row`, 200,000 iters): `mode=5_row_200k ok=true hwm=1996`, `RSS_KB=1628`, `RC=0`.
  - Mode 6 (`repeat+calls`, 200,000 iters): `mode=6_repeat_calls_200k ok=true hwm=2004`, `RSS_KB=1692`, `RC=0`.
- **Tip Native (`stage1`) LLVM Alias-Safety Probe (`M_PERTURB=165 SIMPLE_MEM_HARDEN=1 SIMPLE_ARRAY_FREE_QUARANTINE=1`):**
  - `P3_ALIAS_BUILD_RC=0`, stdout `alias-safe-ok`, `P3_ALIAS_RUN_RC=0`.
- **`SEED` Specs (LIVE FAILURES):**
  - `test/01_unit/compiler/mir/mut_parameter_replacement_leak_prevention_spec.spl`: `2 total, 1 passed, 1 failed` (`RC=1`); built `mut_param_leak_rss` mode 2 (`[f64]`) measured `ok=true hwm=26420` (> `16384` KiB budget; modes 1/3/4/5/6 were `2256`/`2252`/`2176`/`2404`/`2380` KiB and `mut_param_alias_safety` printed `alias-safe-ok`).
  - `test/01_unit/compiler/mir/mut_parameter_replaced_native_spec.spl`: `3 total, 2 passed, 1 failed` (`RC=1`); `mut_replaced_whole` printed `dict holders: in the function new7,, at the caller a1,` vs expected `x7,y8,` (reflecting Wave 5F-7a `a881deea65` Dict copy semantics).
- **Canonical Dry-Run (`SEED`):** `verdict: needs_triage` (`missing_criteria: triage:applicability`, `RC=1`); also carries `stage3a_self_hosted_rebuild` acceptance criterion.

### 4. `native_plain_match_arm_on_optional_misses_2026-12-26` (HELD `verification_pending`)

- **Tip Native (`stage1`) LLVM Probes (all 7 cases extracted from `test/01_unit/compiler/mir/plain_arm_on_optional_native_spec.spl`):**
  - `FORMS`: `BUILD_RC=0`, `RUN_RC=0`, **14/14 lines match verbatim**, including line 12 `o own full nil | other full nil` (resolving the prior `6b81229f0b` `o nil full nil | nil full nil` failure).
  - `THREE`: `BUILD_RC=0`, `RUN_RC=0`, **15/15 lines match verbatim**.
  - `READS`: `BUILD_RC=0`, `RUN_RC=0`, **5/5 lines match verbatim**.
  - `EMPTY`: `BUILD_RC=0`, `RUN_RC=1`, prints `green` then `PANIC: force unwrap failed: expected Some or Ok` (expected).
  - `NOT_OPTIONAL`: `BUILD_RC=1`, refused in MIR (`B5b Phase 2 not yet implemented: pattern kind Literal(non-IntLit)`), does not print `nil` (expected per spec comment).
  - `VEC` (`src/lib/nogc_async_immut/persistent_vec/rrb_node.spl` + `VEC_MAIN`): `BUILD_RC=0`, `RUN_RC=0`, **5/5 lines match verbatim** (`empty 0 0 -`, `push 2 96 e0 e70 true`, `set changed e71`, `last 32 e95`, `pop 64 e63`).
  - `MAP` (`src/lib/nogc_async_immut/persistent_map/hamt_node.spl` + `MAP_MAIN`): **`BUILD_RC=1` LIVE FAILURE** in typecheck at line 159:28: `optional value of type 'HirTypeKind::Optional(...)' cannot satisfy the non-optional return type 'HirTypeKind::Named(...)' of function 'hamt_set'`.
- **`SEED` Spec:** `test/01_unit/compiler/mir/plain_arm_on_optional_native_spec.spl`: timed out at 120s (`RC=124`).
- **Canonical Dry-Run (`SEED`):** `verdict: needs_triage` (`missing_criteria: triage:applicability`, `RC=1`).

### 5. `change_to_a_temporary_is_lost_without_message_2026-12-26` (HELD `verification_pending`)

- **Tip Native (`stage1`) on `test/fixtures/repro/slice_search_faults/change_a_temporary.spl`:**
  - With `SIMPLE_TYPECHECK_WARN=1`:
    - `TIP_BIN check`: emits **4/4 `SPL-USE-003` warnings** (`push`, `push`, `push`, `add`, with `bind it to a var, or write _ = ...` hint), `RC=0`.
    - `TIP_BIN native-build --backend llvm`: emits **4/4 `SPL-USE-003` warnings**, `BUILD_RC=0`, built binary prints `3 1`, `RUN_RC=0`.
    - `TIP_BIN run`: emits **4/4 `SPL-USE-003` warnings**, then stops at interpreter runtime error `array index must be an integer` at line 12:5 (`v[0..2]`), `RC=1`.
  - Default (without `SIMPLE_TYPECHECK_WARN=1`): 0 `SPL-USE-003` warnings because `hir_typecheck_consumer_v1` is gated behind `SIMPLE_TYPECHECK_WARN=1` or non-Advisory `SIMPLE_TYPECHECK_PROFILE`; `check` `RC=0`, `native-build` `RC=0` (binary prints `3 1`, `RC=0`), `run` `RC=1` (line 12:5).
- **`SEED` Specs:**
  - `test/01_unit/compiler/semantics/temp_mutation_discard_repro_spec.spl`: `2/2 PASS` (`RC=0`).
  - `test/01_unit/compiler/semantics/temp_mutation_discard_prevention_spec.spl`: `6/6 PASS` (`RC=0`).
- **Canonical Dry-Run (`SEED`):** `verdict: refused_wrong_platform` (`missing_criteria: crit_reproducer, crit_prevention, blocker:blk_stage2_temp_mut`, `RC=1`). Held honestly on `blk_stage2_temp_mut` (requires Stage-2 compiler AND language-owner ruling on `f()[0] = 5`).

### 6. `native_build_threads1_specs_vs_fail_closed_pool_2026-12-22` (HELD `verification_pending`)

- **Tip Native (`stage1`) Lightweight Single-File `--threads 1` Probe:**
  - `TIP_BIN native-build --backend llvm --entry build/wave5h5_probes/p6_hello.spl --threads 1 -o build/wave5h5_probes/p6_hello_bin`: `BUILD_RC=0`, stdout `hi`, `RUN_RC=0` (confirming commit `57f8649f445` 1-worker file->obj admission on `stage1`).
- **`SEED` Policy Specs:**
  - `test/01_unit/compiler/driver/native_build_pool_refusal_spec.spl`: `20/20 PASS` (`RC=0`).
  - `test/01_unit/app/cli/file_worker_pool_address_space_spec.spl`: `17/17 PASS` (`RC=0`).
- **Phased HIR Sharding Spec:** `test/02_integration/compiler/driver/native_build_hir_sharding_spec.spl` intentionally skipped (requires `SIMPLE_HIR_SHARDING=1` / `SIMPLE_ALLOW_PHASED_DEBUG_BUILD=1` phased sharding, disallowed in this wave).
- **Canonical Dry-Run (`SEED`):** `verdict: verification_pending` (`missing_criteria: crit_env_set_specs, crit_sharding_byte_identity, crit_windows_specs, crit_windows_release_spec` and 3 active blockers, `RC=1`).

### 7. `native_list_add_needs_core_c_bundle_2026-12-23` (SKIPPED — `open`)

- Verified `doc/08_tracking/bug/db/native_list_add_needs_core_c_bundle_2026-12-23.sdn` has `status = open` (not `verification_pending`). Skipped without edits per instructions.

### 8. `mir_text_bytes_unresolved_inferred_trim_receiver_2026-10-23` (HELD `verification_pending`)

- **Source Check:** Confirmed workaround tag and explicit type annotation retired at `src/lib/common/sdn/parser.spl:33` (`val trimmed = _sdn_strip_leading_comment_lines(source).trim()`, commit `2ebc6176ce` in `de200d5e0b`).
- **Tip Native (`stage1`) Lightweight 6-Module SDN + Trim Probe:**
  - `TIP_BIN native-build --backend llvm --entry build/wave5h5_probes/p8_sdn_trim.spl -o build/wave5h5_probes/p8_bin`: `BUILD_RC=0`, stdout `trim_len=3 b0=97 b2=99 sdn_ok=true`, `RUN_RC=0`.
- **`SEED` Spec:** `test/01_unit/compiler/mir/text_bytes_inferred_trim_receiver_spec.spl`: `3/3 PASS` (`RC=0`).
- **Skipped:** Full native `test_runner_build` skipped (>90s bound).
- **Canonical Dry-Run (`SEED`):** `verdict: refused_missing_evidence` (`missing_criteria: acceptance:none`, `RC=1`); `stage=stage2` selector and `blk_c21fb_textbytes` remain active.
