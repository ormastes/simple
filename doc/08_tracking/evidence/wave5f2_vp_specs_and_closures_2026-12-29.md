# Wave 5F-2 Verification Evidence: VP Missing Specs, Fixes, and Closures (2026-12-29)

- **Branch:** `work/fix-vp-missing-specs-wave5f2-20261229`
- **Base commit:** `414bab6fd07ab0d10c039f1ca1e0dda1b56c310b`
- **Host:** `Linux amd-amd-128gb 7.0.0-56-generic #56-Ubuntu SMP PREEMPT_DYNAMIC x86_64 GNU/Linux` (`linux_x86_64`)
- **Resource cap:** every command executed sequentially under `systemd-run --user --scope -p MemoryMax=5G --`

## Binaries Verified

| Label | Path | SHA-256 | Version / Notes |
|---|---|---|---|
| Fresh Seed | `/home/yoon/.gemini/antigravity-cli/brain/23ebe0f2-f747-49f1-b586-954ad47829fe/scratch/fresh-seed-bin/simple` | `bb5668539aaa64c751060858f82138a55f6cb5c2dfca253e6be86461ea6ed395` | `Simple Language v1.0.0-rc.1`, `build-commit: 7ceca7d5543f57c0c3ddada936494fdb983cd3fe` |
| Admitted Stage-2 `rc.86` | `/home/yoon/.gemini/antigravity-cli/brain/23ebe0f2-f747-49f1-b586-954ad47829fe/scratch/rc-compiler/unpacked/simple-bootstrap-1.0.0-rc.86-linux-x86_64/bin/simple-runtime` | `0314897dd5bc847f11696cc7af0ca54b3c6daad219ca74337dae3b35b9f06930` | `Simple v1.0.0-rc.1` (slim-core `PHASE=1`, `BUILD_VARIANT=release`, built 2026-12-26 11:04 KST) |

## Spec Changes Made in Wave 5F-2

1. Modified `test/01_unit/compiler/hir/field_index_erased_receiver_spec.spl`: changed nested `native-build` flag `--threads 1` to `--threads 2` so the spec satisfies `native_build_main.spl`'s `file_worker_pool_refusal_v1` admission contract.
2. Added `test/01_unit/compiler/50.mir/exists_on_plain_number_three_repro_spec.spl`: reproducer spec for `exists_check_on_plain_number_is_false_for_three_2026-12-25` (direct scalar checks including `3`, optional/text preservation, self-hosted interpreter execution of `test/fixtures/repro/rel100_c21f/exists_on_plain_value.spl`, and native LLVM compile+run via `native_program_output`).
3. Added `test/01_unit/compiler/hir/float_list_literal_hir_prevention_spec.spl`: prevention spec for `interp_integer_beside_float_in_list_stays_integer_2026-12-24` inspecting lowered HIR `HirExprKind.ArrayLit` element tags (`f64_lit`, `f32_lit`, `cast_f64`, nested lists, `nil`, pure-int/int+text unchanged) and self-hosted interpreter output.
4. Added `test/01_unit/compiler/backend/interpreter_omitted_optional_field_prevention_spec.spl`: prevention spec for `interp_omitted_optional_field_missing_2026-12-26` covering all-optional zero-arg structs, mixed omitted/supplied orders, explicit defaults vs implicit `None` on classes, nested structs, post-construction mutation, and continued rejection of omitted required fields.
5. Added `test/01_unit/compiler/hir/module_init_order_unmatched_import_prevention_spec.spl`: prevention spec for `interp_statement_order_without_surfaces_silent_2026-12-23` covering all 5 short-path `use` forms, nested compiler layer candidates (`shb`, `interpreter`, `linker` owners), no false blame on unrelated leaf-name modules, `val`-only providers, canonical/untiered stdlib imports, and live interpreter error/success behavior.
6. Added `test/01_unit/compiler/type_infer/statement_if_heterogeneous_branches_prevention_spec.spl`: prevention spec for `statement_if_branches_with_text_and_bool_refused_2026-12-26` covering heterogeneous statement `if`/`elif`/`else` chains across `Advisory` and `Deny` severities, expression-position refusal (`E-TYPE-BOOL-TEXT`), and native LLVM execution via `native_program_output`.

## Summary of Bug Dispositions

| Bug ID | Decision | Reason |
|---|---|---|
| `hir_unit_specs_hang_over_300s_2026-11-06` | **CLOSED** | All 3 acceptance criteria pass: `bitfield_bare_width_spec` 4/4 on Stage-2 `rc.86` + seed; `module_surface_semantic_projection_spec` 16/16 on seed (`one_eligible`); `field_index_erased_receiver_spec` 1/1 PASS on Stage-2 `rc.86` (`SIMPLE_BIN=$RC86`, 60s) and seed (`SIMPLE_BIN=$RC86`, 7s) after `--threads 2` fix. |
| `exists_check_on_plain_number_is_false_for_three_2026-12-25` | **CLOSED** | Distinct reproducer (`exists_on_plain_number_three_repro_spec.spl`, 4/4 PASS incl. native LLVM x86_64) and prevention (`exists_on_plain_scalar_prevention_spec.spl`, 4/4 PASS) specs pass; W16 Phase-3 native LLVM receipt (`4dc73a35...`) already PASS (`build_rc=0, run_rc=0`); pre-fix `rc.86` native-build confirms reproducer discriminates (`i64 3: false not true`, `RUN_EXIT=1`). W-OPT-COND remains tracked separately in `bare_optional_condition_differs_between_lanes_2026-12-25`. |
| `interp_integer_beside_float_in_list_stays_integer_2026-12-24` | **CLOSED** | Fix (`float_list_literal_v1.spl`) is present in Stage-2 `rc.86`; Stage-2 `rc.86 run` directly prints `2.5 1.0` and `2.0 3.0 4.0` (exit 0, 3s); reproducer (`float_list_literal_spec.spl`, 11/11 PASS incl. native LLVM) and new HIR prevention (`float_list_literal_hir_prevention_spec.spl`, 6/6 PASS) both pass; classification upgraded to `reviewed`. |
| `statement_if_branches_with_text_and_bool_refused_2026-12-26` | **CLOSED** | Distinct reproducer (`statement_branches_not_joined_spec.spl`, 19/19 PASS) and new prevention (`statement_if_heterogeneous_branches_prevention_spec.spl`, 6/6 PASS incl. native LLVM x86_64) both pass; W16 Phase-3 native LLVM receipt (`4dc73a35...`) already PASS (`BUILD_RC=0, EXEC_RC=0, stdout STMT_IF_OK`); pre-fix `rc.86` native-build confirms defect before `af3e1a26ed1` (`E-TYPE-BOOL-TEXT: 0:0`, `BUILD_EXIT=1`). |
| `interp_omitted_optional_field_missing_2026-12-26` | **HELD (`verification_pending`)** | Both specs pass on fresh seed (`6/6` reproducer + `6/6` new prevention), but Stage-2 `rc.86` predates the 2026-12-26 `interpreter_places.spl` fix and reproduces `Interpret error: no such field: v` (`EXIT=1`, 2s). Requires Stage-3a self-hosted binary containing the fix. |
| `interp_statement_order_without_surfaces_silent_2026-12-23` | **HELD (`verification_pending`)** | Both specs pass on fresh seed (`17/17` reproducer + `6/6` new prevention), and Stage-2 `rc.86` source contains `3a2c1ef091a` (`diamond_main.spl` PASS exit 0 in 3s). However, `blk_r2b_stage2` requires `<stage2> run` of the full compiler-importing spec, and `rc.86 run` on the 544-module closure hit the 240s timeout at 111/544 HIR modules under `MemoryMax=5G` (`EXIT=124`). Held honestly pending Stage-3a / cached spec execution. |

## Detailed Execution Receipts

### 1. Fresh Seed Spec Runs (Sequential, `MemoryMax=5G`)

Command template:
```sh
systemd-run --user --scope -p MemoryMax=5G -- \
  /home/yoon/.gemini/antigravity-cli/brain/23ebe0f2-f747-49f1-b586-954ad47829fe/scratch/fresh-seed-bin/simple \
  test <spec> --timeout 300
```

| Spec | Exit | Elapsed | Verdict |
|---|---:|---:|---|
| `test/01_unit/compiler/parser/bitfield_bare_width_spec.spl` | `0` | `2s` | `outcome=OK declared>=4 executed=4 passed=4 failed=0` |
| `test/01_unit/compiler/hir/module_surface_semantic_projection_spec.spl` | `0` | `11s` | `outcome=OK declared>=16 executed=16 passed=16 failed=0` |
| `test/01_unit/compiler/hir/field_index_erased_receiver_spec.spl` (`SIMPLE_BIN=$RC86`) | `0` | `7s` | `outcome=OK declared>=1 executed=1 passed=1 failed=0` |
| `test/01_unit/compiler/50.mir/exists_on_plain_number_three_repro_spec.spl` | `0` | `18s` | `outcome=OK declared>=3 executed=4 passed=4 failed=0` (incl. native LLVM `WRONG=0`) |
| `test/01_unit/compiler/50.mir/exists_on_plain_scalar_prevention_spec.spl` | `0` | `19s` | `outcome=OK declared>=4 executed=4 passed=4 failed=0` |
| `test/01_unit/compiler/mir/float_list_literal_spec.spl` | `0` | `62s` | `outcome=OK declared>=1 executed=11 passed=11 failed=0` (incl. native LLVM) |
| `test/01_unit/compiler/hir/float_list_literal_hir_prevention_spec.spl` | `0` | `6s` | `outcome=OK declared>=6 executed=6 passed=6 failed=0` |
| `test/01_unit/compiler/backend/interpreter_omitted_optional_field_spec.spl` | `0` | `5s` | `outcome=OK declared>=6 executed=6 passed=6 failed=0` |
| `test/01_unit/compiler/backend/interpreter_omitted_optional_field_prevention_spec.spl` | `0` | `6s` | `outcome=OK declared>=6 executed=6 passed=6 failed=0` |
| `test/01_unit/compiler/backend/imported_module_statements_run_spec.spl` | `0` | `46s` | `outcome=OK declared>=17 executed=17 passed=17 failed=0` |
| `test/01_unit/compiler/hir/module_init_order_unmatched_import_prevention_spec.spl` | `0` | `6s` | `outcome=OK declared>=6 executed=6 passed=6 failed=0` |
| `test/01_unit/compiler/type_infer/statement_branches_not_joined_spec.spl` | `0` | `9s` | `outcome=OK declared>=19 executed=19 passed=19 failed=0` |
| `test/01_unit/compiler/type_infer/statement_if_heterogeneous_branches_prevention_spec.spl` | `0` | `24s` | `outcome=OK declared>=5 executed=6 passed=6 failed=0` (incl. native LLVM `T:B:I:U:`) |

### 2. Admitted Stage-2 `rc.86` Runs (Sequential, `MemoryMax=5G`)

Note: `rc.86` `simple-runtime` is a slim-core Phase-1/Stage-2 binary where `simple test` returns `CORE-E-OPTIONAL-TOOL` (exit 2); specs and fixtures execute via `simple-runtime run <path>` and native compilation via `SIMPLE_BOOTSTRAP=1 simple-runtime native-build ... --threads 2`.

1. **`bitfield_bare_width_spec.spl` (`rc.86 run`)**:
   - Command: `systemd-run --user --scope -p MemoryMax=5G -- timeout 300 "$RC86" run test/01_unit/compiler/parser/bitfield_bare_width_spec.spl`
   - Exit: `0`, Elapsed: `179s`
   - Output: `SPEC FILE VERDICT: test/01_unit/compiler/parser/bitfield_bare_width_spec.spl outcome=OK declared>=4 executed=4 passed=4 failed=0`
2. **`field_index_erased_receiver_spec.spl` (`rc.86 run` with `SIMPLE_BIN=$RC86`)**:
   - Command: `systemd-run --user --scope -p MemoryMax=5G -- env SIMPLE_BIN="$RC86" "$RC86" run test/01_unit/compiler/hir/field_index_erased_receiver_spec.spl`
   - Exit: `0`, Elapsed: `60s`
   - Output: `SPEC FILE VERDICT: test/01_unit/compiler/hir/field_index_erased_receiver_spec.spl outcome=OK declared>=1 executed=1 passed=1 failed=0`
3. **`module_surface_semantic_projection_spec.spl` (`rc.86 run`)**:
   - Command: `systemd-run --user --scope -p MemoryMax=5G -- timeout 300 "$RC86" run test/01_unit/compiler/hir/module_surface_semantic_projection_spec.spl`
   - Exit: `124` (timeout at `300s` during uncached HIR lowering of transitive compiler closure).
4. **Float list literal direct Stage-2 `rc.86` probe (`probe_float_list.spl`)**:
   - Fix confirmed in `rc.86` source (`src/compiler/20.hir/hir_lowering/float_list_literal_v1.spl:62`).
   - Command: `systemd-run --user --scope -p MemoryMax=5G -- timeout 120 "$RC86" run "$TMP/probe_float_list.spl"`
   - Exit: `0`, Elapsed: `3s`
   - Stdout:
     ```text
     2.5 1.0
     2.0 3.0 4.0
     ```
5. **Omitted optional field Stage-2 `rc.86` probe (`probe_omit_opt.spl`)**:
   - Confirmed `rc.86` `src/compiler/70.backend/backend/interpreter_places.spl:935-955` predates the 2026-12-26 omitted-optional-field fix.
   - Command: `systemd-run --user --scope -p MemoryMax=5G -- timeout 120 "$RC86" run "$TMP/probe_omit_opt.spl"`
   - Exit: `1`, Elapsed: `2s`
   - Stderr/Stdout: `Runtime error ... Interpret error ...: no such field: v`
6. **Exists check on plain `3` Stage-2 `rc.86` baseline probes (`exists_on_plain_value.spl`)**:
   - Confirmed `rc.86` `src/compiler/50.mir/_MirLoweringExpr/expr_dispatch.spl:13175` predates `565cc5f7c9` (`return base_local` without `const bool true`).
   - Interpreter: `systemd-run --user --scope -p MemoryMax=5G -- timeout 120 "$RC86" run test/fixtures/repro/rel100_c21f/exists_on_plain_value.spl` -> `EXIT=0`, `ELAPSED=3s` (empty stdout).
   - Native LLVM (`rc.86` pre-fix baseline): `systemd-run --user --scope -p MemoryMax=5G -- timeout 180 env SIMPLE_BOOTSTRAP=1 "$RC86" native-build --backend llvm --source "$PDIR/exists3" --entry "$PDIR/exists3/main.spl" --entry-closure --threads 2 -o "$PDIR/exists3.bin"` -> `BUILD_EXIT=0` (10s), running `$PDIR/exists3.bin` prints `i64 3: false not true` (`RUN_EXIT=1`), confirming the pre-fix defect that W16 Phase-3 (`4dc73a35...`) and the HEAD tree (`exists_on_plain_number_three_repro_spec.spl`) fixed.
7. **Statement `if`/`else` text+bool Stage-2 `rc.86` baseline probe (`stmt_if/main.spl`)**:
   - Confirmed `rc.86` `src/compiler/30.types/type_infer/inference_control.spl` predates `af3e1a26ed1`.
   - Native LLVM (`rc.86` pre-fix baseline): `systemd-run --user --scope -p MemoryMax=5G -- timeout 180 env SIMPLE_BOOTSTRAP=1 "$RC86" native-build --backend llvm --source "$PDIR/stmt_if" --entry "$PDIR/stmt_if/main.spl" --entry-closure --threads 2 -o "$PDIR/stmt_if.bin"` -> `BUILD_EXIT=1` (9s), `E-TYPE-BOOL-TEXT: 0:0: type mismatch: expected text, found bool ... in fn comb`, confirming the pre-fix defect that W16 Phase-3 (`4dc73a35...`) and the HEAD tree (`statement_if_heterogeneous_branches_prevention_spec.spl`) fixed.
8. **Module initialization order Stage-2 `rc.86` probes**:
   - Confirmed `rc.86` `src/compiler/20.hir/module_initialization_order.spl:504-517` contains `3a2c1ef091a` (`unmatched_import_keys` + `module_numbered_compiler_candidates_v1`).
   - `diamond_main.spl`: `systemd-run --user --scope -p MemoryMax=5G -- timeout 120 "$RC86" run test/fixtures/compiler/import_init_order/diamond_main.spl` -> `EXIT=0`, `ELAPSED=3s`, stdout `leaf_c first;leaf_c checked;leaf_c last;leaf_d first;leaf_d checked;leaf_d last;mid_b first;mid_b checked;mid_b last;mid_a first;mid_a checked;mid_a last;entry of mid_b and mid_a;main;`.
   - Full spec (`module_init_order_unmatched_import_prevention_spec.spl`, 544 transitive modules): `systemd-run --user --scope -p MemoryMax=5G -- timeout 240 "$RC86" run test/01_unit/compiler/hir/module_init_order_unmatched_import_prevention_spec.spl` -> `EXIT=124` (timeout at `240s` after lowering `111/544` modules in uncached HIR under `MemoryMax=5G`).
