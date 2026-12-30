# VP-Close-1: Wave 2 Native ABI & Unwrap Verification (`2026-12-29`, `linux_aarch64`)

- **Worktree branch:** `work/rel100-vp-close-1-20261229` (base `09befcd46254`, `origin/release/1.0.0`)
- **Host / environment:** `linux_aarch64`
- **Stage-2 Wave 2 LLVM compiler:** `/home/yoon/.cache/carbon-lp1-bin/stage2-wave2/simple`
  - `source_sha`: `2b4502708c73afa6de338847b4506b33246527ee`
  - `artifact_digest` (SHA-256): `6067e68c0068c917dc4c9b1bf20b69a7a813db32ffe7d15f5a7be13a5db7d7f2`
- **Seed interpreter/test runner:** `/home/yoon/.cache/carbon-lp1-bin/simple-seed` (`--mode=interpreter`, `SIMPLE_LIB=src`)
  - `artifact_digest` (SHA-256): `92f8902f26b63f1029818629219b863477dd2adcf08c75e0514db4b0b0b310b5`
- **Native build flags:** `native-build --backend llvm --runtime-owner c --runtime-bundle core-c-bootstrap --mode one-binary --threads 1 --entry <entry> --entry-closure --output <out>`

## Summary

| Bug ID | Sev | Status Change | Wave 2 Native Result | Spec Results (`simple-seed --mode=interpreter`) |
|---|---|---|---|---|
| `native_generic_class_field_raw_word_in_generic_code_2026-12-23` | P1 | `verification_pending -> closed` | PASS (14/14 exact answers) | `generic_class_field_word_repro_spec.spl` (1/1 RC 0), `generic_class_field_word_prevention_spec.spl` (3/3 RC 0) |
| `native_record_in_list_dict_or_print_prints_raw_number_2026-12-26` | P1 | `verification_pending -> closed` | PASS (`<Pt>`, `[<Pt>, <Pt>]`, `{k: <Pt>}`, `<Pt>`, `<object>`; minimal `[<Pt>]`, `<Pt>`) | `print_record_label_prevention_spec.spl` (5/5 RC 0), `optional_interpolation_render_spec.spl` (109/109 RC 0) |
| `native_struct_or_list_bound_from_unwrapped_place_aliases_it_2026-12-24` | P1 | `verification_pending` (kept) | FAIL (`1030200 1040301 1050402 1060503`, expected `1020200 1030301 1040402 1050503`) | `unwrap_place_alias_copy_native_spec.spl` (0/1 FAIL, RC 1) |
| `native_mut_parameter_replacement_lost_2026-12-24` | P1 | `verification_pending` (kept) | FAIL (`struct 9`, `class 1`, `list 9`, `dict 9`, `text 1`, `number 1`, `in place 9`) | N/A (native repro directly confirms `class`/`text`/`number` remain `1`) |

## Detailed Verification

### 1. `native_generic_class_field_raw_word_in_generic_code_2026-12-23` — CLOSED

- **Native repro (`test/fixtures/repro/rel100_value_gaps/generic_class_field_in_generic_code.spl` with driver calling `answer(0..13)`):**
  - `BUILD_RC=0`, `RUN_RC=0`
  - stdout: `0:99 1:5150 2:1505 3:37 4:12 5:57 6:5 7:150 8:10 9:150 10:10 11:10 12:300 13:4611686018427387904`
  - All 14/14 answers match expected values (previously answers 7, 8, 9, 12 were wrong).
- **Specs (`simple-seed --mode=interpreter`):**
  - `test/01_unit/compiler/mir/generic_class_field_word_repro_spec.spl`: `RC=0` (1 example)
  - `test/01_unit/compiler/mir/generic_class_field_word_prevention_spec.spl`: `RC=0` (3 examples)
- **Action:** Cleared `blk_wave2_stage2_rebuild`, recorded passing v2 receipts, transitioned `verification_pending -> closed` (`bug_disposition=fixed`).

### 2. `native_record_in_list_dict_or_print_prints_raw_number_2026-12-26` — CLOSED

- **Native repro (`struct Pt` / `class Box`):**
  - Full repro (`hole_p`, `hole_ps`, `hole_dp`, `print p`, `print Box(n: 7)`): `BUILD_RC=0`, `RUN_RC=0`
  - stdout:
    ```
    hole_p:<Pt>
    hole_ps:[<Pt>, <Pt>]
    hole_dp:{k: <Pt>}
    <Pt>
    <object>
    ```
  - Minimal repro (`print "{ps}"` / `print p`): `BUILD_RC=0`, `RUN_RC=0`, stdout `[<Pt>]\n<Pt>\n`
  - Zero raw pointer numbers emitted in any of the three places.
- **Specs (`simple-seed --mode=interpreter`):**
  - `test/01_unit/compiler/50.mir/print_record_label_prevention_spec.spl`: `RC=0` (5 examples)
  - `test/01_unit/compiler/50.mir/optional_interpolation_render_spec.spl`: `RC=0` (109 examples)
- **Follow-up note:** Full cross-lane `Name(field: value)` value formatting (declaration-order fields and depth limit 32) remains tracked by P2 open bug `interpolation_struct_tuple_dict_print_labels_not_values_2026-12-26` (`doc/08_tracking/bug/db/interpolation_struct_tuple_dict_print_labels_not_values_2026-12-26.sdn`).
- **Action:** Cleared `blk_wave2_stage2_rebuild`, recorded passing v2 receipts, transitioned `verification_pending -> closed` (`bug_disposition=fixed`).

### 3. `native_struct_or_list_bound_from_unwrapped_place_aliases_it_2026-12-24` — KEPT `verification_pending`

- **Native repro (`answer(0..3)` mutating `var s = h.s!` and `var ys = h.xs!`):**
  - `BUILD_RC=0`, `RUN_RC=0`
  - stdout: `1030200 1040301 1050402 1060503` (expected `1020200 1030301 1040402 1050503`).
- **Spec (`simple-seed --mode=interpreter`):**
  - `test/01_unit/compiler/mir/unwrap_place_alias_copy_native_spec.spl`: `RC=1` (`1 example, 1 failure`: `expected 1030200 1040301 1050402 1060503 to equal 1020200 1030301 1040402 1050503`).
- **Confirmed code state:** `src/compiler/50.mir/mir_lowering_stmts.spl:1650-1657` still defines `init_is_postfix_unwrap` and skips `maybe_copy_struct_value` when `let_init.kind` is `HirExprKind.Unwrap(_)`.
- **Action:** Recorded honest failure log and kept `verification_pending`.

### 4. `native_mut_parameter_replacement_lost_2026-12-24` — KEPT `verification_pending`

- **Native repro (`test/fixtures/repro/rel100_c21f/native_mut_parameter_replaced.spl`):**
  - `BUILD_RC=0`, `RUN_RC=0`
  - stdout:
    ```
    struct 9
    class 1
    list 9
    dict 9
    text 1
    number 1
    in place 9
    ```
  - Expected `9` in every line; `class`, `text`, and `number` remain `1` (matching Decision 44 step A).
- **Action:** Recorded honest failure log and kept `verification_pending`.
