# Wave 5F-15b Evidence: List Element Addition Default Bundle and Untyped Module/Script Var Lambdas

- **Date**: 2026-12-29
- **Wave**: Wave 5F-15b
- **Base SHA (`HEAD^`)**: `cd57d751b6ffb79041386e8b1f06451fa12c886f` (`origin/release/1.0.0`)
- **Host**: `linux_x86_64`
- **Fresh Seed Binary SHA-256**: `bb5668539aaa64c751060858f82138a55f6cb5c2dfca253e6be86461ea6ed395`
- **Carbon Lib Version Check**: `version_bump_required: 0` (body-only edits inside existing `impl` blocks)
- **Status**: Both P2 bugs moved `open -> verification_pending` with `blk_stage2_tip_rebuild_*` blockers, ready for closure once a Stage-2 self-hosted compiler is rebuilt from tip (`bootstrap-from-scratch.sh --stop-after-stage2`).

## Bug 1: `native_list_add_needs_core_c_bundle_2026-12-23`

### Root Cause
In `src/compiler/50.mir/_MirLoweringExpr/expr_binary_ops_v1.spl` (lines 1179-1182), `tagged_any_add` refused to lower `d[0] + 1` on a `list` unless `SIMPLE_NATIVE_RUNTIME_BUNDLE` explicitly named `core-c-bootstrap` / `core_c_bootstrap` / `core-c` / `core_c`, emitting `error_fatal("tagged Any addition requires the admitted core-c-bootstrap runtime owner", ...)`. Meanwhile, `rt_tagged_add` is defined in all native runtime backends (`runtime_native.c`, `simple_core/core_string.spl`, Rust `collections.rs`, `freestanding_runtime.c`), `expr_runtime_decode_v1.spl` already emits `rt_tagged_add` without any bundle env guard, and `-`, `*`, and `<` on `list` elements had no such refusal.

### Fix (body-only, `version_bump_required: 0`)
Removed the 4-line `SIMPLE_NATIVE_RUNTIME_BUNDLE` env refusal check in `src/compiler/50.mir/_MirLoweringExpr/expr_binary_ops_v1.spl` inside the `if tagged_any_add:` branch so tagged `Any` addition lowers directly to `rt_tagged_add` under default, empty, and ordinary runtime bundles.

### Verification
- `test/01_unit/compiler/mir/list_add_default_bundle_native_spec.spl`: **2/2 PASS** (real LLVM AOT + C runtime via `native_program_output` with `SIMPLE_NATIVE_RUNTIME_BUNDLE` set to `""` and `"simple-core"`, verifying `d[0] + 1 -> 42`, `d[0] + 1.5 -> 3.5`, `d[0] + "!" -> "hi!"`, `1 + d[0] -> 11`, `d[0] + d[1] -> 42`, and consistency with `-`, `*`, `<`).
- `test/01_unit/compiler/mir/array_element_native_reads_spec.spl`: **13/13 PASS**.
- `test/01_unit/compiler/mir/list_element_native_reads_spec.spl`: **6/8 PASS** (`list_elements`, `list_numbers`, `list_more`, `list_closures`, `list_copies`, `list_match_kinds` PASS; the 2 failures in `list_objects` and `list_joins` are pre-existing Decision 50 `E-FIELD-UNKNOWN-RECEIVER` refusals on untyped `val k = d[0]; k.n`, unrelated to `tagged_any_add`).

## Bug 2: `native_untyped_module_var_lambda_refused_2026-12-25`

### Root Cause
Two gaps in `src/compiler/20.hir/hir_lowering/lambda_variable_signature.spl`:
1. In `settle_lambda_variables_v1`: top-level script `var H = \n: n + 1` is both a module variable (`self.module_const_spans.contains_key(target)`) and replayed inside synthetic `main`. Per-function `settle_lambda_variables_v1(main)` observed both writes and 0 local reads (reads lived in `fn go()`) and immediately emitted `[E-HIR-LAMBDA-VARIABLE-001]` before `settle_module_lambda_variables_v1` scanned all functions in the module.
2. In `settle_module_lambda_variables_v1`: unreassigned mutable module variables like `var UP = \s: s + "v"` were placed in `unreassigned` rather than `pending`, so `settle_passed_lambdas_v1(scan, pending)` and `settle_filled_lambdas_v1(scan, pending, ...)` skipped them and left `UP` untyped.

### Fix (body-only, `version_bump_required: 0`)
In `src/compiler/20.hir/hir_lowering/lambda_variable_signature.spl`:
1. In `settle_lambda_variables_v1`, deferred unresolved module variables to `settle_module_lambda_variables_v1` by guarding the `pending` error-reporting call with `if not self.module_const_spans.contains_key(target):` and setting `report = not defer_to_module` on `scan.joined` for mutable module variables.
2. In `settle_module_lambda_variables_v1`, built `want_targets` combining `pending` and `unreassigned` and passed `want_targets` to `settle_passed_lambdas_v1` and `settle_filled_lambdas_v1`, while keeping `pending` on `report = true` and checking `unreassigned` targets for type/arity contradictions across `scan.wanted` and `scan.calls` so conflicting uses fail closed with `[E-HIR-LAMBDA-VARIABLE-001]`.

### Verification
- `test/01_unit/compiler/mir/untyped_module_var_lambda_script_spec.spl`: **3/3 PASS** (real LLVM AOT + C runtime via `native_program_output` covering reassigned int/text/f64 script vars read in helper functions, unreassigned text/f64 module vars passed to typed parameters, and fail-closed `[E-HIR-LAMBDA-VARIABLE-001]` refusal on conflicting types, arity mismatch, uncalled reassigned script vars, and conflicting uses of an unreassigned module var).
- `test/01_unit/compiler/mir/untyped_lambda_place_type_native_spec.spl`: **15/15 PASS** (updated pinned refusal assertions `mlam_vartext -> "xv\n"` and `mlam_script_int -> "5\n20\n"`).
- `test/01_unit/compiler/50.mir/module_var_lambda_initializer_assign_spec.spl`: **5/5 PASS**.
- `test/01_unit/compiler/mir/reassigned_lambda_variable_native_spec.spl`: **13/13 PASS**.

## Gate Results
- `sh scripts/build/build-carbon-libs.shs --check-versions --base origin/release/1.0.0`: PASS (`version_bump_required: 0`)
- `sh scripts/check/check-sdn-crc32-sealed.shs --range origin/release/1.0.0..HEAD`: PASS
- `sh scripts/check/check-sdn-row-shape.shs --rev HEAD doc/08_tracking/bug/db/native_list_add_needs_core_c_bundle_2026-12-23.sdn doc/08_tracking/bug/db/native_untyped_module_var_lambda_refused_2026-12-25.sdn`: PASS
- `sh scripts/check/check-bug-close-evidence.shs origin/release/1.0.0..HEAD`: PASS
- `sh scripts/check/check-spec-vacuity.shs test/01_unit/compiler/mir/list_add_default_bundle_native_spec.spl test/01_unit/compiler/mir/untyped_module_var_lambda_script_spec.spl test/01_unit/compiler/mir/untyped_lambda_place_type_native_spec.spl`: PASS
