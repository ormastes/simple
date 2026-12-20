# TODO — staged migration: reject Option patterns on non-Option scrutinees

- **Date:** 2026-09-27
- **Status:** OPEN
- **Area:** type checking (seed `hir/lower/option_pattern_shape_diag.rs` + pure-Simple type checker)
- **Plan:** `doc/03_plan/compiler/type_system/option_pattern_non_option_scrutinee_migration_2026-09-27.md`
- **Bug:** `doc/08_tracking/bug/option_pattern_accepted_on_non_option_scrutinee_2026-07-27.md`
- **Acceptance spec:** `test/01_unit/compiler/interpreter/option_on_non_option_scrutinee_class_spec.spl`
  (`@tag:in-development` until stage 3)

## Steps
1. Stage 0: measure the real offender set with `SIMPLE_DIAG_OPTION_PATTERN_SHAPE=1`
   across the full build and test tree (the ~2,746 figure counts all Option-shaped
   sites, not offenders).
2. Stage 1: freeze a baseline and add a ratchet gate so new code errors, with
   stale-entry detection and registration in `must_check_gates.sdn`. Mirror the
   check in the pure-Simple type checker.
3. Stage 2: convert existing sites in per-layer batches, shrinking the baseline
   in each PR.
4. Stage 3: make the check a hard error everywhere, then remove the spec's
   `@tag:in-development`.

## Progress & Observed Census (2026-12-09, W7-4 `30.types` / `35.semantics`)
- **Option (`Some`/`None`/`nil`) enforcement already default-on:**
  - Seed HIR (`src/compiler_rust/compiler/src/hir/lower/option_pattern_shape_diag.rs`) and seed interpreter (`check_interpreter_option_shapes`) reject `Some`/`None`/`nil` on non-Option scrutinees with `error[SPL-PAT-001]`.
  - Pure-Simple HIR lowering (`src/compiler/20.hir/exhaustiveness/value_match_coverage.spl`) rejects scalar `case None` / `case nil` by default (`W-MATCH-NONE-SCALAR`), and pure-Simple HM inference (`30.types/type_infer/inference_control.spl`, `inference_expr_calls.spl`) + driver escalation (`80.driver/hir_typecheck_consumer_v1.spl`) enforce `SPL-PAT-001` and Option method receiver checks.
  - `test/01_unit/compiler/interpreter/option_on_non_option_scrutinee_class_spec.spl` passes 4/4 (currently retains `@tag:in-development` comment until full Stage-3 native/Result closure).
- **W7-4 pure-Simple HM fixes (`src/compiler/30.types/type_infer_types.spl`, `src/compiler/30.types/type_infer/inference_control.spl`):**
  1. Registered `module.enums` variant inventories (`declared_enums_known`, `declared_enum_variants`) so `infer_option_pattern_with_owner` rejects unqualified `Some`/`None` on declared non-Option enums lacking those variants (e.g. `enum Color: Red, Green`) and rejects explicit `Option.Some`/`Option.None` on any non-Option enum even if that enum defines its own `Some`/`None`.
  2. Added `Array` and `Or` pattern recursion in `infer_pattern` so nested `[Some(x)]` on `[i64]` and `1 | Some(_)` on `i64` are caught by `SPL-PAT-001`.
  3. Added `infer_result_pattern` / `infer_result_pattern_strict`: always binds `Ok(v)`/`Err(e)` payload types on `Result<T, E>` (fixing `undefined: v` in `HmInferContext`), and enforces `SPL-PAT-001` against non-Result scrutinees when `SIMPLE_DIAG_OPTION_PATTERN_SHAPE` is `error` or `2`.
  4. Updated `test/01_unit/compiler/type_infer/option_while_val_and_receiver_regression_spec.spl` for upstream `W-MATCH-NONE-SCALAR` default error and `.is_some()` narrowing, and added `test/01_unit/compiler/type_infer/option_result_pattern_enum_migration_spec.spl`.
- **Static grep census (owned `src/**/*.spl`, excluding `src/compiler_rust/**` and `*/vendor/*`):**
  - Whole `src/`: `case Some(` = 4,046, `if val Some(` = 1,659, `while val Some(` = 10, `case None` = 3,783, `case Ok(` = 8,463, `case Err(` = 8,403.
  - `src/compiler/30.types/**` + `src/compiler/35.semantics/**`: `case Some(` = 186, `if val Some(` = 10, `while val Some(` = 1, `case None` = 191, `case Ok(` = 176, `case Err(` = 226 (0 `index_of`/`last_index_of` into `Some`/`unwrap_or` offender sites inside `30.types` or `35.semantics`).
- **Remaining external work (outside `30.types`/`35.semantics` file ownership):**
  - `src/os/tools/net/wget_tool.spl:31,41,54,68` still destructures `index_of` / `last_index_of` `i64` results with `if val Some(...) = ...` (4 sites).
  - `src/compiler/90.tools/leak_finder/discovery.spl:16,20` and `src/app/leak_finder/discovery.spl:16,20` call `.last().unwrap_or(path)` (4 sites).
  - `test/01_unit/compiler/lint/frontend_diag/option_nil_pattern_non_option_scrutinee_spec.spl` (example 2) expects `E-TYPE-NIL-COMPARE` on `case nil:` over `i64`, which `20.hir` now intercepts first as `W-MATCH-NONE-SCALAR`.
  - Stage-0 `SIMPLE_DIAG_OPTION_PATTERN_SHAPE=1` full-tree build census for `Ok`/`Err` Result promotion and removing `@tag:in-development` on `option_on_non_option_scrutinee_class_spec.spl`.
