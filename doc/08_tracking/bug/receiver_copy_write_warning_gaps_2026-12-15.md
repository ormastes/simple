# `W_RECEIVER_COPY_WRITE` gaps

- **Severity:** P3
- **Found:** 2026-12-15, Fable ruling on `immutable_receiver_field_passed_to_me_param_no_diagnostic_2026-12-15`
- **Component:** `src/compiler/20.hir/hir_lowering/_Expressions/expression_core.spl`
  `flag_immutable_receiver_field_to_free_me`
- **Status:** VERIFICATION_PENDING (P3) — Seed specs pass; awaiting post-fix Stage-2 replay of `repro_spec` and `hir_interp_named_enum_positional_match_spec.spl` (Dec-18 Stage-2 hits pre-existing `diagnostic.spl:146` `E-TYPE-BOOL-TEXT`)

The warning covers only a field chain of a plain `fn` method's struct receiver passed as
argument 0 of a free `me` function called by name. Not covered:

1. `mut` parameters: `fu_mut_bump(self.inner, v)` where `fn fu_mut_bump(mut w: FuBox, ...)`.
2. The method-call form of a free `me`: `self.f.take(v)`.
3. Bare `self` passed from a plain `fn` method: 19 sites in `src` (2026-12-15), e.g.
   `src/compiler/70.backend/linker/obj_taker.spl:315-319`,
   `src/compiler/60.mir_opt/mir_opt/collection_opt_patterns.spl:36/55`.
4. Free `me` functions imported through `module_tldr_registration.spl`: the signature rows carry
   no `is_mutable`, so they never enter `free_me_function_symbols`. The surface-import arm
   (`module_import_registration.spl`) has no two-module spec either.

## Resolution 2026-12-19 (Wave C1-B)

- Fixed the pure-Simple HIR interpreter (`src/compiler/70.backend/backend/interpreter_optional.spl` `enum_pattern_binds` and `src/compiler/70.backend/backend/interpreter_control.spl` `eval_match`) so positional `HirPatternPayload.Tuple` matching against `EnumPayloadValue.Struct(named)` binds in declared `HirVariantKind.Struct` field order rather than `Dict.values()` hash-bucket order, and `eval_match` always pops the match-arm scope (`ctx.env.pop_scope()`) before propagating an early `return` or error.
- Rewrote `receiver_copy_write_root_kind` and `receiver_copy_write_is_bare_self_assign` (`src/compiler/20.hir/hir_lowering/receiver_copy_write.spl`) to split `Or`-patterns and use explicit named-field enum destructuring with post-match returns so pre-rebuild Stage-2 interpreters also evaluate cleanly.
- Added `test/01_unit/compiler/backend/hir_interp_named_enum_positional_match_spec.spl` (`3/3 PASS`) alongside `receiver_copy_write_warning_gaps_repro_spec.spl` (`4/4 PASS`) and `receiver_copy_write_warning_gaps_prevention_spec.spl` (`2/2 PASS` on Seed and Stage-2).
