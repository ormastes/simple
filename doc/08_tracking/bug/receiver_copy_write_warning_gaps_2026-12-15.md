# `W_RECEIVER_COPY_WRITE` gaps

- **Severity:** P3
- **Found:** 2026-12-15, Fable ruling on `immutable_receiver_field_passed_to_me_param_no_diagnostic_2026-12-15`
- **Component:** `src/compiler/20.hir/hir_lowering/_Expressions/expression_core.spl`
  `flag_immutable_receiver_field_to_free_me`
- **Status:** fix-implemented-verification-pending (`CODE_SHA 91898e91aa13145476bd5e50ffc8d7a1af7d5b94`; all 4 gaps implemented and unit-verified on `rc.71`, full compiler-scope `HirLowering` spec awaits rebuilt Stage-2/4 CLI)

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
