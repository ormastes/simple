# Option Flow-Sensitive Narrowing Requirements

**Category:** Language / type system  |  **Status:** Implemented (verification-pending, 2026-12-05)

Design: `doc/05_design/language/type_system/flow_sensitive_narrowing_design.md`
Bug: `doc/08_tracking/bug/option_narrow_trait_field_assign_empty_owner_2026-11-29.md`

## REQ-OPTION-NARROW-001 — Option probe guards narrow an immutable local

An immutable (`val`) local of type `T?` is narrowed to `T` by the same
presence guards as `x != nil` / `x == nil`, including the Option probe
methods `x.is_none()` and `x.is_some()` (on a `Var` or lowered `NamedVar`
receiver):

- `if x.is_some():` narrows `x` to `T` in the then-branch;
- `if x.is_none(): return` (or any branch that definitely terminates)
  narrows `x` to `T` for the rest of the enclosing block;
- the `else` branch and `not x.is_none()` see the negated fact;
- a `var` local is never narrowed (reassignment makes it unsound).

Implementation: `src/compiler/35.semantics/narrowing.spl`
(`_analyze_option_probe_call`), consumed by `HmInferContext.lookup_with_narrowing`.

Specs: `test/01_unit/compiler/semantics/narrowing_spec.spl`,
`test/02_integration/compiler/option_narrow_probe_pipeline_spec.spl`,
`test/03_system/acceptance/option_narrow_is_none_guard_spec.spl`.

## REQ-OPTION-NARROW-002 — Unguarded `T?` to `T` assignment is a mandatory error

Assigning an immutable `T?` local that no guard has narrowed to a slot of a
non-optional named or trait-object type is rejected statically with
`E-OPTION-UNGUARDED-ASSIGN`, at every `SIMPLE_TYPECHECK_PROFILE` (the class
is mandatory, like the Option method/pattern shape errors). The diagnostic
must not fire when the value is guarded (`!= nil`, `.?`, `.is_none()` early
return, `if val`, `match`) or when the local is `var` (out of scope for
narrowing; follow-up in todo 907).

Implementation: `src/compiler/30.types/type_infer/inference_control.spl`
(`check_unguarded_option_assign`),
`src/compiler/80.driver/hir_typecheck_consumer_v1.spl`
(`option_shape_severity_verdict_v1`).

Specs: `test/01_unit/compiler/semantics/narrowing_spec.spl`,
`test/02_integration/compiler/option_narrow_probe_pipeline_spec.spl`.
