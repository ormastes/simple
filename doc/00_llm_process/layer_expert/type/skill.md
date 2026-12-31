# type Layer Expert

## Role

Maintain process knowledge for the `type` layer: owned source, architecture links, expected tests, and boundary rules. Use this skill when a task changes `src/type` or depends on its public behavior.

## Pipeline Links

- [research](../skill_command/skills/pipe/research/skill.md)
- [design](../skill_command/skills/pipe/design/skill.md)
- [impl](../skill_command/skills/pipe/impl/skill.md)
- [verify](../skill_command/skills/pipe/verify/skill.md)
- [release](../skill_command/skills/pipe/release/skill.md)

## Layer Links

- [Source](../../../src/type/)
- [Architecture index](../../04_architecture/README.md)
- [Architecture modules](../../04_architecture/architecture_modules.md)
- [Design docs](../../05_design/)
- [Specs](../../06_spec/)

## Handoff Notes

- **E-OPTION-ARG (2026-12-08).** An unguarded `T?` call argument to a plain
  `T` parameter is classified in `src/compiler/30.types/type_infer/inference_expr_calls.spl`.
  It is warning-level under Advisory and an error under Deny
  (`src/compiler/80.driver/hir_typecheck_consumer_v1.spl`). Method-call
  arguments are not checked. Spec:
  `test/01_unit/compiler/type_infer/option_arg_into_plain_param_receipt_spec.spl`.
  Promotion to a hard error waits on a cross-module census; see
  `doc/08_tracking/bug/seed_interp_glob_evicts_selective_import_and_option_arg_unchecked_2026-12-08.md`.
- **Narrowing traps** (`src/compiler/35.semantics/narrowing.spl`). HIR spells
  a named local as `NamedVar`; `x.?`, `is_some()` and `is_none()` accept it.
  `x == nil` / `x != nil` must NOT narrow it: `None == nil` is false in
  compiled Simple, so a nil comparison is no presence guard (never widen nil). `negate_facts` drops presence facts by design (the else
  branch learns nothing), so a `not` condition goes through
  `_negate_condition_facts`. That keeps the "x is nil" fact, which lets
  `if not x.?: return` narrow `x` afterwards.
- **Seed presence-guard narrowing** (`src/compiler_rust/compiler/src/hir/lower/stmt_lowering.rs`,
  `narrow_optional_local`). A statement `if x.?:` retypes `x` to its struct
  payload inside the guarded block unless `tail_keeps_optional_view` finds an
  Option use. The block's own value counts as one: `if x.?: x else: other()`
  as a match-arm value must stay `T?`, or the join is typed as the payload and
  a later `if val` reads the Option box as the struct
  (`doc/08_tracking/bug/seed_presence_guard_narrows_block_tail_value_2026-12-11.md`).
- `simple check` is per file and resolves no imports, so it cannot census
  cross-module type diagnostics.

## Update Rule

When project work changes this layer's public contract, source ownership, tests, architecture, or verification requirements, update this skill with current links and handoff notes.

Template: [layer_skill.md](../../template/layer_skill.md)

## 2026-12-31 — seed: a lambda with a declared result converts its value

- `lambda_result_value` (`hir/lower/expr/control.rs`) is the only place that brings the value of a lambda, last value or
  `return`, to the declared result. Do not compare the two types for equality anywhere else: that refused
  `fn(x: i64) -> u8: 7` and `-> i64?: x` at E1003, and the default JIT does not fall back at E1003.
- Trap: a spec file is interpreted, so it says nothing about this. Run a child with `SIMPLE_EXECUTION_MODE=jit`.
- Spec: `test/01_unit/compiler/seed/seed_lambda_declared_result_conversion_spec.spl`.
