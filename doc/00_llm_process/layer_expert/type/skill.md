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
- `simple check` is per file and resolves no imports, so it cannot census
  cross-module type diagnostics.

## Update Rule

When project work changes this layer's public contract, source ownership, tests, architecture, or verification requirements, update this skill with current links and handoff notes.

Template: [layer_skill.md](../../template/layer_skill.md)
