# Raw `case nil:` and `== nil` in safe code are not diagnosed (S-11)

**Status:** VERIFICATION-PENDING (2026-12-05) — fixed in source, native spec run pending (premise re-checked against current code, no code change in this lane). `nil_outside_unsafe_rule.spl:228-233` now emits `NIL-UNSAFE-001` for `== nil`, `!= nil` and `case nil` outside `unsafe:` with a typed-replacement hint (`is_none`/`is_some`/`case None`/`if val`), and `nil_outside_unsafe_rule_spec.spl` "flags presence tests with an Option-presence hint" already asserts the flipped behaviour. `nil_lint_is_presence_test` now selects the hint; it no longer skips. NOT executed: the deployed Windows seed (2026-11-19) ERRORs on the spec files (`unknown decorator @representation_boundary`, `outcome=ERROR executed=0`), so a native run of `robust_nil_pattern_spec.spl` and `nil_outside_unsafe_rule_spec.spl` is still needed before this moves past verification-pending.
**Severity:** Warning-tier policy gap (no runtime defect).
**Affected file:** `src/compiler/90.tools/lint/rules/nil_outside_unsafe_rule.spl:120-125` (`nil_lint_is_presence_test`; before the fix it skipped `== nil`, `!= nil`, `case nil`, `| nil`).
**Spec files:** `test/01_unit/compiler/semantics/robust_nil_pattern_spec.spl:28-37` (reproducing: pattern + comparison), `test/01_unit/compiler/lint/nil_outside_unsafe_rule_spec.spl:51-59` (generalization; now asserts the flipped behaviour).
**Design:** `doc/05_design/language/robust_types/robust_types_layer_contracts_2026-11-12.md` §2 Rule G, §7 `NIL-UNSAFE-001`, §9 S-11.

## Symptom

`NIL-UNSAFE-001` deliberately leaves presence tests alone because natively
`None` is an Option object and `nil` the word 3, so a mechanical
`x != nil` -> `x != None` rewrite changes behaviour. The design keeps that
constraint (no mechanical rewrite) but still requires the raw `nil` to be
diagnosed, with a typed replacement (`.?`, `if val`, `case None`) chosen
from resolved semantics.

## Unblock condition

Emit `NIL-UNSAFE-001` on `case nil:` and `== nil` / `!= nil` outside
`unsafe:` with a hint that names the typed replacement rather than `None`
text substitution; then flip the "leaves presence tests alone" block of the
generalization spec. Belongs to design phase P2 (source `nil` vs omitted
initializer split) — not P0/P1.
