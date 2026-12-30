# plus_assign_of_optional_not_reported_in_default_build_2026-12-26

Status: fixed (verified 2026-12-27 on origin/release/1.0.0; `mixed_sign_u64_spec.spl` 13/13 PASS, `plus_assign_optional_prevention_spec.spl` 2/2 PASS), P2. Lane: every compiled build with the default type check.

```
fn oi() -> i64?: nil
var i = n
val o = oi()
i += o      # nothing reported; `i -= o` and `i *= o` are E-OPTION-UNGUARDED-ASSIGN
```

`src/compiler/10.frontend/desugar/collection_desugar.spl` turns `x += v` into `x = x + v` when it cannot show that nobody else
holds the list `x` (37039e75e02, in release since PR 20581). The pass has no
types, so numbers are rewritten as well. The type check compares `v` with `x`
only in a compound assignment; in the sum it finds an E1003 mismatch, which a
default build leaves out. `simple check` still refuses the program, but the
message has the position 0:0 and does not name the option.

Ways to repair, not decided: keep the compound assignment and mark it as one
that may not extend in place; or give the sum the same option check.

Spec: `test/01_unit/compiler/type_infer/mixed_sign_u64_spec.spl`, case "and leaves the option check of a compound assignment in place".
