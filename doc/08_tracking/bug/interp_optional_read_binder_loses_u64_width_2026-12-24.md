# Self-hosted interpreter: a u64 bound by `if val w = d.get(k)` prints and compares as negative

**Status:** verification pending (needs a rebuilt Phase 3 binary)
**Severity:** P1, silent wrong value, regression of f56e69a0b2f4

`d.get(k)`, `a.pop()`, `a.first()` and `a.last()` have no declared signature. The
binder of `if val`, `while val` and an unannotated `val` got no type from them, so
a `u64` of 2^63 or more was an unsized integer: `w == big` was false and `{w}`
printed -1.

Repair: the binder takes the element type of the container
(`binding_optional_read_element` in `20.hir/hir_lowering/statements.spl`) when it
is a sized integer. `??` over the same reads uses the same function.

Test: `test/01_unit/compiler/backend/interpreter_accessor_place_spec.spl`,
"keeps the width of the element that a builtin read binds".
