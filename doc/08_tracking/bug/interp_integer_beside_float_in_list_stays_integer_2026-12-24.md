# Interpreter: an integer beside a float in a list literal stays an integer

**Status:** CLOSED (2026-12-29, wave5f2: verified on Stage-2 rc.86 + seed with float_list_literal_spec 11/11 and float_list_literal_hir_prevention_spec 6/6; see `doc/08_tracking/evidence/wave5f2_vp_specs_and_closures_2026-12-29.md`)
**Severity:** P2
**Found:** 2026-12-24

`val l = [f, 1]` with an `f: f64?` of 2.5: `l[1]` prints 1 in the self-hosted interpreter and 1.0 natively. Native is right: a static integer beside a float is a float (decision 37).

```simple
fn j(f: f64?) -> text:
    val l = [f, 1]
    "{l[0]} {l[1]}"
print j(Some(2.5))
```

```text
interpreter: 2.5 1
native: 2.5 1.0
```

Measured 2026-12-25 on 07e2dc1e4c1. The native half is native_list_of_optional_float_and_integer_literal_crashes_2026-12-24. The specs of the lane do not pin the interpreter value.

2026-12-25: repaired. HIR writes a statically known integer beside a float in a list literal as a float (float_list_literal_v1.spl), nested lists and f32 included. Spec: float_list_literal_spec, 11 of 11, 2 of 11 before. Open beside it: a list variable without a declared type inside the literal (native_untyped_list_beside_integer_list_reads_near_zero_2026-12-25) and an any (native_any_beside_number_in_untyped_list_reads_tagged_word_2026-12-25).
