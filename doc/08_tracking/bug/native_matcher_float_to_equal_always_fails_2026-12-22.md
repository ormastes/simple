# Native specs: expect(1.5).to_equal(1.5) fails

Status: verification_pending

Found 2026-12-22. P2, fixed in 461a249ff49, waiting for a landed-seed run.

`rt_bdd_expect_eq_rv` in `runtime_native.c` compared the addresses of the two
float boxes. A natively built spec therefore reported false failures.

Spec: `test/01_unit/runtime/native_matcher_float_equality_spec.spl`, 0/1 before,
1/1 after. It also checks that unequal floats still fail.
