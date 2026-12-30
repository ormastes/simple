# Native specs: expect(1.5).to_equal(1.5) fails

Status: closed

Found 2026-12-22. P2, fixed in 461a249ff49, waiting for a landed-seed run.

`rt_bdd_expect_eq_rv` in `runtime_native.c` compared the addresses of the two
float boxes. A natively built spec therefore reported false failures.

Spec: `test/01_unit/runtime/native_matcher_float_equality_spec.spl`, 0/1 before,
1/1 after. It also checks that unequal floats still fail.

## Closure (2026-12-22, wave3-lane9)

- Landed fix `285b079602d` modified only `src/runtime/runtime_native.c` and the reproducer spec (zero `src/compiler_rust/` changes).
- Both `test/01_unit/runtime/native_matcher_float_equality_spec.spl` (1/1 PASS) and `test/01_unit/runtime/native_matcher_float_equality_prevention_spec.spl` (1/1 PASS; negative floats, `-0.0`/`0.0`, opposite-sign failure) build fresh against `src/runtime/runtime_native.c` via `native-build --backend cranelift` and pass on `linux_aarch64`.
- Evidence: `doc/08_tracking/evidence/vp_close_wave3_lane9_2026-12-22.md`.
