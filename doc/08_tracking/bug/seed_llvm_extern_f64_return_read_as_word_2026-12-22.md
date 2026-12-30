# Seed LLVM native: a runtime f64 result is read from the integer register

Status: closed

Found 2026-12-22. P1, fixed in 351eadd1a28, waiting for a landed-seed run.

`sqrt(1.25)` printed 1.25, `floor(1.25)` 1.25 and `pow(1.25, 2.0)` 0.0. This is the
"F64 return" case left open by
`seed_llvm_extern_f64_param_passed_in_integer_register_2026-12-01.md`.

Test: `extern_runtime_f64_return_is_declared_as_double`. On LLVM native the probe
now matches the JIT and Cranelift.

Not covered: bare `sin(x)` and `exp(x)` with no import. The interpreter rejects
them; every compiled lane accepts them and prints garbage.

## Closure

Closed `fixed` on 2026-12-22 (Wave 3 Lane 14, `source_sha=14a0779ff03637ff2035c2c3212c0b8dfc312107`, `--features llvm` seed SHA-256 `45c320ffa853a405de429dcfae75ad2dcb1133148f9efab31dd024041a28a91d`, fix commit `351eadd1a28`):

- `cargo test --release -p simple-compiler --lib --features llvm extern_runtime_f64_return_is_declared_as_double`: 1/1 PASS (`rc=0`).
- Four-lane probe (`interpreter`, strict `jit`, `cranelift` native, `llvm` native): all print `sqrt=1.118033988749895 floor=1.0 pow=1.5625` (`rc=0`).
- `test/01_unit/compiler/jit/seed_llvm_extern_f64_return_repro_spec.spl`: 2/2 PASS.
- `test/01_unit/compiler/jit/seed_llvm_extern_f64_return_prevention_spec.spl`: 2/2 PASS.
- Evidence: `doc/08_tracking/evidence/vp_close_wave3_lane14_2026-12-22.md`.
