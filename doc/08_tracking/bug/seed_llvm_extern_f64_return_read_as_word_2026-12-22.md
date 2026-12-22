# Seed LLVM native: a runtime f64 result is read from the integer register
Status: verification_pending


Found 2026-12-22. P1, fixed in 351eadd1a28, waiting for a landed-seed run.

`sqrt(1.25)` printed 1.25, `floor(1.25)` 1.25 and `pow(1.25, 2.0)` 0.0. This is the
"F64 return" case left open by
`seed_llvm_extern_f64_param_passed_in_integer_register_2026-12-01.md`.

Test: `extern_runtime_f64_return_is_declared_as_double`. On LLVM native the probe
now matches the JIT and Cranelift.

Not covered: bare `sin(x)` and `exp(x)` with no import. The interpreter rejects
them; every compiled lane accepts them and prints garbage.
