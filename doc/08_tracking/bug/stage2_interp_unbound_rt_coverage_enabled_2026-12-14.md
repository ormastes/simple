# Stage 2 interpreter: extern `rt_coverage_enabled` has no runtime binding

**Filed:** 2026-12-14 (lane sub4-s2-push-own, Fable review)
**Status:** open (pre-existing on release)

`src/compiler/10.frontend/core/interpreter/eval.spl:18` declares
`extern fn rt_coverage_enabled() -> bool` and calls it on eval entry. The
Stage 2 backend interpreter has no arm for it in
`interpreter_run_abi.spl`, so a program that runs the core interpreter under
Stage 2 `run` stops. Owner rule 2026-12-04: an unbound extern raises.

Stage 2 fce6db89 (cd6031095fc on release 55e2ccfba10):

```
Runtime error in test/01_unit/compiler/interpreter/core_scalar_param_copyout_spec.spl:
Interpret error in test.01_unit.compiler.interpreter.core_scalar_param_copyout_spec:
unbound extern function: rt_coverage_enabled (no runtime binding) at :18:8
```

The seed passes the spec 5/5.
