# expect_panic has no catch boundary on the natively compiled lane

- Date: 2026-11-29
- Status: open (by design for now; fail closed). Also records the no-MC/DC coverage gap below.
- Area: std.spec / native runtime

## Summary

`std.spec.expect_panic` / `expect_panic_with` rely on `spec_catch_panic`,
which is intercepted by name in two interpreter lanes:

- seed: `src/compiler_rust/compiler/src/interpreter_call/bdd.rs` (`spec_catch_panic` arm)
- self-hosted HIR interpreter: `src/compiler/70.backend/backend/interpreter_calls.spl`
  (`call_spec_catch_panic`, reached from `interpreter_expr.spl` and `call_function`)

A natively compiled spec runs the Simple fallback body of `spec_catch_panic`
(`block()` then `None`). Native `panic` is `spl_panic` (`src/runtime/runtime.c`),
which prints and calls `exit(1)`; nothing can catch it. A spec that uses
`expect_panic` therefore aborts the whole native run at the first expected
panic. That is loud (never a false green) but means panic branches are only
testable on interpreter lanes.

## Uncovered lanes

- Native compiled specs (no catch).
- The seed JIT lane for files with `main` (panics in JIT code are not routed
  through the interpreter boundary). Specs run on the interpreter.
- `src/app/interpreter/**` (the older app-level interpreter) does not
  intercept `spec_catch_panic`.

## Possible fix

Route `spl_panic` through the existing exception frames
(`rt_exception_frame_push`/`rt_exception_throw`, `src/runtime/runtime.h`) when a
dedicated panic-catch frame is active, with a Rust-runtime twin of the same
symbol (`rt_*` dual-lane rule, `scripts/check/check-rt-dual-implementation-ratchet.shs`).
Owner decision needed: this makes panics recoverable in native code.

## Coverage evidence limitation (no MC/DC on the seed)

The Rust seed never emits MC/DC probes (`MC/DC: mode=on evidence=absent
DEGRADED ... the selected SIMPLE_BINARY is the Rust bootstrap seed`), and the
specs that exercise `expect_panic` can only run on an interpreter lane. So
the 95% decision/condition target for the new `spec.spl` code
(`spec_catch_panic`, `expect_panic`, `expect_panic_with`) is not measured:

- the panicked branches are exercised in-process by
  `test/01_unit/lib/std/spec/expect_panic_spec.spl`;
- the no-panic and wrong-fragment branches run only in the child process
  `test/fixture/spec/expect_panic_negative_fixture.spl`, whose coverage is
  not merged into the parent;
- the Simple fallback body of `spec_catch_panic` never runs on an
  interpreter (both lanes intercept the name).

Real numbers need a self-hosted binary that emits MC/DC probes and runs the
interpreter-lane boundary, or a native catch boundary (above).
