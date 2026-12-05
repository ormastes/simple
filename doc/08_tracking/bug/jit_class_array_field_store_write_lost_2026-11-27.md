# JIT loses a class-array field store across a method call boundary
## Registered 2026-11-27 by p3sweep2 lane (residual of engine_specs_spec_runner_interpreter_divergence_2026-09-16)

**Status:** CLOSED (stale — non-repro at `release/1.0.0` tip `3a5451c3463`; pinned 2026-11-29)
**Severity:** P3
**Lane observed:** Windows x86_64, fresh HEAD seed (build-commit d40623d3f59)

## Symptom

Under the JIT lane, a positioned node produces different pixels than the
interpreter lane in `renderer3d_bugfix` shapes: `NodeStore3D.set_position`'s
`self.nodes[i] = updated` write is lost on the JIT path — the second render
sees the pre-move position. Plain class-array stores in single-function probes
pass on both engines, so the trigger involves the method-call/array-field
combination, not array stores generally.

Minimal repro and full evidence:
`build/p3cache/engspec/render_probe.spl` (draw_calls=1 under JIT; second
render uses the stale position) plus `place_probe.spl`/`place_probe2.spl`
controls. Collected in `build/p3cache/engspec/EVIDENCE.md` (section R2) by the
p3sweep2 wave-6 lane.

## Classification

Not part of `engine_specs_spec_runner_interpreter_divergence_2026-09-16`
shapes 1-4 (those are closed at tip or fixed by that lane). This is a deeper
JIT mutation-visibility defect: a write through a class field whose value is
an array, performed inside an impl method, is not observed by a later read on
the JIT path. Interpreter lane is correct.

## Suggested starting points

- JIT place/field lowering for class-typed array fields across call
  boundaries (src/compiler_rust JIT lanes; the pure-Simple 50.mir lowering
  should be checked for the same shape via an in-process MIR probe).
- Compare with the interpreter's alias/copy semantics for the same shape
  (doc/04_architecture/compiler/array_value_abi_contract.md).

## Acceptance

A repro where `store.set_position(i, pos)` followed by a read of
`store.nodes[i].position` returns the new position on BOTH the JIT and
interpreter lanes, pinned by a regression spec under
test/01_unit/compiler (mir or jit family).

## Verification addendum 2026-11-29 (lane p3-sweep1l)

Re-tested on a fresh tip seed built from `origin/release/1.0.0` (`3a5451c3463`,
`C:/dev/lanes/p3-wl-target/release/simple.exe`, `SIMPLE_LIB=C:/dev/lanes/p3-wc/src`):

- `test/01_unit/lib/engine/renderer3d_bugfix_spec.spl --mode=interpreter`: `3/3` OK.
- `SIMPLE_JIT_SPEC_ENTRY=1 ... test/01_unit/lib/engine/renderer3d_bugfix_spec.spl`: `3/3` OK (Cranelift JIT).
- `SIMPLE_JIT_SPEC_ENTRY=1 ... test/01_unit/lib/engine/renderer3d_spec.spl`: `16/16` OK; `engine3d_spec.spl`: `5/5` OK.
- `render_probe2.spl` on Cranelift JIT: `inspect_pos` reads `x=0.0` then `x=5.0`, `non_clear_a=16 non_clear_b=12`, cross-function `mutate_pos` reads `x=9.0`. (Note: the pre-`e0767613532` binary `simple-local-20261127l.exe` lacked the float-to-i64 coercion fix for `var ix0: i64 = min_x`, causing `non_clear_a=0` and `differ=false` in the renderer, whereas `NodeStore3D.set_position` already updated `nodes[i]` on both binaries.)

Pinned by `test/01_unit/compiler/mir/class_array_field_store_parity_spec.spl` (`3/3` OK on both `--mode=interpreter` and `SIMPLE_JIT_SPEC_ENTRY=1` Cranelift JIT). Closed as stale.
