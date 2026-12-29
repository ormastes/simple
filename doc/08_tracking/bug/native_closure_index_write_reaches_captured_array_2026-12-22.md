# Self-hosted native code lets a closure change a captured array

**Status:** verification_pending (P2)
**Date:** 2026-12-22

A closure captures enclosing locals by value (`.claude/rules/language.md`). After `xs[0] = 9` in a closure over
`var xs = [1, 2]`, the outer `xs[0]` is:

| Lane | `xs[0]` after the call |
|---|---|
| seed: interpreter, JIT, Cranelift, LLVM | 1 |
| rc.78 `run` | 1 |
| rc.78 `compile --backend=cranelift` and `native-build` | 9 |

```
fn main():
    var xs = [1, 2]
    val hook = fn() -> i64:
        xs[0] = 9
        xs[0]
    val inside = hook()
    print "{inside} {xs[0]}"
```

The same split shows with `\n:` lambdas and `ys[0] = ys[0] + n`. A write to a field of a captured class object is
visible outside in every lane, as expected.

`stage2_closure_capture_write_silently_dropped_2026-10-11.md` lists `xs[0] = 9` through a capture as "accepted,
visible outside" on the seed of that date. The seed no longer does that. So the rule needs a decision first:
copy the array on the first write, or reject the write as the assignment `xs = [7]` already is.

Where to look: `snapshot_lambda_capture` in
`src/compiler/50.mir/_MirLoweringExpr/switch_operators_calls.spl` copies the array handle, not the array.

## Repair, 2026-12-23

Decision 2: the write is refused. `flag_captured_value_write`
(`src/compiler/20.hir/hir_lowering/statements.spl`) reports a write through an index, a field, a builtin
collection method or a `me` method when the place roots in a local of an enclosing function and no class object
lies between. A place of unknown type and a write in a colon block only warn (`W-CAPTURED-WRITE`).
Spec: `test/01_unit/compiler/20.hir/closure_captured_write_spec.spl`. The seed accepts the write as before. Not
run on a self-hosted binary.

### After the review (review33)

- `var ys = xs; ys.push(1)` in a closure is allowed. `ys` is the closure's own copy of the captured array, so nothing
  outside should change, and no error is right there.
- Both stages use one list of builtin methods, `cw_is_mutating_method`: push, insert, remove, pop, clear, set, sort,
  reverse, extend, append. `reverse` stays on it: native code and both seed lanes reverse the array in place. Only the
  self-hosted interpreter returns a new one (`selfhosted_interp_array_reverse_keeps_receiver_2026-12-23`).
- `swap`, `truncate`, `drain` and `push_all` are not on it: no lane has such an array method. `fill` is not on it
  either: native code refuses it, and only the seed interpreter changes the array.
- Not seen: a `me` method of a struct that another module declares. `HmInferContext._lookup_symbol_type` was such a call
  in the compiler. It only reads, so it is a `fn` now.

## Repair, 2026-12-29 (capture snapshot direction)

Removed the `m6_value_ownership_enabled_v1()` gate on captured reassignable array snapshotting in `snapshot_lambda_capture` (`src/compiler/50.mir/_MirLoweringExpr/calls_lambda_capture_v1.spl`), added matching captured `var` dict snapshotting and `runtime_dict_locals` propagation onto frozen capture locals, and added matching `var` array and `var` dict snapshotting in `lower_lambda_value_for_type` (`src/compiler/50.mir/_MirLoweringExpr/calls_lambda_lift_v1.spl`). Verified by `test/01_unit/compiler/mir/closure_capture_array_dict_snapshot_spec.spl` (3/3 PASS via seed interpreter, LLVM IR with M6 disabled, and `ae_run` native execution for inlined, stored, and leaving closures); awaiting rebuilt Stage-3a self-hosted compiler verification.
