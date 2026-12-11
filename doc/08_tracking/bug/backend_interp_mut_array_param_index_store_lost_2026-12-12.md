# Self-hosted backend interpreter drops indexed stores into a `mut [T]` parameter

- **Severity:** P2 (silent wrong answer: no error, no warning)
- **Found:** 2026-12-12, lane sub4-srcdigest-order, root cause of
  `library_unit_source_digest_order_dependent_on_stage2_2026-12-11`
- **Component:** pure-Simple backend interpreter (`src/compiler/70.backend/backend/`)
- **Status:** open

## Reproduction

Binary: the stage2-admitted self-hosted
`/home/yoon/dev/simple-stage2-unblock/build/s2tip/stage3/aarch64-unknown-linux-gnu/stage2-admitted/simple`
(sha256 prefix `b7e200439cbbe154`), `systemd-run --user --scope -p MemoryMax=6G <bin> run probe.spl`:

```simple
fn set_mut(mut items: [text]):
    items[0] = "z"
fn push_mut(mut items: [text]):
    items.push("p")
fn set_i64(mut xs: [i64]):
    xs[0] = 9

fn main() -> i64:
    var a = ["x", "y"]
    set_mut(a)            # stage2: x,y   seed: z,y
    var b = ["x", "y"]
    push_mut(b)           # stage2: x,y,p seed: x,y,p
    var d = [1, 2]
    set_i64(d)            # stage2: 1     seed: 9
    0
```

The Rust seed (`bin/local/simple`, sha256 prefix `c51f041049ac5486`) writes the
indexed store back to the caller; the self-hosted interpreter does not. `push`
through the same parameter does propagate, so the two paths disagree. Indexed
stores into a *local* array work on both binaries.

## Mechanism

- `call_hir_function` (`interpreter_calls.spl`, the parameter-binding loop)
  binds every argument by value with `ctx.env.define(param.name, value)`.
  It never consults the parameter's `mut` mode and does no write-back after
  the call.
- `assign_compound_place` (`interpreter_places.spl`, the `Value.Array` arm of
  `HirExprKind.Index`) builds a new array (`updated[idx] = assigned`,
  `backend_value_array_v1(updated)`) and `store_place`s it into the callee's
  own binding. The caller's array is never touched.
- `push` through the same parameter is observed to reach the caller (not
  traced; presumably it mutates shared backing storage in place).

This is a different lane from
`mut_param_annotation_no_reference_propagation_2026-07-20`, which fixed `mut`
write-back in `50.mir` lowering (native/JIT); the HIR backend interpreter that
`<bin> run` uses was not covered.

## Impact

`src/` has ~327 `mut x: [..]` parameter sites. Any helper that swaps or stores
by index through such a parameter silently does nothing when run on a
self-hosted binary. First observed victim: the heap sort in
`canonical_identity_sort_texts`, which returned its input order and made
`library_unit_source_digest_v1` (and every cache identity using the sort)
depend on entry order. That helper was rewritten to sort a local array
(lane sub4-srcdigest-order), which works around this defect but does not fix it.

## Fix direction

Honour `mut` parameters in `call_hir_function` / `call_closure`: bind the
argument as a `Value.Ref` to the caller's place (or record the place and write
the final parameter value back on return), matching the seed and the `50.mir`
write-back. The fix needs a Stage 2 rebuild to verify on a self-hosted binary.

## Prevention

Add a spec that runs the probe above (indexed store, `push`, and an `i64`
element store through a `mut` array parameter) and require it to pass on a
self-hosted binary, not only on the seed.

Candidate existing specs to run on a self-hosted binary first (written for the
seed-interpreter variants of this class):
`test/01_unit/compiler/interpreter/aliased_param_writeback_spec.spl`,
`test/01_unit/compiler/interpreter/module_var_mut_array_param_write_spec.spl`.
No existing record covers the `70.backend` lane (checked rc71/p4/hir-provider
interpreter records on 2026-12-12).
