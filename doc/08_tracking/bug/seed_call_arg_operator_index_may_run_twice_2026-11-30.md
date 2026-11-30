# Seed: an index or operator in a call argument may run user code twice (2026-11-30)

Status: open (found in review of work/seed-arg-eval-once-20261128; same on base).

`place_indices_side_effect_free` (src/compiler_rust/compiler/src/interpreter_call/core/function_exec.rs)
classifies an argument index built from `Index` and `Binary` nodes as pure.
That is only true for built-in containers and numbers. With a user
`__getitem__` or an operator overload in the index (`f(xs[obj[k]])`,
`f(xs[a + b])` where `+` is overloaded), `evaluate_argument_with_place`
takes the pure path: `resolve_place` evaluates the index once and the plain
argument evaluation evaluates it again, so the user method runs twice.

Fix direction: treat `Index`/`Binary` as pure only when the operand values are
built-in (decide on values, not syntax), or always read through the resolved
place as the impure path already does.

Related, fixed on the same branch: `CowEnv::remove` (src/compiler_rust/compiler/src/value.rs)
left the name in `dirty_names`, which broke the strict-mem "dirty implies overlay entry"
invariant for the hidden index bindings; `remove` now clears it.
