# Seed: an index or operator in a call argument may run user code twice (2026-11-30)

Status: fixed 2026-12-01 (commit bbbf04cf56b, branch work/seed-opindex-once-20261201).
Found in review of work/seed-arg-eval-once-20261128; same on base.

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

## Fix (2026-12-01)

`place_indices_side_effect_free(expr, env)` now decides the risky shapes on the
current values instead of on syntax alone:

- A literal, a bound name or a field read in an index stays on the pure path
  with no lookup (`f(xs[j])`, `f(m["a"])`).
- An operator (`Binary`/`Unary`) is pure only when every operand is a literal or
  a name / field chain whose value is a builtin scalar (int, uint, float, bool,
  text, nil). No `__add__`/`__neg__` overload can be selected then.
- A nested index is pure only when its receiver is a name / field chain whose
  value is a builtin container (array, byte array, tuple, dict, text).
- Anything else (an `Object` operand or receiver, an unbound or module-level
  name, a call) takes the hidden-binding path, which reads every index once.

Evidence with seed `C:/dev/keep/seeds/simple-local-20261201-opidx.exe`
(seed-rev bbbf04cf56b), against the previous `simple-local-20261130-genfix2.exe`:

| probe | genfix2 | opidx |
|---|---|---|
| `take(xs[o[1]])`, user `__getitem__` | hits=2 | hits=1 |
| `push_one(g[o[1]])` (`mut`) | hits=2 | hits=1, g[1] grown |
| `take(xs[a + b])`, user `__add__` | hits=2 | hits=1 |
| `push_one(g[a + b])` (`mut`) | hits=2 | hits=1, g[1] grown |
| `call_arg_single_evaluation_spec.spl` | 16/19 (the 3 new examples fail) | 19/19 |

Pinned by `src/compiler_rust/compiler/tests/call_arg_single_evaluation.rs`
(`user_getitem_*`, `user_add_*`, `builtin_operator_and_field_indices_still_write_back`)
and the "a user operator inside an argument index" block of
`test/01_unit/compiler/95.interp/call_arg_single_evaluation_spec.spl`.

Separate gap seen while writing the repro (not fixed here): a `class` (not
`struct`) with `__getitem__` cannot be indexed at all (`val t = o[1]` fails
with "cannot index value of type object"), because class values are
`Value::ClassInstance` and the index and binary-operator dunder dispatch only
match `Value::Object`. The tests use `struct` for that reason.
