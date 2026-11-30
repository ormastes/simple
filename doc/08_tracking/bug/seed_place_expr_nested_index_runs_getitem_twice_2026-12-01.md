# Seed: `is_pure_place_expr` treats a nested index as pure (2026-12-01)

Status: fixed 2026-12-01 (branch work/bug-place-expr-index-twice-20261201).
Sibling of `seed_call_arg_operator_index_may_run_twice_2026-11-30.md` (PR #13175).

## Root cause

`is_pure_place_expr` (src/compiler_rust/compiler/src/interpreter/node_exec.rs)
gates an extra `resolve_place(receiver)` in the index-assignment path, done only
to read the declared `[uN]` element type of a field
(`seed_interp_u64_field_store_not_coerced_2026-11-03`). Its `Index` arm recursed
into the index expression, so `x[o[1]].f[0] = v` was classified pure even though
`o[1]` can dispatch a user `__getitem__`. `resolve_place` evaluates every index
expression on the path, so that extra resolution would run the user method a
second time before the normal assignment path ran it again.

`resolve_place` (place.rs) itself never reads through a receiver: it only builds
`Field`/`Index` projections and evaluates index expressions. The receiver side
therefore needs no extra check.

## Reachability (latent, not live)

Through today's only caller the double run is shielded: the receiver-first
place route just above it (`index_may_have_effects(receiver)`) accepts exactly
the shapes where the old predicate was wrong (a non-identifier, non-literal
index), resolves and writes the place itself, and either returns or errors. Its
only fall-through is an unbound root, where `resolve_place` bails before
evaluating any index. The predicate was still wrong on its own terms and would
make the extra resolution re-run user code the moment the routing above it
changes.

Evidence (Windows, base 909dd1e444a): with `node_exec.rs` stashed to the base,
`cargo test --test place_index_single_evaluation -- --test-threads=1` gave
4 passed. `x[o[1]].f[0] = 5` with a counting struct `__getitem__` already
returned 105 (one hit, value stored), which confirms the shield. The unit test
`is_pure_place_expr_rejects_nested_index` is the discriminating check: the base
`Index` arm recursed into `o[1]` and returned true for `x[o[1]].f` (by
inspection of the removed arm; an operator index such as `x[i + 1].f` was
already rejected and is pinned alongside).

## Fix

The `Index` arm now accepts only an identifier or literal index
(`Integer`/`TypedInteger`/`String`/`Bool`), the same set
`index_may_have_effects` treats as effect free. Plain `a.f[i] = v` and
`a[i].f[j] = v` still pass the check, so their `[u64]` coercion is unchanged.
The accepted index set now also admits `TypedInteger`, `String` and `Bool` literals (the old arm rejected them), so `a["k"].f[0] = v` and `a[0u64].f[0] = v` newly receive `[uN]` coercion; these are pure literals, matching `effect_free`.

Tests: `src/compiler_rust/compiler/tests/place_index_single_evaluation.rs`
(nested user `__getitem__` in a field-index place runs once and stores; `a.f[i]`
and `a[i].f[j]` stores still coerce to u64) and the unit test
`is_pure_place_expr_rejects_nested_index` in `node_exec.rs`.
