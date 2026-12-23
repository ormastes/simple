# Two methods of one name: every lane runs one of them for both calls

**Status:** OPEN (P1)
**Date:** 2026-12-23

A type may define `fn show(v: i64)` and `fn show(v: text)`. No lane refuses it and no lane resolves it: the method table is keyed by name, so one definition answers every call.

Programs: `test/fixtures/repro/rel100_value_gaps/method_overload.spl` (types only) and `method_overload_arity.spl` (adds `pick()` beside `pick(k)`).

| lane | `show(1)` `show("a")` | `pick(9)` | `pick()` |
|---|---|---|---|
| overloads resolved | int text | 9 | 1 |
| rc.78 `run`, `compile --backend=cranelift`, `native-build --backend llvm` | text text | 9 | compile error: "function 'pick' requires argument(s) k, but 0 were provided" |
| Rust seed interpreter | text text | 9 | error: "expects argument for parameter 'k'" |
| Rust seed JIT | int int | 1 | 1 |

The self-hosted lanes and the seed interpreter keep the last definition; the seed JIT keeps the first. The two fixtures show two different symptoms. `method_overload.spl` (types only) is the silent one: the program builds, runs and calls the wrong body. `method_overload_arity.spl` is loud on the self-hosted lanes and the seed interpreter: the call `q.pick()` is refused with an HIR or semantic error, because the one kept definition takes an argument; only the seed JIT answers it, with the wrong body for `pick(9)`. The seed warns for the arity case only ("methods resolve by bare name within an impl block"). `show(1)` running the `text` body is a silent wrong result.

## Overloads in src

Text scan of `src/compiler`, `src/lib`, `src/app`, `src/os` (20,284 files; pairs under `@cfg`/`@when` left out):

- By arity, 5: `src/lib/nogc_sync_mut/src/tensor.spl` `sum` (187, 291), `mean` (198, 305), `min` (220, 326), `max` (231, 340), `std` (242, 318): with and without `dim, keepdim`.
- By parameter type only, 1: `src/lib/nogc_async_mut/game2d/render/canvas.spl` `Canvas.draw` (66, 122): `(image: Image, pos: Vec2)` and `(image: Image, t: Transform2D)`.

In each of these the first definition cannot be called on a self-hosted lane.

## Not fixed here

Decision of 2026-12-23: refuse a second method of the same name with a compile error until resolution works; the ruling of 2026-11-09 already says there is no last-definition fallback. The six overloads above are merged or renamed first. `test/01_unit/compiler/mir/nested_fn_self_call_spec.spl` has a case from `selfhosted_duplicate_method_last_definition_wins_2026-12-22` that pins overloads as accepted; it changes with the error.
