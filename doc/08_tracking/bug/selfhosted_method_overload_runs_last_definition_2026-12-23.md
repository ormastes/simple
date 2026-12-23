# Two methods of one name: every lane runs one of them for both calls

**Status:** VERIFICATION PENDING (P1): interim refusal in source since 2026-12-23, needs the next Stage 2; the language decision is open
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

## Interim rule of 2026-12-23

A second method of the same name in one file is a compile error of the self-hosted compiler. It names both lines and says that overloads are not supported yet. It covers instance and static methods. `@when`/`@cfg` alternatives, trait impls, and a static beside an instance method are accepted. Refusing is better than running the last body without a word, so the rule stands until the decision below.

The overloads above are gone: `Tensor` uses `sum_axis`, `mean_axis`, `std_axis`, `min_axis`, `max_axis`. `Canvas.draw(image, t: Transform2D)` only forwarded to `draw_transformed(image, t)`, which has the body and stays; `REQ-GAME-004` and `doc/05_design/ui/graphics/engine_2d.md` now name it.

## Open language decision

Does Simple have method overloads? The sources disagree:

- The Rust seed picks a static method by argument type, and `static_method_overload_dispatch_spec.spl` pins that. The self-hosted compiler now refuses such a file. The spec is unchanged.
- `doc/07_guide/language/syntax.md` (IP literals, step 5) speaks of "ordinary constructor overload resolution".
- For instance methods no lane resolves an overload.

Either the self-hosted compiler learns to resolve them, or the seed, that spec and the guide change.

## Not covered by the interim rule

- A trait body with two methods of one name is still accepted.
- Definitions of one method in two files are not compared.
- An `impl` for a concrete generic type (`impl Box<i64>`) is skipped.
- `doc/02_requirements/ml/tensor.md` and the in-development tensor specs still write `A.sum(axis: 0)`.
