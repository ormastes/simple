# Five failing interpreter spec examples (2026-12-23, linux_aarch64)

Release `13a7646f998`. None of the five is a fault in the self-hosted
interpreter. Two are missing externs in the Rust seed that runs the specs;
three are broken fixtures.

| Example | Cause | Change |
|---|---|---|
| `rt_path_*` externs | seed interpreter has no `rt_path_filename` | registered, with `rt_path_extension` |
| Float methods (sqrt, ... hypot) | seed interpreter has no `rt_math_hypot`; the other methods work | registered |
| optional return of `rt_bytes_alloc` | `HirModule` built with 3 of its 22 required fields, so `aop_advices` was nil. The interpreter has read it since 16f693de38e (2026-11-30), before the spec was written (80f2e139347) | fixture sets every field |
| `Type::method` on an object | `SymbolKind.Param` never existed; the name is `Parameter` | fixture |
| omitted default fields | same `HirModule` gap. Also, 82242cea698 (2026-12-19) made a cached module index count only when its `module_path` matches | fixture sets both |

No assertion changed.

| Check | Before | After |
|---|---|---|
| interpreter_tier2_abi_and_object_dispatch_spec | 11/15 | 15/15 |
| interpreter_sweep_multipliers_spec | 6/7 | 7/7 |
| program calling `math_hypot(3.0, 4.0)`, seed `run` | `unknown extern function: rt_math_hypot` | `5.0` |
| `cargo test -p simple-runtime --lib path_component` | | 6/6 |

Seed after the change: sha256 `c2a2bc1ce28c...`.

`cargo test -p simple-compiler --lib extern_drift` is 3/4. The red test names
`rt_unwrap_or_self` and four `rt_bdd_*_rv` / `rt_bdd_*_end` externs, which this
change does not touch: `seed_extern_drift_test_five_unregistered_2026-12-23`.
