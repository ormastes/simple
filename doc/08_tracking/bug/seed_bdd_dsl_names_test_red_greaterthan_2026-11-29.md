# bdd_dsl_names_cover_builtin_arms is RED at base: `GreaterThan` arm not listed

- Date: 2026-11-29
- Status: open
- Area: seed interpreter (`src/compiler_rust/compiler/src/interpreter_call/bdd.rs`)

`cargo test -p simple-compiler --lib dsl_name_tests` fails on
release/1.0.0 9400391e7fd (before the expect_panic change):

```
BDD arm `GreaterThan` missing from BDD_DSL_NAMES
```

The arm `"GreaterThan" | "to_be_greater_than" =>` sits inside
`eval_bdd_builtin`, but `BDD_DSL_NAMES` does not list those names (and
probably other matcher-style arms). The test panics at the first missing
name, so every later arm, including the new `spec_catch_panic`, goes
unchecked. Adding the names changes caller-shadowing behaviour
(`evaluate_call` gate, seed_same_name_fn_binding_2026-11-27), so it needs its
own review rather than a drive-by fix.
