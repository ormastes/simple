# Wave L Lane 3 Evidence — JS `with` Statement Semantic Gaps Closure (`2027-01-01`)

- **Bug ID:** `js_with_statement_semantic_gaps_2026-12-31` (`P3`)
- **Transition:** `open -> closed` (`allowed_common_global`, `applicability=common`, `confidence=reviewed`)
- **Base commit:** `9af91efc73` (`origin/release/1.0.0`)
- **Admitted Stage-2 LLVM binary:** `build/stage2_wI_all_out/stage2/x86_64-unknown-linux-gnu/simple` (`source_sha=6082bb045e`, `sha256=8174f449...`)
- **Modified sources (zero public ABI bump):**
  - `src/lib/nogc_sync_mut/js/engine/parser.spl`: tag bare `for (a in ...)` / `for (a of ...)` assignment targets (`_js_parser_for_target`) separately from lexical `let`/`const` bindings.
  - `src/lib/nogc_sync_mut/js/engine/interpreter_eval.spl`: include `__simple_get_<key>` and `__simple_set_<key>` accessor slots in `_js_has_property` so `'a' in obj` and `with (obj)` detect getter-only/setter-only properties.
  - `src/lib/nogc_sync_mut/js/engine/interpreter_eval_member.spl`: route bare `delete x` through `_with_holder` -> `_delete_property(scope, name)` when inside `with`.
  - `src/lib/nogc_sync_mut/js/engine/interpreter_exec.spl`: route `exec_var_stmt`, `_bind_decl_name(kind == "var")`, and `_bind_loop_var` (bare `=name` and `var` head) through `_with_holder`; use `_js_value_has_property(scope, name)` in `_with_holder` so arrays/functions resolve built-in methods like `join`/`length`; refresh `EnvironmentStack.has_with` on `with` exit (`_refresh_has_with`).
  - `src/lib/nogc_sync_mut/js/engine/jobs/coroutine.spl`: add `JsStatement.With` -> `_co_with` stepper support for `yield`/`await` inside `with`, route `VarDecl` through `_with_holder`, and release non-closure-captured `%with` bindings + refresh `has_with` on `_co_with` exit.
- **Reproducer spec:** `test/01_unit/lib/nogc_sync_mut/js/engine/js_with_statement_gaps_repro_spec.spl` (7/7 PASS)
- **Prevention spec:** `test/01_unit/lib/nogc_sync_mut/js/engine/js_with_statement_gaps_prevention_spec.spl` (5/5 PASS)

## Verification Results (`2027-01-01`, `linux_x86_64`)

| Check | Result |
|---|---|
| `test/01_unit/lib/nogc_sync_mut/js/engine/js_with_statement_gaps_repro_spec.spl` | PASS 7/7 |
| `test/01_unit/lib/nogc_sync_mut/js/engine/js_with_statement_gaps_prevention_spec.spl` | PASS 5/5 |
| `test/01_unit/lib/nogc_sync_mut/js/engine/js_env_release_spec.spl` | PASS 17/17 |
| `test/01_unit/lib/nogc_sync_mut/js/engine/js_for_let_binding_spec.spl` | PASS 6/6 |
| `test/01_unit/lib/nogc_sync_mut/js/engine/js_identifier_resolution_spec.spl` | PASS 7/7 |
| Stage-2 LLVM `native-build` + run (`probe_js_with.spl`, 172 modules / 157 objects) | PASS (`JS_WITH_S2_PROBE_DONE checks=8 fails=0`) |

Total: **42/42 interpreter spec examples PASS + 8/8 Stage-2 LLVM native probe checks PASS**.
