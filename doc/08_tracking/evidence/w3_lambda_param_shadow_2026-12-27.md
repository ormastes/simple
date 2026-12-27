# Lane W3-LAMBDA-SHADOW-P1 Evidence — Lambda Parameter Shadowing (`release/1.0.0`)

- **Date:** 2026-12-27
- **Lane:** `W3-LAMBDA-SHADOW-P1` (`work/rel100-w3-lambda-param-shadow-20261227`)
- **Host:** `linux_x86_64`
- **Base Commit:** `a5523ec8b39648bcc60468a31c2ac12359117783` (`release/1.0.0`)
- **Rust Seed Fix Commit (already on `release/1.0.0`):** `b23b1751cff9794f75284e515610d2b890217ceb`
- **Pure-Simple HIR Interpreter Fix Commit:** `e15a0304c1dc63069acc7f01528a5c43c93c8920`
- **Tracked Bug ID:** `lambda_parameter_loses_against_function_imported_by_caller_2026-12-24` (`P1`)
- **Per-Bug Shard Status:** `closed` (`doc/08_tracking/bug/db/lambda_parameter_loses_against_function_imported_by_caller_2026-12-24.sdn`)
- **Single-Writer Sync Action Recommended:** Promote `lambda_parameter_loses_against_function_imported_by_caller_2026-12-24` in `doc/08_tracking/bug/bug_db.sdn` from `open` -> `closed` (matching its already-closed per-bug shard and `doc/08_tracking/bug/lambda_parameter_loses_against_function_imported_by_caller_2026-12-24.md`).

---

## 1. Root Cause Analysis

### 1.1 Rust Seed Interpreter (Fixed by `b23b1751cff9794f75284e515610d2b890217ceb`)
- Calling a `Value::Lambda` stored in a struct/class/dict field or passed to HOFs (`map`, `filter`, `flat_map`, `take_while`, `skip_while`, `count`, `partition`, `group_by`, Option/Result, `int.times`, pipe `|>`, etc.) did not mark lambda parameters local via `Env::mark_local`, allowing a same-named function imported in the caller (e.g. `std.nogc_sync_mut.io_runtime.{is_dir}`) to shadow the parameter.
- Audited all `Value::Lambda` invocation paths in `src/compiler_rust/compiler/src/`: all sites now route through `exec_lambda` or `bind_lambda_params` (and `enter_block_local`/`exit_block_local` for `dict.for_each`).
- Re-verified on current `release/1.0.0` source via both `cargo test` and a freshly built `simple-driver` seed binary. (The older Dec 25 bootstrap binary `/home/yoon/dev/wt-rel100-bootstrap/build/rust-target/bootstrap/simple` predates `b23b1751cf` and still reproduces the failure on `lambda_param_shadows_imported_fn_repro_spec.spl`, confirming the reproducer catches the unpatched bug.)

### 1.2 Pure-Simple HIR Interpreter (`src/compiler/70.backend/backend/interpreter_expr.spl`, Fixed by `e15a0304c1dc63069acc7f01528a5c43c93c8920`)
While verifying the pure-Simple Stage 4a binary (`/home/yoon/dev/wt-rel100-bootstrap/build/p4a-seed-eecfd67a/simple-debug`), the original two-file `is_dir` repro passed (`x as a file y as a folder true`), but auditing `HirExprKind.Call` -> `case HirExprKind.NamedVar(cs_sym, cname)` in `src/compiler/70.backend/backend/interpreter_expr.spl` uncovered three closely related local-callable shadowing bugs in the same call-dispatch fast path:
1. **`Value.Function` parameter/local lost to same-named module function:** `interp_local_closure(cname_t, ctx)` only matched `Value.Closure(_)`, returning `false` for `Value.Function(_)`. Passing a named function (`my_cb`) into `\is_dir: is_dir("ok")` or `fn apply_fn(is_dir: fn(text) -> text): is_dir("ok")` in a module that also defines `fn is_dir` fell into the module-fn fast path and called the module's `fn is_dir` instead of `my_cb` (reproduced live on Stage 4a `simple-debug`: printed `module_fn:ok` instead of `passed_fn:ok`).
2. **Builtin fast path bypassed local callables:** `lookup_builtin_or_special_code(cname_t) != 0` ran without checking whether `cname_t` was bound to a local callable in the active frame, so `\clone: clone(7)` called with `\n: n + 100` returned `7` (builtin `clone`) instead of `107` (reproduced live on Stage 4a `simple-debug`).
3. **Struct constructor fast path bypassed local callables:** `try_construct_struct_typed(...)` ran without checking whether `cname_t` was bound to a local callable in the active frame.

### Fix (`e15a0304c1dc63069acc7f01528a5c43c93c8920`)
- Replaced `interp_local_closure` with `interp_local_callable` in `src/compiler/70.backend/backend/interpreter_expr.spl`, matching both `Value.Closure(_)` and `Value.Function(_)` in the active local frame (`ctx.env.resolve_scope_index_peek(name) >= 0`).
- Guarded the builtin/special fast path (`special_code != 0`), module-function fast path (`cf_named_hit`), and struct-constructor fast path (`try_construct_struct_typed`) with `interp_local_callable(cname_t, ctx)` so local/parameter callables uniformly shadow same-named module functions, builtins, and struct constructors without impacting normal non-shadowed call paths.
- Added unit regression spec `test/01_unit/compiler/interpreter/hir_interp_lambda_param_shadows_fn_and_builtin_spec.spl` (4/4 passing examples).

---

## 2. Modified Files

- `src/compiler/70.backend/backend/interpreter_expr.spl`
- `test/01_unit/compiler/interpreter/hir_interp_lambda_param_shadows_fn_and_builtin_spec.spl`
- `doc/08_tracking/evidence/w3_lambda_param_shadow_2026-12-27.md`

---

## 3. Verification Receipts

### 3.1 Passing `_spec.spl` Regression & Prevention Suites (7 Distinct Spec Files)

| Spec Path | Runtime | Result | Counts |
|---|---|---|---|
| `test/01_unit/compiler/interpreter/lambda_param_shadows_imported_fn_repro_spec.spl` | Fresh `release/1.0.0` Rust seed (`--mode=interpreter`) | PASS | `1/1` |
| `test/01_unit/compiler/interpreter/lambda_param_shadows_imported_fn_prevention_spec.spl` | Fresh `release/1.0.0` Rust seed (`--mode=interpreter`) | PASS | `3/3` |
| `test/01_unit/compiler/interpreter/hir_interp_lambda_param_shadows_fn_and_builtin_spec.spl` | Fresh `release/1.0.0` Rust seed & bootstrap seed (`--mode=interpreter`) | PASS | `4/4` |
| `test/03_system/ftp_client/unit/remove_file_spec.spl` | Fresh `release/1.0.0` Rust seed (`--mode=interpreter`) | PASS | `2/2` |
| `test/01_unit/compiler/mir/nested_fn_self_call_spec.spl` | Bootstrap seed (`--mode=interpreter`) | PASS | `14/14` |
| `test/01_unit/language/loop_var_shadows_builtin_name_spec.spl` | Bootstrap seed (`--mode=interpreter`) | PASS | `6/6` |
| `test/01_unit/compiler/interpreter/module_name_shadow_param_spawn_spec.spl` | Bootstrap seed (`--mode=interpreter`) | PASS | `3/3` |

`close_evidence reproducer=test/01_unit/compiler/interpreter/lambda_param_shadows_imported_fn_repro_spec.spl prevention=test/01_unit/compiler/interpreter/lambda_param_shadows_imported_fn_prevention_spec.spl`

### 3.2 Rust Seed Unit Tests & Stage 4a Native Verification

| Check | Command / Target | Result | Counts |
|---|---|---|---|
| Rust compiler integration test | `cargo test -p simple-compiler --test lambda_param_shadows_imported_fn` | PASS | `2/2` |
| Stage 4a `simple-debug` two-file `is_dir` repro | `SIMPLE_LIB=src:/tmp/w3_lam_probe SIMPLE_MIR_FN_SCOPE_CHECKPOINT_INTERVAL=0 .../p4a-seed-eecfd67a/simple-debug run /tmp/w3_lam_probe/main.spl` | PASS | `x as a file y as a folder true` (exit 0) |
| Stage 4a `simple-debug` cross-module struct/class/dict/HOF/callable probe | `.../p4a-seed-eecfd67a/simple-debug run /tmp/w3_lam_probe/prev_main.spl` | PASS | 9/9 checks printed expected values (exit 0) |
| Stage 4a `simple-debug` native SMF compilation of two-file repro + typed callback | `.../p4a-seed-eecfd67a/simple-debug compile /tmp/w3_lam_probe/native_repro.spl` | PASS | 76/76 modules compiled & packaged cleanly |
