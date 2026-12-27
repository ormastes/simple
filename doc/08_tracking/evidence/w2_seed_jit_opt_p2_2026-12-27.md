# W2 Rust-Seed JIT Optional & List HIR-Lowering P2 Evidence Receipt (2026-12-27)

**Lane:** `W2-SEED-JIT-OPT-LIST-P2`
**Host:** Linux x86_64
**Base branch / SHA:** `origin/release/1.0.0` at `f0ff394b82`
**Work branch:** `work/rel100-w2-seed-jit-opt-p2-20261227`
**Tracker discipline:** Single-writer rule preserved (`doc/08_tracking/bug/bug_db.sdn` and `doc/08_tracking/bug/db/*.sdn` untouched).

---

## Summary & Recommended Dispositions

| Bug ID | Root Cause | Fix | Recommended Disposition |
|--------|------------|-----|-------------------------|
| `seed_jit_f64_list_sum_without_annotation_not_found_2026-12-25` | Local `a.concat(b)` typing was restored by `21c2d9687d`, but two gaps still caused `Runtime error: Function 'sum' not found, unresolved symbol`: (1) unannotated module-level `var k = a.concat(b)` registered `k` as `TypeId::ANY` in `module_pass.rs` (only literals and direct `Expr::Call` were inferred), and (2) erased/`ANY`-receiver `.sum()` had no entry in the `is_any` HIR table or Cranelift/LLVM runtime method dispatch tables. | Added `infer_module_global_array_type` in `module_pass.rs` (for `Node::Let`/`Node::Static`), added `HirType::Array` `concat`/`sum` arms in `hir/lower/expr/inference.rs`, added `"sum" if hir_args.is_empty() => Some(TypeId::ANY)` in `hir/lower/expr/mod.rs`, and mapped erased 0-arg `"sum"` to `"rt_array_sum"` across Cranelift (`closures_structs.rs`, `calls.rs`) and LLVM (`emitter.rs`, `functions.rs`, `functions/calls.rs`). | **CLOSE** |
| `seed_jit_unwrap_or_evaluates_default_eagerly_2026-12-25` | Language contract across the interpreter, pure-Simple MIR (`method_calls_literals.spl:2200-2207`), and seed HIR's own float-optional lowering (`hir/lower/expr/mod.rs:3972`) is **lazy**: `default` is evaluated only on `None`/`nil`/`Err`. In seed HIR, only `f64?`/`f32?`/`Option<f64>`/`Option<f32>` lowered `.unwrap_or(d)` to a branching `HirExprKind::If`; every other optional, `Result`, array accessor, and `any` fell through to an eager `MethodCall` (`rt_unwrap_or_value`) that evaluated `d` unconditionally. Separately, interpreter statement-let chained calls (`val a = xs.first().unwrap_or(f())`) also evaluated `args` eagerly in `interpreter_helpers/patterns.rs:1786`. | Generalized lazy `HirExprKind::If` (with single-evaluation `LetIn` for non-local receivers) in `hir/lower/expr/mod.rs` to cover `Result<T, E>`, `Option<T>`, `T?`, scalar and non-scalar slot-yielding array accessors, `nil`, and `any` (respecting user-defined `unwrap_or`), and added lazy short-circuiting for chained `unwrap_or` in `interpreter_helpers/patterns.rs`. | **CLOSE** |
| `seed_jit_is_some_on_unwrapped_optional_enum_element_2026-12-25` | `[T].pop()`/`first()`/`last()`/`remove()` are HIR-typed as the bare element `T`. For `[Node?]` (or `[Option<Node>]`, `[Point?]`, `[f64?]`, etc.), `T` is already optional (`Node?`), so in `hir/lower/expr/mod.rs` `"unwrap"` lowering, `nullable_named_inner` (and sibling `optional_inner` arms) fired BEFORE `is_slot_yielding_array_accessor`, peeling a second optional layer to bare `Node` and causing `o.is_some()` to fail with `error[SPL-PAT-001]`. Directly passing `Some(0.1)` through `rt_unwrap_or_trap` also stripped the `Option` enum wrapper and lost `RT_ENUM_FLAG_RAW_F64_PAYLOAD`. | Handled `is_slot_yielding_array_accessor(&receiver)` with an optional element type (`optional_inner(receiver.ty).is_some()` or `Option` enum) at the top of `"unwrap"` via `LetIn` + `if rt_is_none($s): rt_unwrap_or_trap($s) else: $s` typed `receiver.ty` (`Node?`/`T?`), trapping on empty list / `None` while preserving the element's optional type and exact payload representation (including `f64?` `Some(0.1)`). | **CLOSE** |

---

## Bug 1: `seed_jit_f64_list_sum_without_annotation_not_found_2026-12-25`

### Findings & Fix
- **Files modified:**
  - `src/compiler_rust/compiler/src/hir/lower/module_lowering/module_pass.rs`: added `infer_module_global_array_type` so unannotated module-level `val`/`var`/`static` bindings initialized from `a.concat(b)` (and chained array-preserving methods `slice`, `filter`, `take`, `skip`, `drop`, `insert`, `reversed`, `sorted`, `sort_desc` on typed array globals/literals) retain their unsized `HirType::Array { element, size: None }` type instead of erasing to `TypeId::ANY`.
  - `src/compiler_rust/compiler/src/hir/lower/expr/inference.rs`: added `HirType::Array` handling for `concat` (returns unsized array) and `sum` (`F64` for `[f32]`/`[f64]`, `I64` otherwise) in `infer_type`.
  - `src/compiler_rust/compiler/src/hir/lower/expr/mod.rs`: added `"sum" if hir_args.is_empty() => Some(TypeId::ANY)` in the `is_any` builtin table so erased `any` receivers return `rt_array_sum`'s tagged `RuntimeValue` without forcing an `I64` mis-tag on float arrays.
  - `src/compiler_rust/compiler/src/codegen/instr/closures_structs.rs`, `src/compiler_rust/compiler/src/codegen/instr/calls.rs`, `src/compiler_rust/compiler/src/codegen/llvm/emitter.rs`, `src/compiler_rust/compiler/src/codegen/llvm/functions.rs`, `src/compiler_rust/compiler/src/codegen/llvm/functions/calls.rs`: mapped erased 0-arg `"sum"` to `"rt_array_sum"`.
  - `src/compiler_rust/compiler/tests/seed_jit_opt_list_p2.rs`: added `b1_f64_list_concat_sum_local_and_module_globals_and_erased` verifying interpreter & JIT parity across local unannotated `var k = a.concat(b)`, module-level `var k = a.concat(b)`, chained concat, and erased `any` receivers.

### Verification Evidence
- **Rust unit & integration tests:**
  - `cargo test -p simple-compiler --test seed_jit_opt_list_p2 b1_`: `1 passed; 0 failed`
  - `cargo test -p simple-compiler --test array_concat_chain`: `3 passed; 0 failed`
  - `cargo test -p simple-compiler --test float_array_sum_engine_parity`: `2 passed; 0 failed`
  - `cargo test -p simple-compiler --test unsigned_array_sum_engine_parity`: `2 passed; 0 failed`
- **SSpec passing paths (`--mode=interpreter --no-db`, with `SIMPLE_SEED_BIN` set to rebuilt seed, covering both interpreter and strict JIT `SIMPLE_EXECUTION_MODE=jit SIMPLE_JIT_STRICT_ALL=1`):**
  - Reproducer: `test/01_unit/compiler/seed/seed_jit_f64_list_sum_repro_spec.spl`: `executed=2 passed=2 failed=0`
  - Prevention: `test/01_unit/compiler/seed/seed_jit_f64_list_sum_prevention_spec.spl`: `executed=2 passed=2 failed=0`
  - Regression: `test/01_unit/bugs/seed_jit_second_concat_repro_spec.spl`: `executed=2 passed=2 failed=0`
  - Regression: `test/01_unit/bugs/seed_jit_second_concat_prevention_spec.spl`: `executed=2 passed=2 failed=0`

---

## Bug 2: `seed_jit_unwrap_or_evaluates_default_eagerly_2026-12-25`

### Language Decision
Confirmed **lazy**:
1. Pure-Simple self-hosted compiler (`src/compiler/50.mir/_MirLoweringExpr/method_calls_literals.spl:2200-2207`) explicitly lowers `unwrap_or` default expressions inside the `none` branch (`"lower the default expression lazily inside the none-branch (mirrors '??''s laziness)"`).
2. Rust seed interpreter (`src/compiler_rust/compiler/src/interpreter_method/special/types.rs:282,480`) skips evaluating `args[0]` on `Some` / `Ok`.
3. Rust seed HIR (`src/compiler_rust/compiler/src/hir/lower/expr/mod.rs:3972`) already lowered float optionals lazily (`"evaluates d lazily only on the None branch, matching the interpreter"`).

### Findings & Fix
- **Files modified:**
  - `src/compiler_rust/compiler/src/hir/lower/expr/mod.rs`: lowered `unwrap_or` lazily via `HirExprKind::If` (binding non-local receivers once via `HirExprKind::LetIn` `$unwrap_or_subject`) for `Result<T, E>` (branching on `rt_enum_check_variant` for `Ok`), `Option<T>` / `T?` (branching on `rt_is_some`, extracting via `rt_unwrap_or_self`), non-scalar slot-yielding array accessors, `nil` (direct default), and `any` (branching on `rt_is_some && !is_err` when no user type declares `unwrap_or`), coercing/boxing `default` to the target slot representation while leaving user-defined `unwrap_or` methods untouched.
  - `src/compiler_rust/compiler/src/interpreter_helpers/patterns.rs`: in `handle_method_call_with_self_update_inner`, short-circuited chained `unwrap_or` (such as `val a = xs.first().unwrap_or(f())`) so `args[0]` is evaluated only when `inner_result` is absent (`Nil`, `Option::None`, or `Result::Err`).
  - `src/compiler_rust/compiler/tests/seed_jit_opt_list_p2.rs`: added `b2_unwrap_or_lazy_for_accessors_optionals_and_results`, `b2_unwrap_or_default_that_aborts_is_not_run_when_present`, and `b2_unwrap_or_erased_any_and_user_method`.

### Verification Evidence
- **Rust unit & integration tests:**
  - `cargo test -p simple-compiler --test seed_jit_opt_list_p2 b2_`: `3 passed; 0 failed`
  - `cargo test -p simple-compiler --test array_accessor_places_jit`: `32 passed; 0 failed`
  - `cargo test -p simple-compiler --test optional_int_unwrap_expect_jit`: `3 passed; 0 failed`
  - `cargo test -p simple-compiler --test seed_jit_f64_option_exact_payload`: `8 passed; 0 failed`
  - `cargo test -p simple-compiler --test array_at_option`: `1 passed; 0 failed`
  - `cargo test -p simple-compiler --test dict_index_coalesce_jit`: `4 passed; 0 failed`
- **SSpec passing paths (`--mode=interpreter --no-db`, with `SIMPLE_SEED_BIN` set to rebuilt seed, covering both interpreter and strict JIT):**
  - Reproducer: `test/01_unit/compiler/seed/seed_jit_unwrap_or_lazy_repro_spec.spl`: `executed=2 passed=2 failed=0`
  - Prevention: `test/01_unit/compiler/seed/seed_jit_unwrap_or_lazy_prevention_spec.spl`: `executed=2 passed=2 failed=0`
  - Regression: `test/01_unit/compiler/qualified_result_option_no_import_spec.spl`: `executed=6 passed=6 failed=0`
  - Regression: `test/01_unit/bugs/seed_option_result_named_function_spec.spl`: `executed=1 passed=1 failed=0`
  - Additional probe check: `test/01_unit/compiler/codegen/probe_parse_family_option_jit.spl` (`27/27 PASS`, `PARSE_FAMILY_OPTION PROBE: ALL PASS` in both `interpreter` and `jit` modes).

---

## Bug 3: `seed_jit_is_some_on_unwrapped_optional_enum_element_2026-12-25`

### Findings & Fix
- **Files modified:**
  - `src/compiler_rust/compiler/src/hir/lower/expr/mod.rs`: at the top of `"unwrap"` lowering, detected `is_slot_yielding_array_accessor(&receiver)` whose element type is itself optional (`optional_inner(receiver.ty).is_some()` or `HirType::Enum { name: "Option", .. }`) and lowered it to `LetIn($opt_accessor_unwrap_subject = receiver)` -> `if rt_is_none($s): rt_unwrap_or_trap($s) else: $s` with result type `receiver.ty`. This keeps `val o = os.pop().unwrap()` typed as `Node?` (allowing `o.is_some()`, `o.is_none()`, `o.unwrap()`), preserves exact `f64?` `Some(0.1)` payloads without losing `RT_ENUM_FLAG_RAW_F64_PAYLOAD`, traps on empty array or `None` element, keeps `[Result<Node, text>].pop().unwrap()` unwrapping to `Node`, and keeps bare `[Node].pop().unwrap().is_some()` refused with `SPL-PAT-001`.
  - `src/compiler_rust/compiler/tests/seed_jit_opt_list_p2.rs`: added `b3_is_some_on_unwrapped_optional_enum_and_other_optional_elements`, `b3_f64_optional_element_pop_unwrap`, and `b3_non_optional_enum_list_still_refuses_is_some`.

### Verification Evidence
- **Rust unit & integration tests:**
  - `cargo test -p simple-compiler --test seed_jit_opt_list_p2 b3_`: `3 passed; 0 failed`
  - `cargo test -p simple-compiler --test pop_unwrap_checked`: `5 passed; 0 failed` (including `enum_list_unwrap_and_expect_keep_the_element_in_jit`)
- **SSpec passing paths (`--mode=interpreter --no-db`, with `SIMPLE_SEED_BIN` set to rebuilt seed, covering both interpreter and strict JIT):**
  - Reproducer: `test/01_unit/compiler/seed/seed_jit_optional_enum_pop_is_some_repro_spec.spl`: `executed=2 passed=2 failed=0`
  - Prevention: `test/01_unit/compiler/seed/seed_jit_optional_enum_pop_is_some_prevention_spec.spl`: `executed=2 passed=2 failed=0`
  - Regression: `test/01_unit/bugs/jit_option_presence_method_dispatch_spec.spl`: `executed=8 passed=8 failed=0`
  - Regression: `test/01_unit/bugs/native_unwrap_enum_receiver_spec.spl`: `executed=7 passed=7 failed=0`

---

## Tracker Close Evidence Mapping (for Single-Writer Closure)

- `seed_jit_f64_list_sum_without_annotation_not_found_2026-12-25`:
  `close_evidence reproducer=test/01_unit/compiler/seed/seed_jit_f64_list_sum_repro_spec.spl prevention=test/01_unit/compiler/seed/seed_jit_f64_list_sum_prevention_spec.spl`
- `seed_jit_unwrap_or_evaluates_default_eagerly_2026-12-25`:
  `close_evidence reproducer=test/01_unit/compiler/seed/seed_jit_unwrap_or_lazy_repro_spec.spl prevention=test/01_unit/compiler/seed/seed_jit_unwrap_or_lazy_prevention_spec.spl`
- `seed_jit_is_some_on_unwrapped_optional_enum_element_2026-12-25`:
  `close_evidence reproducer=test/01_unit/compiler/seed/seed_jit_optional_enum_pop_is_some_repro_spec.spl prevention=test/01_unit/compiler/seed/seed_jit_optional_enum_pop_is_some_prevention_spec.spl`
