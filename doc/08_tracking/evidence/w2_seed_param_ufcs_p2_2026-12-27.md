# W2 Rust-Seed Parameter & UFCS Mutability P2 Evidence Receipt (2026-12-27)

**Lane:** `W2-SEED-PARAM-UFCS-P2`
**Host:** Linux x86_64
**Base branch / SHA:** `origin/release/1.0.0` at `89855d7b43`
**Work branch:** `work/rel100-w2-seed-param-ufcs-p2-20261227`
**Tracker discipline:** Single-writer rule preserved (`doc/08_tracking/bug/bug_db.sdn` and `doc/08_tracking/bug/db/*.sdn` untouched).

---

## Summary & Recommended Dispositions

| Bug ID | Audit & Root Cause | Fix Applied | Recommended Disposition |
|--------|--------------------|-------------|-------------------------|
| `seed_plain_list_param_write_reaches_caller_2026-12-25` | Shard & linked bug doc (`doc/08_tracking/bug/seed_plain_list_param_write_reaches_caller_2026-12-25.md`) define a strict 4-step safety order: (1) lint + ratchet (both missed `sort_by`/`sort_by_key`), (2) migrate ~300 plain list params across 141 files (`scripts/check/plain_param_mutation_baseline.txt` still has 9,891 grandfathered sites; `todo 1217` open), (3) promote plain-param writes to compile error, (4) **only then** remove seed write-back so remaining unmigrated compiler/stdlib callers do not break silently. | Completed Step 1 lint/ratchet gap: added `"sort_by"` and `"sort_by_key"` to W1006 `hir_plain_is_container_mutator` (`src/compiler/35.semantics/lint/hir_frontend_diagnostics.spl`) and `COPS` + selftest (`scripts/check/check-plain-param-mutation-ratchet.shs`), plus W1006 & migrated-`mut` regression coverage. Deliberately preserved seed plain-list write-back per Step 4 safety constraint. | **STAYS BLOCKED** (on `todo 1217` whole-tree migration + compile-error promotion before Step 4 seed write-back removal) |
| `mut_number_parameter_not_written_back_2026-12-25` | Two halves: (A) **Rust seed**: `n: mut i64` parses as `Type::Capability { capability: ReferenceCapability::Exclusive, inner: i64 }`. HIR `borrowed_param_of_type` (`module_pass.rs:2051`) already included `Exclusive` so strict JIT wrote back `set(v)` and `set(xs[1])`, but the seed interpreter's `param_is_borrow_mut` (`function_exec.rs:3212`) only matched `PointerKind::BorrowMut` (`&mut T`), leaving `write_back_mutable_arguments` to only handle `ArgSource::Ident` for `n: mut i64` and silently drop `set(xs[1])`, `set(b.n)`, `set(o.inner.n)`, `set(n: xs[0])`, and method args. Also `write_back_borrow_arguments` re-resolved non-`&mut` places instead of reusing `arg_places` (risking double evaluation of `xs[next_idx()]`). (B) **Pure-Simple native**: `p = P(n: 5)` on `p: &mut P` still waits for Phase 3 pure-Simple compiler work (per shard investigation log). | Updated `param_is_borrow_mut` in `src/compiler_rust/compiler/src/interpreter_call/core/function_exec.rs` to match both `PointerKind::BorrowMut` and `ReferenceCapability::Exclusive`, updated `open_param_replacement_frame` to mark `Exclusive` struct params as `writes_back`, threaded pre-captured `arg_places: Option<&[Option<Place>]>` into `write_back_borrow_arguments` (reusing single-evaluated places + handling mixed named/positional args + refreshing unpromoted module globals), and updated all 5 callers (`function_exec.rs` x3, `interpreter_method/special/execution.rs` x2). | **MOVE TO VP** (Rust seed interpreter & strict JIT halves fully fixed and verified; pure-Simple native line `p = P(n: 5)` on `p: &mut P` remains gated on Phase 3 pure-Simple compiler work per shard log) |
| `ufcs_call_with_mut_reference_first_parameter_2026-12-25` | Language contract across `test/03_system/feature/usage/ufcs_spec.spl`, `src/compiler/35.semantics/resolve_strategies.spl` (`try_ufcs`), and `doc/08_tracking/bug/seed_ufcs_free_me_receiver_write_dropped_2026-12-15.md` is that UFCS `n.inc()` is `inc(n)` (instance > trait > free fn) and writes back a mutating receiver. **Interpreter**: `exec_ufcs_function_with_values` did not include `param_is_borrow_mut(first)`, and `evaluate_method_call_with_self_update` only preserved UFCS `updated_recv` for `Value::Object`, discarding it for non-object receivers (`i64`, `f64`, `bool`, `text`, etc.). **JIT**: `module_pass.rs:3119` did not peel `&mut`/`mut` via `signature_param_type` when recording `local_free_fn_ufcs_sigs`, and `ufcs_local_free_fn_callee` (`hir/lower/expr/mod.rs:3064`) only permitted `HirType::Struct` receivers, so `n.inc()` fell through to unresolved `Function 'i64.inc' not found`. | **Interpreter**: included `param_is_borrow_mut(first)` (with `peel_borrow_mut`) in `exec_ufcs_function_with_values`, factored `evaluate_method_call_inner` with `ufcs_updated_recv: Option<&mut Option<Value>>` in `interpreter_method/mod.rs`, and returned `ufcs_updated_recv` from `evaluate_method_call_with_self_update`. **JIT**: used `self.signature_param_type(f.params[0].ty.as_ref())` in `module_pass.rs`, extended `ufcs_local_free_fn_callee` and `ufcs_free_fn_return_type` in `hir/lower/expr/mod.rs` to primitive/enum/collection receivers with `is_builtin_method_for_ufcs_guard`, `lookup_method_return_type_inner == TypeId::ANY`, and `first_param_ty != TypeId::ANY` guards so builtin methods (`abs`, `len`, `to_hex`, etc.) are never shadowed. | **CLOSE** |

---

## Bug 1: `seed_plain_list_param_write_reaches_caller_2026-12-25`

### Audit & Findings
- Verified `scripts/check/plain_param_mutation_baseline.txt` still contains **9,891** grandfathered plain-parameter mutation sites, and `sh scripts/check/check-plain-param-mutation-ratchet.shs` exits `1` (with `todo 1217` still open).
- Removing Rust-seed plain-list write-back before completing Steps 1–3 would silently break ~300 unmigrated compiler/stdlib call sites across `src/lib`, `src/compiler`, and `src/app`, violating Step 4 of `doc/08_tracking/bug/seed_plain_list_param_write_reaches_caller_2026-12-25.md`.
- Closed the documented Step 1 lint/ratchet omission (`both miss sort_by`):
  - `src/compiler/35.semantics/lint/hir_frontend_diagnostics.spl`: added `"sort_by"` and `"sort_by_key"` to `hir_plain_is_container_mutator`.
  - `scripts/check/check-plain-param-mutation-ratchet.shs`: added `sort_by` and `sort_by_key` to `COPS` and added `container-op:.sort_by|1` coverage to `--selftest` (`PASS — selftest 13 fixture(s)`).
  - `test/01_unit/compiler/lint/frontend_diag/plain_param_mutation_spec.spl` and `test/01_unit/compiler/semantics/struct_param_mutation_decision_prevention_spec.spl`: added `sort_by` and `sort_by_key` W1006 assertions.

### Verification Evidence
- **Ratchet selftest:** `sh scripts/check/check-plain-param-mutation-ratchet.shs --selftest`: `PASS — selftest 13 fixture(s)`
- **Rust unit/integration test:** `cargo test -p simple-compiler --test seed_param_ufcs_p2 b1_`: `1 passed; 0 failed` (`b1_migrated_mut_list_param_writes_back_both_engines` confirms migrated `mut xs: [i64]` writes back on both interpreter and JIT)
- **Distinct existing `_spec.spl` passing paths (rebuilt seed, `--mode=interpreter --no-db`):**
  - `test/01_unit/compiler/90.tools/list_param_writers_spec.spl`: `executed=2 passed=2 failed=0`
  - `test/01_unit/compiler/lint/frontend_diag/plain_param_mutation_spec.spl`: `executed=5 passed=5 failed=0`
  - `test/01_unit/compiler/semantics/struct_param_mutation_decision_prevention_spec.spl`: `executed=2 passed=2 failed=0`

---

## Bug 2: `mut_number_parameter_not_written_back_2026-12-25`

### Findings & Fix
- **Files modified:**
  - `src/compiler_rust/compiler/src/interpreter_call/core/function_exec.rs`:
    - Extended `param_is_borrow_mut` to match `Type::Capability { capability: ReferenceCapability::Exclusive, .. }` (`n: mut T`) alongside `Type::Pointer { kind: PointerKind::BorrowMut, .. }` (`n: &mut T`), matching HIR `borrowed_param_of_type`.
    - Updated `open_param_replacement_frame` so `is_exclusive_capability(p.ty.as_ref())` marks value-type struct parameters as `writes_back = true`.
    - Threaded `arg_places: Option<&[Option<Place>]>` into `write_back_borrow_arguments`, reusing pre-captured places (guaranteeing single evaluation for indexed expressions like `set(xs[next_idx()])`), skipping named-claimed params when advancing `positional_idx`, and refreshing unpromoted module globals before `write_place`.
  - `src/compiler_rust/compiler/src/interpreter_method/special/execution.rs`: passed `None` for `arg_places` at both method-call `write_back_borrow_arguments` sites.
  - `src/compiler_rust/compiler/tests/seed_param_ufcs_p2.rs`: added `b2_mut_i64_param_writes_back_to_var_and_list_element`, `b2_mut_scalar_param_writes_back_to_fields_globals_named_and_single_eval_index`, and binding-position `mut n: i64` non-writeback contract assertions (verified on both interpreter and JIT).
- **Pure-Simple native half status:** Verified `W-MUT-PARAM-REPLACE` still fires on `mut_reference_replaced.spl` for self-hosted compiler output; per shard log, the pure-Simple native repair for `p = P(n: 5)` on `p: &mut P` awaits Phase 3 compiler work.

### Verification Evidence
- **Rust unit & integration tests:**
  - `cargo test -p simple-compiler --test seed_param_ufcs_p2 b2_`: `2 passed; 0 failed` (plus binding-`mut` contract in `b3_ufcs_builtin_priority_not_stolen_and_binding_mut_scalar_contract`)
  - `cargo test -p simple-compiler --test interpreter_mut_reference_fields`: `3 passed; 0 failed`
  - `cargo test -p simple-compiler --test call_arg_single_evaluation`: `13 passed; 0 failed`
  - `cargo test -p simple-compiler --test interpreter_generic_fn_class_arg`: `31 passed; 0 failed`
  - `cargo test -p simple-compiler --test interpreter_module_var_mut_array_param_write_back`: `3 passed; 0 failed`
  - `cargo test -p simple-compiler --test interpreter_mut_u8_array_param_write_back`: `2 passed; 0 failed`
- **Parity fixture (`test/fixtures/compiler/param_write/mut_reference_replaced.spl` vs `.txt`):**
  - Interpreter (`SIMPLE_EXECUTION_MODE=interpreter`): `INTERP_PARITY_OK` (exact match)
  - Strict JIT (`SIMPLE_EXECUTION_MODE=jit SIMPLE_JIT_STRICT_ALL=1`): `JIT_PARITY_OK` (exact match)
- **Distinct `_spec.spl` passing paths (`--mode=interpreter --no-db`, with `SIMPLE_SEED_BIN` set to rebuilt seed, exercising both interpreter and strict JIT):**
  - Reproducer: `test/01_unit/compiler/seed/seed_mut_number_param_writeback_repro_spec.spl`: `executed=2 passed=2 failed=0`
  - Prevention: `test/01_unit/compiler/seed/seed_mut_number_param_writeback_prevention_spec.spl`: `executed=2 passed=2 failed=0`
  - Existing regression: `test/01_unit/bugs/seed_mut_reference_struct_fields_spec.spl`: `executed=15 passed=15 failed=0`

---

## Bug 3: `ufcs_call_with_mut_reference_first_parameter_2026-12-25`

### Findings & Fix
- **Files modified:**
  - `src/compiler_rust/compiler/src/interpreter_call/core/function_exec.rs`: updated `exec_ufcs_function_with_values` so `writes_back` includes `param_is_borrow_mut(first)` (covering both `&mut T` and `mut T` capability params) and peels any `Value::BorrowMut` wrapper before returning `updated_recv`.
  - `src/compiler_rust/compiler/src/interpreter_method/mod.rs`: factored `evaluate_method_call_inner` with `ufcs_updated_recv: Option<&mut Option<Value>>` so `evaluate_method_call_with_self_update` preserves UFCS receiver updates on non-object receivers (`i64`, `f64`, `bool`, `text`, etc.) without altering method > trait > UFCS priority.
  - `src/compiler_rust/compiler/src/hir/lower/module_lowering/module_pass.rs`: changed `local_free_fn_ufcs_sigs` first-parameter extraction from `resolve_type_opt(&f.params[0].ty)` to `self.signature_param_type(f.params[0].ty.as_ref())` so `&mut T` and `mut T` peel to `T` (matching `import_loader.rs`).
  - `src/compiler_rust/compiler/src/hir/lower/expr/mod.rs`: added `is_builtin_method_for_ufcs_guard` and extended `ufcs_local_free_fn_callee` / `ufcs_free_fn_return_type` to primitive, non-Option/Result enum, array, and dict receivers when the method is not a builtin/impl/trait method and the callee's first parameter is a concrete matching type (`first_param_ty != TypeId::ANY`). Lowering `n.inc()` to `inc(n)` automatically invokes `write_back_borrowed_args` for variables, list elements, struct fields, nested fields, and module globals.
  - `src/compiler_rust/compiler/tests/seed_param_ufcs_p2.rs`: added `b3_ufcs_mut_ref_first_param_repro`, `b3_ufcs_mut_ref_and_mut_cap_places_extra_args_and_builtins`, and `b3_ufcs_builtin_priority_not_stolen_and_binding_mut_scalar_contract`.

### Verification Evidence
- **Rust unit & integration tests:**
  - `cargo test -p simple-compiler --test seed_param_ufcs_p2 b3_`: `3 passed; 0 failed`
  - `cargo test -p simple-compiler --lib -- ufcs borrowed_param mut_param_write`: `16 passed; 0 failed`
  - `cargo test -p simple-compiler --test seed_jit_opt_list_p2`: `7 passed; 0 failed`
- **Distinct `_spec.spl` passing paths (`--mode=interpreter --no-db`, with `SIMPLE_SEED_BIN` set to rebuilt seed, exercising both interpreter and strict JIT):**
  - Reproducer: `test/01_unit/compiler/seed/seed_ufcs_mut_ref_first_param_repro_spec.spl`: `executed=2 passed=2 failed=0`
  - Prevention: `test/01_unit/compiler/seed/seed_ufcs_mut_ref_first_param_prevention_spec.spl`: `executed=2 passed=2 failed=0`
  - Existing regression: `test/01_unit/compiler/backend/seed_me_writeback_followups_spec.spl`: `executed=39 passed=39 failed=0`
  - Existing regression: `test/03_system/interpreter/interp_dispatch_77_ufcs_spec.spl`: `executed=4 passed=4 failed=0`

---

## Tracker Close Evidence Mapping (for Single-Writer Closure)

- `seed_plain_list_param_write_reaches_caller_2026-12-25` (**STAYS BLOCKED** on `todo 1217`; Step 1 lint/ratchet evidence):
  `test/01_unit/compiler/lint/frontend_diag/plain_param_mutation_spec.spl`, `test/01_unit/compiler/semantics/struct_param_mutation_decision_prevention_spec.spl`, `test/01_unit/compiler/90.tools/list_param_writers_spec.spl`
- `mut_number_parameter_not_written_back_2026-12-25` (**MOVE TO VP** — Rust seed fixed; pure-Simple native `&mut P` whole-assign awaits Phase 3):
  `close_evidence reproducer=test/01_unit/compiler/seed/seed_mut_number_param_writeback_repro_spec.spl prevention=test/01_unit/compiler/seed/seed_mut_number_param_writeback_prevention_spec.spl`
- `ufcs_call_with_mut_reference_first_parameter_2026-12-25` (**CLOSE**):
  `close_evidence reproducer=test/01_unit/compiler/seed/seed_ufcs_mut_ref_first_param_repro_spec.spl prevention=test/01_unit/compiler/seed/seed_ufcs_mut_ref_first_param_prevention_spec.spl`
