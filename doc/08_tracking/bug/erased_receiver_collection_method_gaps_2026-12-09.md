# Erased receiver: collection methods still wrong on compiled lanes

Status: CLOSED (P1)
Prior Status: FIXED 2026-12-11 (items 1-5 closed), P1 (db row `BUG-ERASED-RECEIVER-COLLECTION-METHOD-GAPS-20261209`).
Closed 2026-12-21 on tip-rebuilt Rust seed (`b85c5cfd21cb5af6d010806dcedfbfe85bd34b2d4868b7bc4d04e74952c36d6e`, `doc/08_tracking/evidence/wave_e1_jit_vp_closures_2026-12-21.md`). Phase 0 Cargo `erased_receiver_owner_dispatch` 10/10 PASS; all 4 documented live cases strict Cranelift JIT (`jit=true`) == interpreter (`jit=false`); `text_method_erased_receiver_parity_spec.spl` 27/27 PASS and `erased_receiver_index_of_bind_spec.spl` 3/3 PASS. (`field_index_erased_receiver_spec.spl` failed 0/1 due to unrelated `--threads 1` worker-pool refusal in its `native-build` harness.)
Found 2026-12-09 next to the fixes in
`erased_receiver_class_get_routed_to_rt_get_2026-12-09.md` and
`compiled_compound_add_assign_untyped_rhs_tagged_2026-12-09.md`. All three
cases are wrong at base `5cb28930357` and after that fix; none is a regression.

1. FIXED 2026-12-11: Summing an erased array `get` (interpreter 72,
   JIT/Cranelift garbage that changes run to run; with no class in the module
   too):

```simple
fn sum_get(b, n: i64) -> i64:
    var s = 0
    var i = 0
    while i < n:
        s = s + b.get(i % 8)
        i = i + 1
    s

fn main():
    print "arr={sum_get([1, 2, 3, 4, 5, 6, 7, 8], 16)}"
```

   Root cause: on an array receiver, `rt_get` returns a boxed `Option::Some(elem)`
   (`RuntimeEnum` heap pointer) via `rt_array_at`, whereas dict/tuple/text return
   the flat element (or `nil`). On an erased (`ANY`) receiver the call is not
   typed `T?`, so `s + b.get(i % 8)` passed `Some(elem)` straight to `rt_any_add`,
   which added its shifted heap pointer address (ASLR-varying garbage).
   Fix: `mir/lower/lowering_expr_method.rs` (`lower_erased_collection_fallback`)
   unwraps one Option layer with `rt_unwrap_or_self` after `rt_get` on the erased
   `ANY`-receiver path (leaving typed `[T].get` untouched), producing the flat
   tagged value (`elem` / `nil`) that matches the interpreter across arithmetic,
   `==`, `match Some`/`None`, `??`, and `.unwrap()`. Also repairs the pre-existing
   failing `erased_scalar_boundary_jit::erased_ints_reach_typed_i64_params_untagged`.

2. FIXED 2026-12-11: `contains` / `find` (and other builtin-collection method
   names) on an erased receiver holding a class that declares them: generalized
   `lowering_expr_method.rs` from `get`-only to any erased-receiver method call
   (`recv_type_name.is_none() && receiver_local_ty.unwrap_or(receiver.ty) == TypeId::ANY`)
   with registered instance owners, reading `rt_struct_type_id` once before the
   builtin/static fallback and converting each branch to the call's HIR result
   representation (`BOOL`, `I64`, `ANY`, or `VOID`). When an unannotated/Any
   receiver calls a builtin-collection method whose return type disagrees with a
   user class's declared method (`BoolFinder.find -> bool` vs builtin `find -> i64`),
   HIR types the call `ANY` and MIR boxes both the user owner and builtin fallback
   into `ANY`.

3. FIXED 2026-12-11: With a trait declaring `get` (or any other builtin-collection
   method) in the module, an erased array/dict/tuple/text receiver now branches on
   `rt_struct_type_id(recv) == 0` into `lower_erased_collection_fallback`
   (`rt_get` + `rt_unwrap_or_self`, `rt_contains`, or builtin `MethodCallStatic`)
   instead of taking `MethodCallVirtual` (even when no non-implementing user class
   exists in the module), while `actual_id != 0` tests non-implementing class
   owners inline and sends misses (trait implementers) to `MethodCallVirtual`.

4. FIXED 2026-12-11: With a trait declaring `get -> i64` (or any method) in the
   module, `hir/lower/expr/mod.rs` (`is_unannotated_erased_receiver`) now
   distinguishes unannotated parameters / explicit `Any` locals from declared
   trait-typed receivers (`x: Trait`, `Trait?`, trait-typed fields, and calls
   returning a trait — preserving `agreed_trait_method_return_type` for
   `ScreenHost.size() -> (i32, i32)`, `RenderBackend.read_pixels() -> [u32]`, and
   `MouseEvent?`). Unannotated erased calls that are polymorphic (`get`) or have
   any owner disagreeing on return type are typed `TypeId::ANY`; MIR sets
   `chain_result_ty = TypeId::ANY`, includes all non-implementing class owners
   regardless of return type (`-> text`, `-> f64`, etc.), and boxes the
   `MethodCallVirtual` result into `TypeId::ANY` before joining the chain.

5. CLOSED 2026-12-09: the erased-receiver dispatch now reads
   `rt_struct_type_id` once and compares inline (owner: designed-C-only
   row), so a MISS pays one registry read whatever the owner count; cost
   table in `erased_receiver_class_get_routed_to_rt_get_2026-12-09.md`.

Regression tests:
- `src/compiler_rust/compiler/src/mir/lower/tests/erased_receiver_owner_dispatch.rs`
- `src/compiler_rust/compiler/tests/seed_jit_untyped_assign_class_get.rs`
- `src/compiler_rust/compiler/tests/erased_receiver_user_method_shadowed_by_builtin_jit.rs`
- `src/compiler_rust/compiler/tests/erased_scalar_boundary_jit.rs`
