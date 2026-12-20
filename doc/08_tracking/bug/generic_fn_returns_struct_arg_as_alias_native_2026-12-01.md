# Generic fn returning its struct argument returns an alias (seed native)

- **Status:** fixed in the Rust seed (JIT + native) 2026-12-01, branch
  `work/fix-generic-struct-arg-alias-20261201`; callee-internal `pair<T>` fixed
  2026-12-05 (per-struct instantiation); pure-Simple twin (design note only, not ported) and the unregistered
  nothing else
  open (see "Remaining")
- **Found:** 2026-12-01, while working on
  `native_struct_arg_per_call_leak_2026-12-01.md` (Part 2)
- **Lane:** Rust seed, `compile --native` (cranelift), default and
  `--opt-level aggressive`
- **Severity:** value-semantics violation (silent wrong result)

## Reproducer

```simple
struct Memo:
    length: i64

fn gen<T>(x: T) -> T:
    x

fn concrete(x: Memo) -> Memo:
    x

fn main():
    var a = Memo(length: 1)
    val g = gen(a)
    val c = concrete(a)
    a.length = 11
    print "gen.length={g.length} concrete.length={c.length} a.length={a.length}"
```

Expected: `gen.length=1 concrete.length=1 a.length=11`

Actual (seed base `2b4cc792de4`, and with the free-on-exit change on top):
`gen.length=11 concrete.length=1 a.length=11`

`g` shares storage with `a`. The concrete function copies; the generic one
does not.

## Where to look

The site-J entry copy, `copy_param_if_value_type`
(`src/compiler_rust/compiler/src/mir/lower/lowering_core.rs`), copies only when
`type_value_kinds` names the parameter's type as a value type. A parameter
typed `T` does not resolve to `Memo` there, so no copy is made and `return x`
hands back the caller's pointer. Not yet confirmed whether the seed lowers one
erased body for `gen` or a per-instantiation body that still carries `T`.

## Diagnosis (2026-12-01)

- The tree interpreter was already right: it copies every value-type argument
  at bind (`interpreter_call/core/arg_binding.rs`, `copy_value_type_params`),
  whatever the declared parameter type.
- JIT (`SIMPLE_EXECUTION_MODE=jit`/`cranelift`) and native share MIR lowering
  and both aliased. The seed lowers ONE erased body: `T` is `TypeId::ANY` in
  HIR, and `specialize_named_call` does not specialize a plain `gen(a)` (no
  generic args, no bounds), so the copy decision runs with the type unknown,
  and a specialized body keeps `param.ty == ANY` too.
- Generic METHODS (`Holder<T>.put(x: T)`, `Plain.pick<U>(x: U)`) aliased the
  same way.

## Fix

Copy at the call site, where the argument type is known:
`copy_struct_args_for_erased_params` (`mir/lower/lowering_core.rs`), called
from the direct-call arm (`lowering_expr_call.rs`, non-extern callees only) and
from `box_method_args_for_any_params` (`lowering_expr_method.rs`). It applies
the callee's site-J rules: only a parameter declared with one of the callee's
type parameters (`type_name_hint` in `generic_params`, which includes an
impl/class `T`), never a `mut` parameter, not when the callee body leaves the
copy unobservable (`struct_param_is_read_only_leaf`, #13342), and
`copy_if_value_type` declines class/scalar/text. Externs are untouched (no copy
into `rt_*` `any` slots); a name with co-compiled duplicate definitions
(`private_dup_overloads`) is declined, because `hir_functions_by_name` holds
only one of them.

Probe (`gen`, `gen(gen(a))`, generic `stash` into `[T]`, mutate the result,
class, int, text; generic class method, generic method, static generic method,
generic fn imported from another file), base `ddc4fb5e8ba3` -> fixed
`7863309d5b74` (seed sha256 prefixes):

| lane | base | fixed |
|---|---|---|
| interpret | `gen=1 nested=1 arr0=1`, `g2=22 a=11`, `put=1 ident=1 generic-method=1` | same |
| jit | `gen=11 nested=11 arr0=11`, `g2=22 a=22`, `put=11 ident=11 generic-method=11` | matches interpret |
| native | as jit | matches interpret |

Class stays reference (`gb=5 b=5`), int/text unchanged on every lane. The
imported generic (`use lib_gen.{xgen}`) went `gen=11` -> `gen=1` on JIT and
native.

Cost: the copy is the same one a concrete parameter gets. 1M calls of
`fn relay<T>(x: T) -> T: x` (`--native`): base 0.00 s / 1.9 MB (it aliased),
fixed 0.23-0.36 s / 73.5 MB; the concrete `fn relay(x: Memo) -> Memo: x`
measures 0.27-0.36 s / 73.4 MB on BOTH seeds. The 72 MB is the pre-existing
unfreed escaping site-J copy (returned, so #13383 does not free it), now
reached by the generic path too; it is not a new leak class.
(Lane T, 2026-12-01: the CONCRETE `relay` result is now freed by its caller when
the caller drops it or only reads fields of it -- 73 MB -> 1.5 MB; see
`native_struct_arg_per_call_leak_2026-12-01.md`. Generic callees are not
admitted by that proof, so this generic cost is unchanged.)
Seed test: `compiler/tests/generic_struct_arg_value_semantics_jit.rs` (the
same program run through the base seed in JIT mode stops at case 1; the
interpreter returns 0 on both).

Cross-language suite (17 workloads, `bench.spl` compiled `--native` by each
seed): the disassembly of all 17 workload binaries is byte-identical between
the base and the final fixed seed (no workload passes a struct to a generic
parameter), so the change cannot move their time or RSS; 5 alternating timed
runs (earlier fix build, loaded host) showed only noise. Checksums identical
for the 16 that complete. `tcp_echo_loopback` does not complete on either
seed: through the real runner (`run_suite.shs --only tcp_echo_loopback`) the
Simple native binary hung on BOTH (base > 380 s, fixed > 180 s, then killed,
`exit_143`), with identical disassembly -- pre-existing, not this change.

`check-seed-builds-push.shs origin/release/1.0.0..HEAD`: PASS (bin + test +
vulkan-feature targets compile, bin links).

Seed tests (`cargo test --release -p simple-compiler`): the new file 2/2,
`class_identity_kind_propagation` 32/32, `--lib mir::lower` 707 passed and 1
failed, `deref_assignment_after_multiline_call_lowers_to_mir`, which fails in
the PARSER (`UnexpectedToken expected expression found Assign`, before MIR
lowering runs), so this change cannot reach it; not re-run on the base seed.
(2026-12-03: stale test fixture, bare same-indent `*p = s` after the owner
decision of 2026-11-29; fixed, see
`deref_assign_after_multiline_call_parsed_as_multiply_2026-09-01.md`
§ "Superseded 2026-11-29".)

## Remaining

- **Callee-internal duplication of a `T` value.** `fn pair<T>(x: T) -> [T]:
  [x, x]` then `pr[0].length = 33` gives `pair1=1` in the interpreter but
  `pair1=33` on JIT/native: the two elements alias each other. The caller-side
  copy cannot reach this; the array-literal / bind copy sites inside the erased
  body see only `ANY`. Needs a runtime-kind copy or real instantiation.
  **Phase 1 finding (2026-12-04, owner direction: monomorphize T, share when
  safe).** Probe with seed `cargo-target-lcopy2`: the CONCRETE twin
  `fn pairc(x: Memo) -> [Memo]: [x, x]` ALSO gives `pair1=33` on JIT
  (interpreter 1). So the root cause is not (only) erasure: the array-literal
  lowering, `lower_array_expr` (`mir/lower/lowering_expr_collection.rs:142`),
  never calls `copy_if_value_type`, so a struct local used twice in one
  literal stores the same pointer twice. Monomorphizing T alone would not fix
  `pair`.
  What exists: per-instantiation lowering IS present --
  `queue_specialization` / `pending_specializations`
  (`lowering_core.rs:4012-4046`, drained at `:3267`, base fn re-lowered as
  `name$__spec_N` with `active_type_param_targets`). But (1) it is requested
  only by `specialize_named_call` (`:4050`) when explicit generic args,
  bounds, const generics or local overrides exist -- a plain `pair(a)` returns
  the base name (`should_specialize` false, `:4120`); (2) the specialized body
  keeps `param.ty == ANY` and every body `HirExpr.ty == ANY`, since
  `type_targets` is consulted only for `T.method` resolution (`:4225`), so
  `copy_param_if_value_type` (`:1492`) and the static lend/bind plans still
  see ANY.
  **Update 2026-12-04:** item (a) below is DONE in the seed (`lower_array_expr`
  copies a value struct read from a named place; concrete `pairc` and `[a, a]`
  now match the interpreter on JIT and native; `pair<T>` still aliases). Live
  blocks `pairc` x 100,000 native: 300,134 -> 400,074 (+1 per call). The last
  mention of a by-value param in a returned literal moves the entry copy
  (`array_literal_param_moves`; bare mention is an escape for
  `param_copy_exit_plan`, so no exit free of the moved block). The remaining +1
  is the second element block the correct semantics requires; arrays never free
  their elements (not added: elements may alias elsewhere). Local `[a, a]` in a
  non-return position still copies every mention.
  Tuple and struct-init sites were probed and have no gap (site F; bind copies).
  **Update 2026-12-05 (owner direction: monomorphize T, share where safe) --
  DONE for value-struct `T`.** (b) + (c) landed without touching the type
  checker or the shared HIR:
  - `specialize_named_call` (`lowering_core.rs`) infers `T` from the argument's
    static type for a plain call, only when it is a value struct
    (`copies_as_value_struct`) bound to a non-`mut` parameter declared `T`
    whose body keeps an entry copy (`site_j_keeps_entry_copy`). The key is
    exactly (fn, struct `T`), so `name$__spec_N` is deterministic and
    deduplicated; two struct types give two specializations; i64/f64/text/
    class/ANY/unknown and generic bounds/const generics keep their old paths.
    Free fns only (no `self`), not co-compiled duplicates, not a name with a
    borrow summary.
  - The drain of `pending_specializations` clones the base HIR (it already did)
    and `generic_type_subst.rs` retypes the `T` params and every `Local(i)`
    read of them (and `[elem]` literals / the return type when the result is a
    fresh array) in that CLONE; lambda bodies are not descended. So
    `copy_param_if_value_type`, `param_copy_exit_plan`, the `[x, x]` place copy
    + last-use move and the fresh-array summaries see the concrete struct.
  - The call-site generic-param copy is skipped for a callee that is such a
    specialization (`specialization_targets`), so the entry copy is the only
    copy. `generic_struct_arg_value_semantics_jit` now counts the copy in the
    specialization.
  - Caller side (`generic_instantiate.rs`): a single-assignment `val r = g(a)`
    whose specialization is a fresh-array function types `r` `[Struct]` in a
    clone of the caller, so the existing fresh-array release (#14275) frees the
    result. Needs `[Struct]` to be registered in the module's type registry.
  Evidence: interpreter-vs-JIT parity (`driver/tests/jit_error_paths_parity.rs`
  `generic_*`, red before: `p1=33`, `p2=33`, `a=40`), MIR specs
  (`compiler/tests/generic_struct_specialization.rs`). Live blocks `pair` x
  100,000 native (`LD_PRELOAD` shim, `MALLOC_CHECK_=3` clean): base 300,134
  (and wrong values) -> 11, identical to `pairc` (11). The #14275 escape matrix
  with `pair<T>` equals the concrete twin (7,881 live, 15,092 allocs, 7,211
  frees). HIR lowering registers `[S]` per value struct only in a module with
  a generic fn returning `[T]` (`ensure_struct_array_types`, module_pass.rs) so
  MIR can type the instantiated result. Bound locals (`val y = x`) of a
  substituted value are retyped too. Extra cost: a generic body that binds or
  stores its struct param now makes the one copy the concrete twin makes.
  Result shapes other than a bound/discarded call (returned, pushed, passed
  on) keep the erased typing. The pure-Simple twin has no instantiation
  (Stage 2 not run).
  Smallest viable slice (historical, superseded above): (a) in
  `lower_array_expr` (and tuple/struct-init/call-arg sites likewise) copy a
  struct-typed LOCAL operand when it is used again later in the literal and
  move on last use -- fixes the concrete case, independent of generics, ~1
  file plus param_copy plan interplay; (b) infer T from argument types in
  `specialize_named_call` for plain calls (arg `expr.ty` -> param
  `type_name_hint` in `generic_params`) only when the arg is a value struct,
  so i64/f64/text/class keep the single erased body; (c) when lowering a
  `$__spec_N` body, substitute `active_type_param_targets` into `param.ty`,
  the return type and body `HirExpr.ty` (a HIR-tree type-substitution walk;
  none exists for MIR lowering today), and drop the call-site copy for such
  calls so the entry copy is the only one. (b)+(c) are a new pass plus
  call-site/entry-copy coordination across `lowering_core.rs`,
  `lowering_expr_call.rs`, `lowering_expr_method.rs` and the pure-Simple twin;
  est. 600-1000 lines plus Stage 2. Recommended order: do (a) first as its own
  bug (it is wrong for concrete types today).
- **`any`, unannotated and closure parameters -- CLOSED statically 2026-12-05
  (owner: no struct header word / runtime-kind copy ABI).** All three were
  "JIT/native alias, interpreter copies"; each is now settled where the type is
  statically known, never by a runtime kind test:
  1. **Unannotated param** (`fn ident_u(x): x`) is an implicit type variable:
     `param_target_key` (`mir/lower/generic_type_subst.rs`) keys it `$name`, so
     `infer_value_struct_targets` / `struct_param_types` treat it exactly like
     `x: T` and a value-struct argument goes through the existing
     `$__spec_N` path (entry copy in the specialization). i64/f64/text/class/
     unknown arguments keep the one erased body. `ident_u(a)` mutated through
     the result and `set_len_u(a)` now leave `a` alone.
  2. **Closure / indirect call** (`val f = \x: x; f(b)`): at an indirect call
     whose signature is not declared (a lambda local) or whose slot is ANY, a
     value-struct argument is snapshotted at the call site
     (`copy_if_value_type`, `lowering_expr_call.rs`). Class/int/text and
     declared-typed slots are untouched. Cost: the copy is owned by nobody
     (+1 block per call, documented leak) EXCEPT the safe case below. Not covered: a `fn` value called by global name
     (`function_value_globals` arm) and a closure stored in a field/element
     called as a method.
     **Snapshot freed (2026-12-05, seed):** `returned_struct_free::plan_closure_snapshot_frees`
     plans a free of the call-site copy, with its deep-copied inner blocks, right
     after the indirect call when (a) the callee is a local bound by ONE `Let` to
     a lambda and every other mention of it is the callee of a call (never
     reassigned, passed, stored or captured), (b) the lambda parameter at that
     position is only read through scalar field chains and never escapes
     (`local_escapes_except` + `mentions_are_scalar_field_reads`), and (c) the
     call yields a raw scalar. `val f = \x: x.length; f(b)` x100k: 100,013 -> 13
     live blocks (LD_PRELOAD shim, `native-build`, 0 unknown frees, seed
     `c1194f0ecb50ecf9` before, `e2aaae944dc7917b` after; `MALLOC_CHECK_=3`
     clean). Still +1 per call (documented leak): a lambda that returns, stores,
     captures or passes the parameter, a reassigned or passed `f`, a non-scalar
     result, a callee that is not a local lambda (a parameter, field, element or
     global `fn` value), and a function with suspension or transient-scope
     control. Tests: `compiler/tests/closure_call_copy_free.rs` (MIR free counts,
     positives and six negatives) and `jit_error_paths_parity.rs`
     `closure_snapshot_free_keeps_value_semantics`.
     **Widened (2026-12-05, `work/seed-closure-leak2-20261205`):** (c) is dropped:
     a parameter read only through scalar chains cannot be held by any result,
     so a non-scalar result frees the snapshot too. `val f = \x: x` hands the
     snapshot to the result (`closure_result_calls`): a `val c = f(b)` that never
     escapes and is read only through scalars, or a discarded call, frees it
     (deep inner included) through the bind-copy release, confirmed in lowering
     only when the snapshot was really made (`closure_owned_results`, the slot
     may be `ANY`, so the snapshot's type is recorded). The argument of such a
     call no longer escapes (`closure_arg_exempt`), so a struct literal / fresh
     local or a by-value parameter's entry copy passed to it is released too.
     Fixed with it: `emit_param_copy_frees` patched EVERY `Return` block,
     including lambda / generator / future / actor bodies lowered inline and
     outlined later, so the outlined body freed through the parent's registers
     (seen as `rejected invalid array handle` from `rt_array_get`); those blocks
     are now skipped. x100k (`live.so`, `native-build`, `MALLOC_CHECK_=3
     MALLOC_PERTURB_=165`, 0 bad frees, values correct): local `\x: x` 300,133 ->
     100,133; param `\x: x` 300,141 -> 100,141; mixed probe 1,100,141 -> 500,141.
     Still open: the closure object of `val f = \..` (1 block per creation, never
     freed), and the struct a closure builds and returns (`\x: Memo(..)`).
  3. **`any` param** (`fn set_len(x: any)`) in SAFE code: a call that passes a
     value struct to an `any`-declared slot is a compile error
     `E-ANY-VALUE-STRUCT` (HIR `lower_call`, next to the None-to-non-optional
     check; same-module/flattened-unit callees, free fns). Inside `unsafe` the
     old aliasing stays by contract. `SIMPLE_ANY_VALUE_STRUCT=warn` downgrades
     it to a warning. In non-strict JIT the error makes the module fall back to
     the interpreter (which copies), so no wrong result either way.
  Break count for the error in `src/`: 0 sites found. Whole-tree lowering is
  not reachable from the seed (`compile` stops on unrelated semantic errors;
  `native-build` lowers per module so a cross-module `any` callee is not seen),
  so this is a lower bound: `any`-param declarations are 437 in 81 files
  (420 free fns, 17 methods; 77 json, 63 yaml, 54 spipe_knowledge, 40 itf, ...
  value-node helpers, not struct consumers), the warning mode printed 0 hits
  over the `compile`/`native-build` runs of cli main, bootstrap_main, mcp main,
  test_runner_main, native_build_main, lsp main and three json/yaml specs
  (several of those fell back before full lowering). A cross-module call in a
  per-module native build is NOT caught (callee param kind is not visible);
  a semantic pass in the pure-Simple checker is the full home.
  Evidence: `jit_error_paths_parity.rs` `unannotated_param_copies_a_value_struct_like_the_interpreter`,
  `closure_call_copies_a_value_struct_argument`,
  `value_struct_to_any_param_is_rejected_in_safe_code_only` (red 0/3 -> green
  3/3; 91/91 in the file). Live blocks (`LD_PRELOAD` shim, native, 100,000
  calls, base seed `177306fb0314` -> new `ca6fa8d07ac7`): unannotated 14 -> 100,014
  (values 1000000/a=5 -> 800000/a=1 = interpreter; equals the explicit
  `<T>` twin 100,014, the concrete twin frees to 13), closure 16 -> 100,016
  (values b=9 -> b=1), `any` in `unsafe` 10 -> 10 (still aliases, a=5).
  Open: the returned copy of a specialization is not released by the caller
  (same as explicit generics); the pure-Simple twin has none of this (Stage 2
  not run); the interpreter returns nil for `val n = ident_u(4)` (scalar
  through an unannotated identity) while JIT answers 4.
- **Callee HIR not visible.** A generic callee not in `hir_functions_by_name`,
  or a name with co-compiled duplicates, gets no copy. An imported generic fn
  IS visible (probed above).
- **Leak parity.** The call-site copy is never freed; the #13383 free-on-exit
  has no call-site counterpart (a `T` parameter has no field chains, so
  `struct_param_copy_escapes` would rarely allow it anyway). Same cost as the
  concrete path (see Cost).
- **Stage 2 not run** for this change (box busy).
- **Pure-Simple twin: array-literal place copy landed 2026-12-05 (MIR level, Stage 2 not run).** `lower_array_lit`
  (`src/compiler/50.mir/_MirLoweringExpr/method_calls_literals.spl`) snapshots a value struct read from a named
  local, global or field place through `maybe_copy_struct_value`; the last bare mention of a by-value parameter in
  a returned literal moves its entry copy (`compute_array_literal_moves_v1` in `returned_struct_free_v1.spl`,
  decided from HIR; every mention must be a direct element of the one return-leaf literal). Not copied: an
  Index place (`[xs[0], xs[0]]`; the decoded element local is `i64`-typed and `maybe_copy_struct_value`
  declines, as for `val e = xs[0]`). Spec: `test/01_unit/compiler/50.mir/array_literal_place_copy_spec.spl`.
- **Pure-Simple twin: MIR-level fix landed, Stage 2 not run.** The call-site
  copy is `copy_struct_arg_for_generic_param_v1`
  (`src/compiler/50.mir/_MirLowering/returned_struct_free_v1.spl`), called from
  the direct-call argument loop of `lower_call`
  (`src/compiler/50.mir/_MirLoweringExpr/switch_operators_calls.spl`). Same
  rule and fail-closed limits as the seed: callee HIR visible in this module
  (`lower_emit_fn_values`) and unique by name, parameter declared `T`
  (`HirTypeKind.TypeParam`, never `any`/unannotated), not `mut`, read-only-leaf
  elision kept, class/scalar/text untouched; no copy for named args, indirect
  calls, methods, externs or thread-boundary calls. One deliberate difference:
  a fresh struct-literal/constructor argument is not copied (nothing aliases it).
  Spec: `test/01_unit/compiler/50.mir/generic_struct_arg_call_site_copy_spec.spl`
  (MIR Aggregate count; red 6/7 before, 7/7 after). Native execution of
  `gen(a)` is unverified until a Stage 2 build.
- **Pure-Simple twin: per-struct instantiation (seed #14298) NOT ported -- design note 2026-12-05.** Stopped
  before implementing, per the >~600-line / no-instantiation-machinery rule. Findings: (1) the twin has no
  per-instantiation lowering at all; `module_lowering.spl` (function loop, "Generics = ONE ERASED BODY per generic
  fn", owner decision 2026-10-31) emits each template once, `T` lowers to the tagged word via the `lower_type`
  TypeParam arm, and the comment states "No specialization, no substitution". Porting #14298 reverses that
  decision for value-struct `T`, so it needs an owner call first. (2) Missing pieces, none existing in 50.mir:
  a call-site static-type inference of `T` from a plain-call argument (seed `infer_value_struct_targets`), a
  `(fn, struct T) -> name$__spec_N` registry plus pending queue drained after the module loop, a HIR-function
  clone with a `T` -> struct substitution over params, `Local(i)` reads, bound locals, `[elem]` literals and the
  return type (seed `generic_type_subst.rs`, ~300 lines), a caller clone that types `val r = g(a)` as `[Struct]`
  for the fresh-array release (`generic_instantiate.rs`), registration of `[S]` in the type registry (seed
  `ensure_struct_array_types`), and skipping `copy_struct_arg_for_generic_param_v1` for specialization callees.
  (3) Reusable as-is once a specialized HIR function exists: `copy_param_if_value_type`-equivalent entry copy, the
  `array_literal_dup_place` rule + last-use move (`compute_array_literal_moves_v1`), the fresh-array release.
  Estimated 900-1400 lines plus Stage 2 verification (the `[self.builder]` aliasing rule must stay intact, so the
  specialization must be gated to free fns with a value-struct `T` only). Suggested slicing: (a) owner decision to
  allow value-struct specialization, (b) HIR clone + subst module with a spec over its pure function, (c) call-site
  inference + registry, (d) caller-side `[Struct]` typing.
- **Pure-Simple twin: caller-side release of a redirected spec result landed 2026-12-05 (MIR level, Stage 2 not
  run; follows #14388 slices a-d).** A clone is summarized into `fresh_struct_returns` / `fresh_array_returns`
  the moment `generic_spec_plan_v1` creates it (`generic_spec_note_fresh_v1`, gated on the fresh analysis having
  run); `val r = g(a)` / a discarded `g(a)` is admitted at scan time on the strictest escape rule and confirmed at
  registration only when `last_plain_struct_call_name` is that clone's link (`generic_spec_redirected_v1`, the
  twin of seed #14391 `is_fresh_spec_call`), so a call that stayed erased (aliases its argument) is never freed.
  The call result local is typed with the clone's `[S]` / `S`. Spec: `generic_struct_specialization_spec.spl`
  (caller release + negatives: erased i64/class, global store, return, single-mention `[x]`).
- **Pure-Simple twin: closure snapshot chain (seed 3762700853e closure arm, ede9552dc66, #14460) NOT ported --
  no site, design note 2026-12-05 (revised after MIR probes).** The twin never emits an indirect call for a
  Let-bound lambda: `lower_call` beta-reduces `f(b)` through `try_inline_lambda_call`
  (`src/compiler/50.mir/_MirLoweringExpr/switch_operators_calls.spl:8322`, called unconditionally at `:11052-11056`
  for every `val`/`var f = \..` recorded in `lambda_bindings`, `mir_lowering_stmts.spl:1613`), binding the
  parameter symbol to the argument's own local. The lifted `__lambda_lift_<n>` body is emitted but not called
  there. The only `CallIndirect`s left are declared `fn(Memo) -> ..` slots (parameters, fields), which the seed's
  closure arm skips too (`signature_declared` and the slot is not `ANY`); an `Any`/unresolved callable is a fatal
  error (`:11274`, `:11296`). So: (1) 3762700853e closure arm: no admissible site; (2) ede9552dc66: nothing to
  free -- `val f = \x: x.length; f(b)` lowers to one `GetField` on `b`, 0 copies, 0 allocations; (3) #14460:
  `val c = f(b)` with `\x: x` makes exactly one copy, at the `Let` (the existing place-read copy,
  `maybe_copy_struct_value`), and `var c = f(b); c.length = 9` leaves `b` alone; the lambda-body param-free skip
  is not reachable (lambdas are lifted into their own MirFunction, `emit_param_copy_frees_v1`,
  `_MirLowering/function_lowering.spl:1767`). Probed MIR (twin, `parse_full_frontend` -> `lower_module`):
  `probe_read` 0 Aggregate, `probe_identity`/`probe_ret_val` 1 guarded Aggregate at the Let, `probe_mut`
  (`\x:` block writing `x.length = 9`) a `SetField` on `b`'s block, `probe_arr` (`\x: [x]`) an array holding
  `b`'s block. Seed oracle on the same source (`SIMPLE_EXECUTION_MODE`, JIT strict): `probe_mut` prints 909 in
  BOTH interpreter and JIT (the lambda writes through to `b` everywhere, so the twin matches); `probe_arr`
  interpreter 1, seed JIT 7, twin 7 (a seed JIT-vs-interpreter gap the twin shares; `[x]` of a single-mention
  place aliases by the 2026-12-05 owner rule). Possible twin analogue of #14460's identity free, unverified: the
  `Let` copy of `val c = f(b)` is not released when `c` is only scalar-read (`rsf_body_has_lambda_v1`,
  `returned_struct_free_v1.spl:365`, keeps bind-related releases off in any frame holding a lambda). A copy
  inside `try_inline_lambda_call` would be a new rule, not a port (cf. #14249's added copies breaking Stage 2);
  it needs an owner decision first.

## Not the fix

Copying every generic-typed parameter unconditionally would reintroduce the
per-call allocation that the leak record removed. The copy belongs to the
instantiation where `T` is known to be a value struct.

## Regression note (2026-12-05): array-literal snapshot narrowed

#14249 snapshotted EVERY value-struct place element (Local, Global,
FieldAccess, Index) of an array literal. That broke Stage 2: the self-hosted
compiler's ~290 `promote_and_release_transient_owner_roots([self.builder])`
sites rely on the one-element literal aliasing the real struct block. Record:
`stage2_segv_array_literal_snapshot_transient_promote_2026-12-05.md`.

New rule (owner direction: share where safe, copy only real duplicates): a
place element is snapshotted only when a structurally equal place appears in
ANOTHER element of the same literal (`[x, x]`, `[s.f, s.f]`;
`returned_struct_free::array_literal_dup_place`, pure places only). A
single-mention place is stored as-is and aliases the original. The last-use
param move (`array_literal_param_moves`) is unchanged. `pair<T>` (`[x, x]`)
still copies plus moves. Ownership follows the same predicate:
`array_element_owned` treats an un-snapshotted place as NOT owned, so a fresh
array release frees the buffer only, never that element. Known divergence: the
interpreter still snapshots a single-mention place.

## Separate item (2026-12-05): closure passed to an `any` parameter fails in strict JIT

`val f = \x: x.length; take(f)` with `fn take(g: any) -> i64` exits 1 on the JIT
(`Cranelift JIT compile: ... function 'main' creates a lambda/closure the JIT closure
ABI cannot compile (the closure handle is scalar-boxed (an any-typed slot) ...)`);
the interpreter prints `r=3 b=3` (rc 0). Identical on seed `c1194f0ecb50ecf9` (base)
and `e2aaae944dc7917b` (PR #14409), so it is pre-existing and unrelated to the closure
snapshot free. Not fixed here. Repro: `SIMPLE_EXECUTION_MODE=jit SIMPLE_JIT_STRICT=1
SIMPLE_JIT_STRICT_ALL=1`.
