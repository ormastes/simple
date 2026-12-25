# Layer Expert: Interpreter Value Semantics

## Boundary rule

The AST/tree interpreter owns `Value`-level execution. A typed unsigned literal
that renders correctly but compares incorrectly has already crossed the parser
and literal-construction boundary intact; repair the `Value` operator owner,
not pure-Simple HIR/MIR lowering or the native runtime.

For integer ordering, use the shared unsigned-aware helper in
`src/compiler_rust/compiler/src/interpreter/expr/ops.rs`. `Value::as_int()` is
appropriate for bit-pattern operations but is not an ordering conversion for
`Value::UInt`. Keep relation operators symmetric and cover mixed signed values.

## Review checks

- Verify direct literals and struct fields preserve unsigned rendering.
- Exercise the failing value through its full container/Option boundary, not
  only through the comparison helper.
- Cover the sign edge and maximum: `2^63 - 1`, `2^63`, `2^63 + 1`, `u64::MAX`.
- A Rust-seed run is diagnostic evidence for this Rust-owned interpreter only;
  it is not a production pure-Simple or Stage 4 admission claim.

## Class identity is owner-exact (2026-11-27)

Owner decision: a class is identified by its OWNER module, not its bare name;
`use m.{Thing as Legacy}` and `m.Thing` name the owner-qualified class. Two
same-named classes get the owner-exact symbol `flatten_owner_mangled_name`
(`__spl_flat_<stem>_<hex>__Thing`) in every lane:

- flattened unit (run / JIT): `flatten_struct_owner.rs` census +
  `qualify_items_in_place`, shared by HIR and `evaluate_module_items`;
- lazily loaded module (test lane `load_and_merge_module`): the SECOND owner
  of a name registers under that symbol (`lazy_class_identity`), importer
  tables merge it under `class_slot_key`, never over the bare slot.

Instances carry the identity; `resolve_class_for_instance` matches a mangled
name exactly and never hands a bare-named instance a mangled def. Display
strips it (`flatten_owner_source_name`). Known gap: an entry module with two
LAZY same-named classes still errors `ambiguous type` (entry has no owner
bindings) -- loud, not a wrong dispatch.

Patterns, typed arms and class-typed params compare through
`class_identity_matches` (`module_cache.rs`): a bare identity of a shared name
matches only when the scope resolves the name to the bare class. Known gaps
(filed 2026-11-27): JIT struct patterns ignore owner identity
(`jit_pattern_same_name_class_identity_unchecked_2026_11_27`); the no-scope
fallback accepts by source name
(`interpreter_class_identity_no_scope_fallback_fail_open_2026_11_27`).

## Desugared `+` (2026-12-01)

`x.__plus_merge__(y)` is the frontend's typeless spelling of `x = x + y`.
`eval_desugared_plus_merge` applies `eval_binop(Add)` (or `Type::__add__` for
Object/Struct) and `store_place`s the result. Plain `a + b` on a class still
has no `__add__` dispatch in `eval_binop` — a known gap. Bug:
`doc/08_tracking/bug/hir_interp_desugared_merge_unresolved_2026-12-01.md`.

## `Dict.get` on a field is O(dict size) (2026-12-01)

In the seed interpreter, `self.d.get(k)` and `self.d.contains_key(k)` on a
field get slower as the dict grows. Measured on seed sha256 `f5e6d28e…`: 5000
calls take 53 ms at 0 entries and 125 ms at 25k. `self.d[k] = v`, `self.d[k]`,
array push and array indexing stay flat. A missing key read with `self.d[k]`
gives `nil`, so in safe code index an array by a dense id instead. The JS
`ObjectStore` does this (`obj_slots_by_id`, with a short-object scan in
`find_prop_slot`). Bug: `doc/08_tracking/bug/seed_dict_field_get_linear_in_size_2026-12-01.md`.

## Bare cross-module calls resolve in the caller's scope (2026-12-03)

In the pure-Simple HIR interpreter (`src/compiler/70.backend/backend/`), a
bare call `f()` that the calling module does not define itself goes to
`provider_context_for`. That function first asks `scoped_owner_module`, which
reads the caller's module-scope binding (`symbols.root_scope_symbols[f]`).
Import registration fills that binding and records the declaring module as
the symbol's `defining_module`. That is true for explicit imports, glob
imports and `pub use` / `export use` re-exports, so no re-export walk is
needed.

- **Owner names must be normalized.** `HirModule.name` is the source path,
  while `defining_module` is the canonical name (the driver admits
  `lib.nogc_sync_mut.x.y` plus a `std.x.y` alias row, and imports through
  the alias still record the canonical owner). Compare the two only through
  `hir_symbol_owner_module`; a raw compare matched nothing.
- **Externs are included.** An `extern fn` is in its module's `functions`
  (`is_extern`), so an imported extern resolves the same way.
- **The answer is cached** in the calling module's
  `InterpModuleIndex.scope_owner` (name to `HirModule`) and `scope_unbound`.
  `ctx.scope_owner` / `ctx.scope_unbound` serve in-context hits directly, and
  cache misses also write back through `ctx.env.cache_scope_binding` into
  `ctx.env.module_indexes` (read via `ensure_module_index`) because
  `module_context` copies Dict fields when building a fresh `EvalContext`.
  Without that write-back, repeated calls entering a provider module re-walked
  on every call.
- **Trap: write through the field.** On the Rust seed, a typed rebind
  `val c: Dict<text, text> = ctx.scope_owner` does not alias the field, so
  writes through `c` are lost. The first version did this: 200 calls made
  200 scope walks and ran +24% slower than base. Writing through
  `ctx.scope_owner` made 1 walk.

The first-provider-wins `fn_owner` map is only the fallback, for names the
caller's scope does not bind. Before #13952 it decided every imported
call, so the result depended on load order.

- **Imported struct construction** checks `type_owner` (structs/classes only,
  separate from `fn_owner`) and asks `scoped_type_owner_module` before
  falling back to `type_owner`. Keeping `type_owner` separate lets
  `try_construct_struct` bail out in O(1) for imported function names without
  entering a decoy provider `module_context` (fixing a ~60% hot-loop
  regression). Import registration binds an imported type in the module scope
  with the declaring module as `defining_module`, the same as a function, and
  `scoped_type_owner_module` uses its own `scope_type_owner` /
  `scope_type_unbound` caches so a type miss never marks a name unbound for
  calls.
- **A function value carries its owner.** `FunctionValue.owner: HirModule?`
  works like `ClosureValue.owner`. The entry's globals get each function's
  declaring module, normalized once per distinct `defining_module` spelling.
  The NamedVar fallback stamps the module the current scope resolves the name
  in (`function_value_owner`). `call_function` runs an owned value in its
  owner first, so a callback passed to another module is no longer that
  module's same-named function. None means "resolve where invoked".
- **Aliases follow the call site's SymbolId (2026-12-04).** HIR defines
  `use m.{f as g}` under the scope key `g` and then renames the symbol to
  `f`, so the NamedVar at the call site says `f` while its `symbol.id` is
  the import binding (`defining_module` = `m`). `alias_target_module` reads
  that id through the calling module's own symbol table
  (`symbols.get_symbol_raw`, rejected unless the symbol's name equals the
  call-site name) and runs the call in `m`. Two places use it: the NamedVar
  fallback (`function_value_owner`, covering an alias inside a provider
  module) and the Call fast path, which pays one int compare
  (`named_fn.symbol.id != cs_sym.id`) to notice that a same-named own
  function is not the callee. An alias beside a same-named own function is
  therefore split correctly both ways: `use m.{f as g}` + own `fn f` gives
  `g()` -> `m.f`, `f()` -> own; own `fn g` + `use m.{f as g}` keeps the own
  `g`, as HIR does (the own declaration replaces the scope key). Residual:
  the stage4 hazard (NamedVar `symbol.id` unreadable there) is unverified
  for this path.

Pinned in `interpreter_backend_cross_module_spec` ("bare-call resolution
follows the caller's imports" and "cross-module names follow the declaring
scope" and "aliases follow SymbolId authority"). Bug:
`doc/08_tracking/bug/p4_interpreter_orchestrator_rows_runtime_errors_final6_2026-12-01.md`.

## 2026-12-05 — interpolating an Optional: `{x}` bare, `{x:?}` debug

- `eval_interpolated_string` (`interpreter_places.spl`) renders each part
  with `interp_value_to_string(value, debug)`. A `Value.Option` prints bare
  under `{x}`, as the payload or `nil`. Under `{x:?}`
  (`HirInterpolation.has_format`, `format == "?"`) it prints
  `Option::Some(v)` / `Option::None` through `value_to_string`.
- Do not change `value_to_string` for this. It has other callers and keeps
  the Option form.
- `Result.ok()` / `.err()` return `Value.Option` (`interpreter_control.spl`).
- Specs: `test/01_unit/compiler/50.mir/optional_interpolation_render_spec.spl`
  ("interpreter interpolation of an Optional") and
  `test/feature/usage/string_interpolation_optional_debug_spec.spl`.

## 2026-12-08 — constructing a generic enum (TODO 1007)

HIR builds an `EnumLit` for `E.V(args)` only when `E` is NOT generic
(`declared_enum_constructor_owner` refuses a generic owner: it must not be
instantiated without type arguments). So `Hold.Full(3)` / `Hold::Full(3)` over
`enum Hold<T>` reaches the pure-Simple interpreter as an Unresolved method call
whose receiver is the enum's `NamedVar`, which evaluates to a function value.
`eval_builtin_method` now builds the `Value.Enum` there, after every other
dispatch and only for a `Value.Function` receiver
(`interp_generic_enum_ctor_value`, `interpreter_control.spl`): it reuses the
already-evaluated args (never re-evaluates), requires exact arity, and accepts
named args only in declared slot order; anything else keeps the
`unresolved method call` error. `Hold.Empty` goes through
`interp_enum_unit_value`, which no longer excludes generic enums
(`Value.Enum` carries no type arguments). A bare `Full(3)` is not a
constructor for ANY enum yet (pending bare-enum-literal RFC); HIR reports
`unresolved name`. Spec:
`test/01_unit/compiler/95.interp/generic_enum_construct_spec.spl`.

## 2026-12-09 — the scalar fast path must keep an undeclared return's value

`interpreter_call/core/fast_fn.rs` compiles i64/bool-only bodies (untyped
params included) into a slot VM. Its return classifier used to map an
undeclared return type to unit, so `fn f(k): k`, `fn g(a: i64, b): a + b`,
`fn t(a: i64): a > 3` and `fn r(a: i64): return a * 2` all came back as nil
on `SIMPLE_EXECUTION_MODE=interpret` while every compiled lane was right;
f64/text/struct/Optional bodies never enter the fast VM and were unaffected.
`FastRet::Undeclared` now mirrors `execute_function_body`: the `return` or
tail value comes back as-is and a body with no value yields unit. Any new
fast path must classify "no declared type" separately from "declared unit".
Pinned by `fast_fn_undeclared_*` Rust tests and
`test/01_unit/compiler/interp_untyped_return_value_spec.spl`. Bug:
`doc/08_tracking/bug/interp_fast_fn_untyped_return_nil_2026-12-09.md`.

## 2026-12-14 — plain `fn` writing `self`: lanes diverge (fn-self ruling)

Ruling (Fable): a struct `fn` method's receiver is a value copy; mutators
must be `me`. The seed interpreter (`test` / `run`) does NOT apply it to a
store through `self` in a plain `fn`: `BackendOptions.jit().with_coverage(true)`
mutated the RECEIVER binding (measured; pinned red->green by
`test/01_unit/compiler/backend/backend_options_builder_value_spec.spl`). Strict
lowering refuses the store (E1052, `memory_check.rs`
`check_self_mutation_in_fn_method`) but native/run set `lenient_types` and skip
it. Builders: `var c = self; c.f = v; c` (does not alias on the seed). Trap
while probing: check the constructor defaults first — `BackendOptions.jit()`
is already `is_pic: true`, which looked like aliasing. Lint
`W-FN-SELF-STORE` / `W-FN-SELF-MUTATOR` (`35.semantics/lint/fn_self_mutation.spl`)
names the sites; `W-FN-SELF-CLASS-STORE` names class plain-`fn` stores
(visible to callers, but they breach the `fn` contract; todo 1456); census and migration: bug
`doc/08_tracking/bug/fn_self_mutation_migration_2026-12-14.md`, plan
`doc/03_plan/language/memory_safety/fn_self_mutation_migration_plan_2026-12-14.md`.

## 2026-12-15 — plain `fn` container REPLACEMENT is restored (seed interpreter)

A plain struct method that replaces a container or nested struct of `self`
(`self.items = []`, `self.inner = ..`, `self.inner.xs = ..`, `self = ..`,
`self.items += [v]`) no longer reaches the caller, matching the JIT.
Mechanism: `plain_method_value_receiver` opens a frame keyed by the call's
`local_env` address; `exec_assignment` (after the RHS, before the store) and
`exec_augmented_assignment` call `note_receiver_field_replacement`, which keeps
the overwritten handle; `publish_method_receiver` puts it back, then the entry
scalars. Traps: capture must happen AFTER the RHS (capturing before pins the
array, so `self.items = self.items.push(v)` copied and lost the push), and the
kept handles must be restored BEFORE the scalars (`self.inner.n = 5` then
`self.inner = ..` otherwise published 5). Still divergent (filed
`seed_by_value_struct_param_container_replacement_reaches_caller_2026-12-15`):
a replacement inside a `me` callee reached from the plain method, and a plain
free `fn` replacing a container of its by-value struct parameter.

## 2026-12-16 — by-value struct parameter replacement and `me` hops (seed interpreter)

Closed `seed_by_value_struct_param_container_replacement_reaches_caller_2026-12-15`.
`execute_function_body` opens a `ParamFrame` (keyed by `local_env` address) for
each value-type struct parameter and a `me` method's value-struct `self`;
`note_receiver_field_replacement` also feeds `note_param_replacement`. On close
the kept handles go back into BY-VALUE parameters, so every write-back merge
(`merge_shared_collection_fields` callers) sees the pre-replacement handle.
`me`/`mut` roots are by reference and are NOT undone: their replacements go to
`PARAM_FORWARDS`, which the caller's write-back consumes
(`write_back_mutable_arguments` Ident/Field arms; method-receiver stores via
`forward_receiver_replacements` in `calls.rs` / `patterns.rs`) and records
against its own root, so `fn m(): reset(self)` / `self.inner.reset()` in a
plain method stop at the value copy. Traps: `PARAM_FORWARDS` is cleared at every
body entry AND exit (otherwise an unconsumed inner `me` forward, e.g.
`tmp[0].wipe()`, was read by the outer call's write-back); `?` / arm-return exits
(`TryError` / `ArmReturn`) must restore too, since callers write back after
them. Unwired (forward nothing): index-projected receivers (`a[i].m()`), the
Place-arm `mut` write-back, `try_place_receiver_method_call`, module-global
receivers. Twins: `test/01_unit/compiler/backend/seed_by_value_param_container_replacement_spec.spl`
and `test/01_unit/compiler/95.interp/interpreter/jit_by_value_param_container_replacement_spec.spl`.

## 2026-12-16 — whole reassignment of a by-value struct parameter (seed interpreter)

Closed `seed_by_value_param_whole_reassignment_reaches_caller_2026-12-16`.
`node_exec.rs` now calls `note_receiver_field_replacement` for EVERY plain
assignment, not only `self = ..`; `note_param_replacement` ignores roots no
`ParamFrame` tracks, so `p = S(..)` keeps the entry value at path `[]` and a
later `p.items = ..` (a path under it) is skipped. Same-handle cancel: storing
back the exact handle kept for that exact path (`val t = p.items; p.items = [];
p.items = t`) drops the kept entry, so a later in-place push (copied on write)
is not overwritten by the close-time restore. When a LATER entry at or above
that path exists (`p.items = []; p = W(..); p.items = t`), dropping the entry
lost the caller's container (Fable review of #17702: caller len 0, JIT 2), so
the store instead adds a linked re-link `ParamKept` (`derived`): at close it
takes the binding's current value at that path (with in-place pushes) and is
applied AFTER every plain entry; a later store at or above the path folds the
current value into it. Re-links of a `mut`/`me` root are forwarded with a flag
and become linked re-links in the caller's frame. Only an exact-path entry
re-links (`val t = p.items; p = W(..); p.items = t; push` stays 2, as on the
JIT). Known JIT inconsistency: the save/replace/restore/push body in a `for`
loop gives JIT 2 but unrolled JIT 5; the interpreter gives 5 for both. Open twins: the same
save/replace/restore/push on `self` in a plain method (`RECEIVER_REPLACEMENTS`)
still loses the push (interpreter 2, JIT 3); a closure replacing a captured
struct field is `seed_closure_captured_struct_field_replacement_not_visible_2026-12-16`.
Twins: `test/01_unit/compiler/backend/seed_by_value_param_whole_reassignment_spec.spl`
and `test/01_unit/compiler/95.interp/interpreter/jit_by_value_param_whole_reassignment_spec.spl`.

## 2026-12-23 - methods that another module adds to a type (self-hosted HIR)

Importing a type registers only the methods of its own module. For `impl Table` in another module, HIR lowering records the
declared return type under `#foreign#{module}.{Type}::{method}` in `class_method_return_types_by_name`
(`note_foreign_method_return`, `module_reexport_materialization.spl`), so a local bound to the result is typed. Only the type
is recorded; the call finds the method as before. The impl counts if the calling module reaches its module through imports.
The seed counts every loaded impl, but a HIR shard worker has only empty placeholders outside the import closure. No type for
generic types, traits or methods, or if two reachable modules add the same method.
Spec: `test/01_unit/compiler/hir/foreign_impl_return_type_spec.spl`.
A returned `Self` is lowered as the receiver's type.

The result type of any plain method comes from one place, `plain_method_return_type`, called by
`instantiated_method_call_return_kind`, which types the receiver expression once. Do not type the receiver a second time in
`binding_kind_type`: each link of a chain would double the time. An array literal of
instances takes its type from `binding_narrow_cast_array_type`, `t?.rec()` from the block of its desugaring.

A type belongs to its module. If several loaded modules declare one name, `Environment.note_type_declaration` marks it and a
value of that type carries `Name\u001fmodule` (`interp_type_identity`), as enum values always do. Pass that text on to
`call_method_by_key` and `resolve_decl_fields_for_type`; cut the module off only for display. A name declared once stays
plain, so its lookups keep the direct path. `index_owned_methods` finds the owner of a method from the type symbol of its impl
block, so an impl under an import alias counts too. Spec: `test/01_unit/compiler/backend/interpreter_same_named_types_spec.spl`.

A builtin array or dict method that changes its receiver must call `write_back` in its `case` of `interpreter_control.spl` and, if it
hands the array back, stand in `interp_method_hands_back_receiver` (`interpreter_places.spl`). Without the first the change is lost
without a message (`reverse`, `fill`, `sort_by`); without the second `a.fill(7).push(4)` loses the push. A stored value goes through
`narrow_for_receiver`. Specs: `interpreter_array_reverse_spec.spl`, `interpreter_array_fill_sort_by_spec.spl`.
