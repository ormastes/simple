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
  These Dicts are shared by reference with every EvalContext for the module,
  so a repeat call costs one `has` plus one index, the same as a `fn_owner`
  hit.
- **Trap: write through the field.** On the Rust seed, a typed rebind
  `val c: Dict<text, text> = ctx.scope_owner` does not alias the field, so
  writes through `c` are lost. The first version did this: 200 calls made
  200 scope walks and ran +24% slower than base. Writing through
  `ctx.scope_owner` made 1 walk.

The first-provider-wins `fn_owner` map is only the fallback, for names the
caller's scope does not bind. Before this change it decided every imported
call, so the result depended on load order. Known gaps:

- an aliased import (`use m.{f as g}`)
- imported struct construction (`try_construct_struct` still uses `fn_owner`)
- a `Value.Function` passed across modules, which resolves in the module that
  invokes it

Pinned in `interpreter_backend_cross_module_spec` ("bare-call resolution
follows the caller's imports"). Bug:
`doc/08_tracking/bug/p4_interpreter_orchestrator_rows_runtime_errors_final6_2026-12-01.md`.
