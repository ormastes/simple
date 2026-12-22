# compiler Layer Expert

## Role

Maintain process knowledge for the `compiler` layer: owned source, architecture links, expected tests, and boundary rules. Use this skill when a task changes `src/compiler` or depends on its public behavior.

## Pipeline Links

- [research](../skill_command/skills/pipe/research/skill.md)
- [design](../skill_command/skills/pipe/design/skill.md)
- [impl](../skill_command/skills/pipe/impl/skill.md)
- [verify](../skill_command/skills/pipe/verify/skill.md)
- [release](../skill_command/skills/pipe/release/skill.md)

## Layer Links

- [Source](../../../src/compiler/)
- [Architecture index](../../04_architecture/README.md)
- [Architecture modules](../../04_architecture/architecture_modules.md)
- [Design docs](../../05_design/)
- [Specs](../../06_spec/)
- [Collection planner: adaptive collections + typed queries (RC1 plan)](../../03_plan/compiler/collection_planner/adaptive_collections_typed_query_rc1_plan_2026-09-18.md)
- [mold-MDSOC++ linker (RC1 plan)](../../03_plan/compiler/linker/mold_mdsocpp_linker_plan_2026-09-18.md)

## Update Rule

When project work changes this layer's public contract, source ownership, tests, architecture, or verification requirements, update this skill with current links and handoff notes.

Template: [layer_skill.md](../../template/layer_skill.md)

- 2026-09-08 enum-pattern aliases: `interpreter_patterns.rs` resolves a
  qualified pattern's imported `EnumType` alias before comparing the runtime
  enum identity. Preserve the positive explicit-alias case and the negative
  conflicting-glob control in the focused Rust regression.

- 2026-09-05 gpu_frontend_offload: default-off frontend offload switch (`structural_contracts/frontend_offload_switch.spl`, driver gate in `80.driver/driver_source_pipeline_parsing.spl`) — see `doc/00_llm_process/feature_expert/gpu_frontend_offload/skill.md`.

- 2026-09-20 Stage-2 `.unwrap()` trap: in compiler code that a Stage 2 builds,
  `opt.unwrap()` on a `HirSymbol?` can bind to `Poll.unwrap` and return NULL
  (0), so `if x == nil` (sentinel 3) does not catch it. Read symbols with
  `SymbolTable.symbol_name_scalar_raw` / `symbol_defining_module_scalar_raw`
  instead (see `record_external_layout_reference`,
  `doc/08_tracking/bug/unwrap_still_rebinds_to_poll_unwrap_at_closure_scale_2026-09-13.md`).
  Also avoid `use <module> as <alias>` + `alias.fn()` in the Stage 2 closure:
  `doc/08_tracking/bug/stage2_build_module_alias_call_undeclared_global_2026-09-20.md`.

- 2026-09-29 seven-plan pure-Simple TDD: provider admission uses internal
  state 3 to reserve terminal metadata publication; expose it as admitting,
  publish with release ordering, and read metadata only after acquiring the
  terminal state. Interrupted-publisher/native concurrency qualification is
  still open. Rejected index generations clear stale compatibility markers;
  process-global environment publication is not a concurrent transaction.
  See [the bounded implementation report](../../../03_plan/evidence/seven_plans/parallel_pure_simple_tdd_2026-09-29.md)
  for source owners, diagnostic counts, remaining host gates, and retry limits.

- The subsequent item 3 candidate appends `MethodResolution.BuiltinCollection`
  rather than fabricating a callable SymbolId. Preserve existing codec tags,
  regenerate through `compiler_schema`, and bind both cache codec versions.
  This candidate has failing MIR/interpreter checks and P1 filter admission
  parity findings; see the collection-planner feature expert before resuming.

- 2026-10-26 HIR keeps every `@cfg` arm: `HirExprKind.CfgSelect` is APPENDED
  last (codec ordinals are positional) and the visitor/children/hash/codec files
  are regenerated with `compiler_schema` (`visitors`, `codec`) - never hand-edit.
  Hand-written exhaustive walkers (mono preflight 09, semantics checkers,
  subst/rewrite passes) each need a `CfgSelect` arm that walks ALL arms. The
  parser still strips arms unless the (not yet landed) opt-in emission exists;
  declaration-level `@cfg` has no HIR carrier yet. Specs:
  `test/01_unit/compiler/20.hir/hir_cfg_select_*_spec.spl`.

## 2026-10-27 - cfg-select source path (SIMPLE_HIR_CFG_SELECT=1, default off)

- Parser path for `HirExprKind.CfgSelect`: in flag mode `_pp_preprocess_conditionals`
  (`10.frontend/core/parser_preprocessor.spl`) does NOT strip an indented (function-body)
  `@when/@elif/@else/@end`; it rewrites it, line-count stable, to `if/elif/else` whose
  conditions are the marker call `__cfg_when__("<cond>")` (arm bodies indented one level
  per open marker). Top-level `@when` and target-receipt mode keep stripping.
- No lexer/parser/AST change: `expression_core.spl` (`If`/`IfChain` cases) recognizes the
  marker via `_Expressions/cfg_when_marker.spl` and `lower_cfg_when_chain` builds one
  `CfgSelect(conds, arms, else_)`; MIR picks the arm per target. Empty `@when()` becomes an
  unknown atom so MIR reports the fatal malformed-@cfg error. Per-declaration `@cfg` is out of
  scope (needs a module-level node). The interpreter shares the preprocessor: do not set the flag
  for interpreted runs. Spec: `test/01_unit/compiler/20.hir/hir_cfg_select_source_spec.spl`.
- Marker mode is statement-only: a chain whose arm declares a `val`/`var`/`let` at the chain indent, has `{`/`}` in a condition, or has an empty/comment-only arm keeps flat-strip semantics (binding-declaring chains keep flat-strip semantics until a non-scoping CfgSelect design lands). Marker lowering is also gated on the flag and requires every arm to be a string-literal marker.

### Frontend core RTI owner alias (2026-10-30)

The native SSpec runner exposed mixed `compiler.core.types` /
`compiler.frontend.core.types` declaration ownership. Shared HIR owner normalization
now folds the loader alias; RTI mixed-provider rejection remains intact. Focused
seed red/green tests pass. The matched native runner now clears HIR/MIR/AOP
304/304 without E-RTI-006; later code generation hit a temporary RSS limit,
so runner execution and HAL/SOSIX acceptance remain pending.
See `doc/08_tracking/bug/rti_frontend_core_alias_owner_2026_10_30.md`.

### Bootstrap native SSpec authority refresh (2026-10-30)

The native runner emits `--refresh-source-authority` for generated source.
The bootstrap CLI must route ordinary refresh intent to the canonical native
coordinator before raw worker-option validation or stale-authority prepasses.
Forward original argv; worker/profile/grouped refresh remains refused.
Focused route cases and evidence are in
`test/01_unit/app/cli/bootstrap_source_authority_refresh_spec.spl` and
`doc/08_tracking/bug/bootstrap_refresh_source_authority_route_2026_10_30.md`.
Native execution requires a rebuilt producer; seed diagnostics do not qualify it.

## Packed encoder growing-buffer copies (2026-10-30)

The packed frontend encoder uses private mutable destinations for scalar writes,
appends and padding. Each destination is an owned construction buffer; do not
pass an aliased input or its own tail. This avoids copying all accumulated bytes
on each append without changing packed bytes, validation or authority. Keep
format/input-preservation tests and native mutable-buffer ABI evidence separate
from rebuilt-producer memory qualification. See
`doc/08_tracking/bug/packed_encoder_repeated_buffer_copy_2026_10_30.md`.
### Bootstrap native SSpec authority refresh (2026-10-30)

The native runner emits `--refresh-source-authority` for generated source.
The bootstrap CLI must route ordinary refresh intent to the canonical native
coordinator before raw worker-option validation or stale-authority prepasses.
Forward original argv; worker/profile/grouped refresh remains refused.
Focused route cases and evidence are in
`test/01_unit/app/cli/bootstrap_source_authority_refresh_spec.spl` and
`doc/08_tracking/bug/bootstrap_refresh_source_authority_route_2026_10_30.md`.
Native execution requires a rebuilt producer; seed diagnostics do not qualify it.

## Exported module `var` visibility (2026-11-06)

`[cranelift] imported non-public module static ... requires visibility-preserving
accessor support` means the provider's HirConst is Private. Owner MirStatic
(`module_lowering.spl`) and importer external MirStatic (`provider_globals.spl`)
both read that HirConst visibility, so fix visibility in HIR, never by exporting
private data addresses from the backend. `module_build.spl`
`hir_const_with_export_visibility` lifts a Private `var` named in the `export`
list to Public; immutable literals keep the private inline path. A `var`
imported by a sibling but neither exported nor `pub` must be declared `pub var`.
`declare_module_statics` reports only the FIRST refused static per unit —
enumerate the import lists before claiming a unit is fixed. The seed's
`cranelift: function address missing declaration` stderr line is a recovered
first-probe miss, not a failure (fatal form: `Cranelift function address missing
declaration:` panic). Bugs: `export_list_static_visibility_not_lifted_2026-11-06`,
`cranelift_function_addr_probe_miss_diagnostic_2026-11-06`.

## `[E-OPT-CAST-001]` on an unannotated optional-call local (2026-11-13)

The self-hosted `T? as <numeric>` check (Cast arm, `expression_core.spl`)
decides "optional" from the operand's HIR type, its declared symbol/return
type, or the diagnostic-only side table `HirLowering.local_optional_call_init`.
A generic `T?` call result is never substituted into a local's symbol slot
(`hir_binding_direct_call_return_kind` bails on generics), so
`val m = pick(..); m as i64` needs that table: `mark_optional_call_init` runs
at all four val/var lowering sites in `statements.spl` and skips annotated and
`if val`/`while val` (`bind_optional_payload`) binders. The table is keyed by
module-local SymbolId — it MUST be cleared in `begin_module`/`lower_module`
(ids restart at 0) or a mark leaks into the next module as a false positive.
Not covered yet: method-call initialisers (`val m = o.get(k)`) and copies
(`val n = m`). Spec: `test/01_unit/compiler/hir/optional_as_cast_rejected_spec.spl`.
Bug: `pure_err01_untyped_local_of_optional_call_not_rejected_2026-11-13`.

## `begin_module` must detach every module-local owner (2026-11-14)

A HIR shard worker reuses one `HirLowering` for thousands of modules and
reclaims each module's transient scope. Any field that survives `begin_module`
and is not a promoted phase memo dangles after reclamation and is read as
garbage by the next module. `lambda_param_hint` did this and ended bootstrap
run 29's `compiler_cli_build` at module 2758/3145 with E-HIR-VISIT-UNHANDLED.
When you add a field to `HirLowering`, either reset it in
`context_helpers.spl::begin_module` or add it to
`promote_phase_memo_transient_owners`. Order-dependent HIR failures reproduce in
a few seconds with two modules and `native-build --threads 1`.
Record: `doc/08_tracking/bug/hir_lambda_param_hint_outlives_module_scope_2026-11-14.md`.

### Frontend node attribute layouts (2026-11-16)
In `10.frontend/core/_AstExpr/expr_attr_switch.spl` (the switch owner since 2026-11-28;
`nodes.spl` keeps the owner arrays and calls it through functions only),
`expr_attr_apply_config` accepts
`extra|s_val|op=<direct|column|array_index|sparse_hash>` and `layout=<aos|soa>`.
Mode ints are fixed: 0 direct, 1 column, 2 sparse_hash, 3 array_index.
`array_ptr` / `hash_ptr` are rejected, which resets everything to off.
Placement to enum goes through `expr_attr_placement_of` only.
Store API: `00.common/data/attribute_schema_v1.spl`.
Spec: `doc/07_guide/language/attributes/node_attribute_layouts.md`.

## 2026-11-23 - enum-variant defaults are call-site constants (seed HIR)
An omitted argument whose default is a payload-free enum variant
(`E.V` or `E::V`) is filled at the call site by the seed
(`is_unit_enum_variant` in `compiler_rust/.../hir/lower/expr/calls.rs`).
`E` must resolve in the caller (type registry or `global_enum_defs`); unknown
or payload variants still fail with "not a call-site constant". The
pure-Simple compiler has no such rejection. Specs:
`hir/lower/tests/const_default_callsite_tests.rs`,
`test/01_unit/compiler/default_param_enum_variant_fill_spec.spl`.

## 2026-11-29 - function cold-attribute record (container plan P8)

`HirFunction` and `MirFunction` no longer carry `has_export_attr`/`export_attr`,
`has_driver_manifest_attr`/`driver_manifest_attr`, `has_vhdl_metadata`/`vhdl_metadata`
or `verification_contract`. They carry ONE trailing field
`cold: FunctionColdAttrsV1?` (struct in `20.hir/hir_definitions.spl`), None for
ordinary functions. Build, update and read it only through
`src/compiler/20.hir/function_cold_attrs_v1.spl`:
`function_cold_attrs_v1(...)` (None when all absent), `cold_with_*_v1`,
`cold_has_*_v1` / `cold_*_v1` (absent reads as the shared default), and
`cold_for_mir_v1` (drops export; MIR keeps `is_export_c`/`export_name`).
- Never name `cold:` in a partial named construction on the seed path; assign
  `x.cold = ...` after construction (positional-fill hazard).
- HIR VHDL presence = `is_hardware` (`cold_hir_vhdl_metadata_v1`).
- HIR codec v25 / canonical v15; `RUNTIME_STD_MIR_FIELD_SET_V1` lists `cold`.
- `HirClass` still has its own `has_export_attr`/`export_attr` (out of scope).
- Source `@driver(...)` on a function does not reach HIR on the
  `parse_full_frontend` path (true before P8 too); tests attach drivers via
  `cold_with_driver_manifest_attr_v1`.

### Config-selected compiler collections (2026-11-28, default OFF)
A converted site keeps its builtin `Dict` field and gains an i64 handle field
`<name>_alt` (-1 = not selected). Every use site tests the handle inline and runs
the original Dict code when it is negative, so an unselected site costs one integer
compare. A selected site opens an `AdaptiveMap` pinned to linear / hash / ordered in
`00.common/data/collection_site_alt_v1.spl` once, at construction, and uses the typed
functions there (`site_alt_<k>_<v>_{open,has,get,set,remove,clear,len,algorithm}_v1`).
Point operations only: a site that iterates its Dict must not be converted, because
the algorithms do not all keep insertion order. The selection itself (site id ->
token) lives in `00.common/data/collection_site_select_v1.spl`, which imports no
container code. `80.driver/driver_collection_policy_latch.spl` fills it from the SDN
file named by `SIMPLE_COLLECTION_POLICY_SDN` (example:
`config/data_policy/compiler_collections_v1.sdn`) through
`collection_source_rules_v1` -> `resolved_collection_policy_for_site_v1` ->
`collection_policy_decide_v1`; `CompilerDriver.create` calls it only when the
variable is set. `SIMPLE_COLLECTION_POLICY_EXPLAIN=1` prints one line per site.
A rule with `pin: false` is a hint and still selects when no pin exists.
Sites so far: driver `native_parsed_classifications`,
`native_parsed_objectless_proofs`; MIR `extern_fn_symbols`.
Off-path RSS from the alt/latch modules is avoided once the seed `use lazy` fix
(#12957) defers loading unused lazy imports when nothing is selected.

## 2026-12-01 - seed JIT: package-sibling imports, glob definers, blind vtable loads

- A package sibling spliced under its `__init__.spl`
  (`load_matching_package_siblings`) is now stripped under its OWN path. Its
  `use` statements used to become import bindings of the `__init__`: the
  sibling had none ("neither defines nor imports" -> ambiguous call) and it
  could overwrite the `__init__`'s own `export use` edge.
- `package_bare_export_definers`: a `pub use m.*` sibling is a candidate
  definer only when `m` might define the name (unknown target: still a
  candidate, fail-closed).
- Receiver-blind field loads fail closed when a candidate owner implements a
  trait (8-byte vtable header; codegen cannot shift without an owner). Typed
  receivers are unaffected.
- Diagnosing "fix one name, the next appears": log every lowering error and
  continue (temporary instrumentation in `lower_function_collecting_type_errors`
  and the ambiguity branch of `lower_identifier`), then classify. Census of the
  desktop-shell unit: `doc/08_tracking/bug/desktop_shell_jit_lowering_blockers_2026-12-01.md`.
- Open: an `extern fn` reached through a glob never wins over same-named Simple
  functions, in either lane (`extern_and_simple_fn_same_name_binding_2026-12-01.md`).

## 2026-12-02 - seed HIR: named arguments on method calls bind by name
`q.m(b: 2, a: 1)` used to run `m(a=2, b=1)` on the seed JIT. Only a directly
named free function was re-bound (`bind_named_call_args`). The method paths
(`lower_method_call_with_generics` in `expr/mod.rs` and
`lower_static_method_call` in `expr/simd.rs`) passed arguments in source order
and never filled omitted defaults for a named call.

They now go through `bind_named_method_args`, using names from
`Lowerer::method_param_names` (`Owner.method`, covering local and imported
impl/class/struct/enum/trait methods). The owner is looked up as given, then bare
(module path and generic arguments stripped). Another owner's row is adopted
only when nothing is recorded for the receiver's owner, every `*.method` row
agrees, and every slot is filled. Otherwise source order is kept only if it
equals declared order for every candidate, and anything else is a lowering error
(the JIT demotes; `native-build` fails).

The binder is now two-pass (named first, then positional), so `f(2, a: 1)` is
a=1, b=2, as in the interpreter.

Evaluation order (fixed 2026-12-02): `keep_source_evaluation_order`, at the end
of `bind_named_call_args`, classifies arguments as inert (literal, immutable
local), pure (var/global read, field chain, closure, literal of pure parts) or
impure. Only a conflicting out-of-order pair binds the source-earlier non-inert
arguments to `LetIn` temporaries inside slot 0 (after a method receiver). With
no conflict, the HIR is unchanged. Trap: a binding hides a class temporary from
the todo 611 release (`LetIn` locals are never released), so constructor
literals bind their FIELDS, and bindings go inside the first operand of a slot-0
literal or direct call. An overtaken fresh-factory result or `var` class local
still leaks (documented, never a double free). Spec:
`test/01_unit/compiler/driver/jit_named_arg_eval_order_spec.spl`.
Still open: a constructor `Pt(y: next(), x: next())` evaluates its fields in
declared order on the JIT (field_order 1 2 vs interpreter 2 1); separate site.

Spec: `test/01_unit/compiler/driver/jit_named_method_args_spec.spl`. Bug:
`doc/08_tracking/bug/jit_named_method_args_bound_by_position_2026-12-02.md`.

## 2026-12-07 - imported method `= CONST` defaults are call-site constants (seed HIR)
An omitted argument whose default is a bare name of a scalar-literal `const`
is filled by the seed only because the name is replaced by the callee's
literal when the default is RECORDED. Imported methods were recorded verbatim
(`record_imported_method_defaults` / `record_imported_method_names` in
`hir/lower/import_loader.rs`, `extract_callable_defaults` in
`pipeline/native_project/imports.rs`) and failed with "not a call-site
constant" while the same default on an imported free function worked. All
three, and the free-function arm, now go through `imported_call_site_defaults`
(`module_lowering/flatten_global_owner.rs`). A const the callee merely imports
is still rejected. Trap: `--entry-closure` hides such a call until some file in
the closure imports its module (PR #15249 pulled four old `tracker.finish()`
calls into stage2 that way). The pure-Simple compiler has no such rejection.
Specs: `hir/lower/tests/imported_default_metadata_tests.rs`. Bug:
`doc/08_tracking/bug/seed_imported_method_const_default_rejected_2026-12-07.md`.

## 2026-12-09 - literal `val` and narrow-int `const` defaults are call-site constants (seed HIR)
`const_literal_census` (`module_lowering/flatten_global_owner.rs`) fed only
`Node::Const` and accepted a plain integer only under `i64`/`int`, so
`address_space_budget: u64 = FILE_VIEW_DEFAULT_ADDRESS_SPACE_BUDGET_V1` (a
`val ...: u64 = 268435456`) failed with "not a call-site constant". An
immutable plain-identifier `val` bound to a scalar literal is now recorded like
a `const`, and an in-range integer under `i8..i32`/`u8..u64` is inlined as the
typed literal (`268435456u64`). `var`, out-of-range, negative-unsigned and
`f64 = 1` stay rejected. Same `--entry-closure` trap as the 2026-12-07 entry: six
`src/app/build/scheduler/` calls were hidden until something imported them.
Specs: `hir/lower/tests/const_default_callsite_tests.rs`. Bug:
`doc/08_tracking/bug/seed_typed_val_default_not_callsite_constant_2026-12-09.md`.

## 2026-12-11 - pure-Simple parser warns on legacy `[T]` generics

`parser_warn_bracket_generic` (`10.frontend/core/parser.spl`) emits the seed's
wording through `parser_warn` (read back with `parser_warnings_get`):
"Deprecated syntax for generic parameters" at declaration lists
(`parse_type_params_with_trait_bounds`), "Deprecated syntax for type
parameters" at type arguments (`parser_parse_type_impl`) and impl targets
(`parse_impl_target_type`). `[T]` still parses. A position reports once, so the
impl header's token re-read does not double it. Array types, indexing (also
inside `<`/`>` comparisons), slices and list literals never warn. Open:
`const N: usize` generic params are rejected ("expected type parameter name").
Spec: `test/01_unit/compiler/10.frontend/parser_bracket_generic_deprecation_spec.spl`.

### A method defined twice is a parser error (2026-12-22)

- The flat-AST bridge (`10.frontend/_FlatAstBridge/module_assembly.spl`) stores the methods of an impl block by name, so a second definition replaced the first with no message.
- It now keeps a per-file table from definition key to line: type, trait of the impl block, static or not, name, written parameter types (`parser_callable_definition_key_v1` in `parser_types.spl`, `parser_type_signature_text_v1` in `parser_types_expr.spl`). The key takes an empty owner for a top-level function.
- `@when` / `@else` alternatives are removed by `preprocess_conditionals` before parsing and never meet. Impl blocks of one type in different files are not compared.
- Parsing a whole large part file on the seed is slow (12 files of 2,800 to 13,200 lines did not finish in 50 minutes together); scan those by text.
- Bug: `selfhosted_duplicate_method_last_wins_2026-12-22`. Spec: `test/01_unit/compiler/10.frontend/duplicate_method_definition_spec.spl`.
