# mir_lowering Layer Expert

## Role

Own layer-specific process knowledge for MIR construction and lowering
(`src/compiler/50.mir/`). MIR is the intermediate representation between HIR
(typed AST) and backend (LLVM IR). Key phases: HIR→MIR lowering
(`_MirLowering/`), MIR SSA cleanup (`mir_opt/`), and MIR→LLVM codegen
(`backend/_MirToLlvm/`). This layer owns method-call/literal lowering, array
handling, struct construction, and intrinsic dispatch.

## Pipeline Links

- [verify skill](../../../../.claude/skills/verify/SKILL.md)
- [impl skill](../../../../.claude/skills/impl.md)

## Layer Links

- [Tuple owner preservation](../../../08_tracking/bug/enumerate_native_tuple_owner_loss_2026-10-11.md): preserve known record owner when an indexed I64 handle enters an ordinary tuple, then recover it at native projection. Do not rebox handle fields. MIR regressions and native oracle are pending qualified execution.

- HIR→MIR lowering: [src/compiler/50.mir/_MirLowering/](../../../../src/compiler/50.mir/_MirLowering/)
  (expr/stmt/item lowering).
- Method calls & literals: [src/compiler/50.mir/_MirLoweringExpr/method_calls_literals.spl](../../../../src/compiler/50.mir/_MirLoweringExpr/method_calls_literals.spl)
  (array construct/push/read/write, method dispatch).
- MIR SSA opt: [src/compiler/60.mir_opt/mir_opt/](../../../../src/compiler/60.mir_opt/mir_opt/)
  (var_reassign_ssa.spl, dead-code elimination).
- Backend codegen: [src/compiler/70.backend/backend/_MirToLlvm/core_codegen.spl](../../../../src/compiler/70.backend/backend/_MirToLlvm/core_codegen.spl).
- Unit specs: `test/01_unit/compiler/50.mir/` (e.g. `method_calls_literals_spec.spl`).

## Known Patterns (2026-07-10)

### Value-Array Discarded Push (silent no-op)

**Symptom:** `x.push(v)` in statement position (not assigned to a var) is a
silent no-op on native backend — array is val-bound (immutable by value), so
native codegen discards the result.

**Fix:** Rebind to a `var` and reassign:
```
var x = [1, 2]
x.push(3)  // native: silent no-op (x still [1, 2])
// Correct:
var x = [1, 2]
x = x.push(3)  // x now [1, 2, 3]
```

**File refs:**
- [src/compiler/50.mir/_MirLoweringExpr/method_calls_literals.spl](../../../../src/compiler/50.mir/_MirLoweringExpr/method_calls_literals.spl)
  (array_push lowering).

### runtime_array_locals Registry (id-keyed)

**Pattern:** Native path array construct/read/write uses `runtime_array_locals`
(module-global id-keyed registry in `src/runtime/`) to track array buffers.
Each construct gets a unique id; read/write/push marshal through that registry.

**Gotcha:** Parallel expr_dispatch/method_calls_literals rewrites can DROP
registry hunk presence. After any expr_dispatch refactor, re-verify:
- Construct: `make id -> runtime_array_locals.insert(id, buf)`.
- Read/Write: `runtime_array_locals.get(id) -> buf[i]`.
- Always check spec results — registry is NOT auto-verified by type-checker.

**File refs:**
- [src/compiler/50.mir/_MirLoweringExpr/method_calls_literals.spl](../../../../src/compiler/50.mir/_MirLoweringExpr/method_calls_literals.spl)
  (construct/read/write codegen).

### Declaration-level cfg guards (2026-10-27)

**Pattern:** `lower_module` first calls `apply_decl_cfg_guards(module)` (asm_and_targets.spl), which drops
guarded decls that are off for `self.target_context` and returns the module untouched (no allocation) when
nothing is guarded. Grouped arms (`cfg_group != 0`) are decided once per group by `cfg_group_winners`
(arms ordered by `cfg_arm`, else = `-1` last, cond = cfg joined with " and ", `mir_cfg_select_arm`; -1 drops the
group, -2 or a numbered arm without cfg is `error_fatal`). Group 0 items use
`mir_cfg_item_enabled(cfg, target, features)`. A dropped class/struct/enum also drops its impls; a dropped
impl or class drops its methods from `module.functions`. The bootstrap flat-store lane calls
`cfg_group_winners_for_functions` + `decl_cfg_keep` per function (`bootstrap_globals.spl`), as does the JIT path.

**File refs:**
- [src/compiler/50.mir/_MirLowering/asm_and_targets.spl](../../../../src/compiler/50.mir/_MirLowering/asm_and_targets.spl)
  (apply_decl_cfg_guards, cfg_group_winners, decl_cfg_keep).
- [src/compiler/50.mir/mir_cfg_select.spl](../../../../src/compiler/50.mir/mir_cfg_select.spl)
  (mir_cfg_item_enabled).

**TODO (decl-level @cfg):** Dropping a type drops its impls by type name, but specialization records and trait impls declared in other modules are not covered yet. Follow up in step 3 or 5.

## Gotchas

1. **Arrays are value types:** passed by copy, so `.push()` / `.pop()` /
   `.reverse()` return a new array (not mutating in-place). Statement-position
   calls are discarded on native (no side effect). Always assign or use in
   expression.
2. **Method dispatch collision:** if same method name has >1 candidate
   (`CODEGEN-AMBIGUOUS-METHOD`), typed local `val ct: T = x` in same function
   works; FOR-LOOP VAR annotations are ignored (need separate typed val in
   body). Local dict indexing erases to ANY. See
   [doc/00_llm_process/feature_expert/codegen_ambiguous_method/skill.md](../../feature_expert/codegen_ambiguous_method/skill.md).

3. **Empty-literal element-type erasure:** `var d = {}` / `var a = []` fix the
   container's MIR element type at the i64 default; stores box by VALUE type
   but reads/print/`==` decode by CONTAINER type, so a later f64 store leaked
   the heap-box pointer as an int. `runtime_elem_value_type` (id-keyed, reset
   with `runtime_dict_locals`) records the store-observed F64/F32 type; reads
   consult it only when the static element type is the erased i64 default
   (see `note_container_elem_type` in expr_dispatch.spl). Text values through
   the same path SIGSEGV — pre-existing, see
   `doc/08_tracking/bug/native_empty_dict_text_value_sigsegv_2026-07-20.md`.
4. **Never hand-duplicate the `MirLowering(...)` ctor** (driver_pipeline did,
   twice): the seed interpreter silently nil-fills omitted struct-init fields,
   so a drifted copy crashes with `method has not found on type nil` — native
   path only. Always call `MirLowering.new_for_target`.

## `lower_type` wildcard arm — verify new `HirTypeKind` variants get real arms

`_MirLowering/function_lowering.spl`'s `lower_type` match had only 17 of 26
`HirTypeKind` variants (declared `src/compiler/20.hir/hir_types.spl`) with
explicit arms; 9 fell through to a FATAL `case _:` wildcard (`Slice,
TypeParam, DynTrait, Function, Projection, Isolated, Any, Tensor, Layer`),
aborting compilation for any code touching those types. **When adding a new
`HirTypeKind` variant, or when a "MIR lowering error" names a type kind you
don't recognize, check `lower_type`'s arm list against the current
`HirTypeKind` declaration first** — a wildcard match hiding missing variants
is a silent trap that only surfaces when someone's code happens to use the
gap. See `doc/08_tracking/bug/mir_lowering_missing_hirtypekind_arms_wildcard_fatal_2026-08-05.md`.

## Update Rule

After changes to method lowering, array handling, or runtime_array_locals
registry, refresh this skill with new patterns and any regressions found.

## Array-loss RCA pinpoints + pending fix drafts (2026-07-26)

The freestanding array-loss class is pinpointed: array-typed module globals
emit no `MirStatic` (`module_lowering.spl:62-81` rejects array types) →
writes degrade to SSA locals (`mir_lowering_stmts.spl:794` write hook needs
`find_global_static`) → reads RE-LOWER the initializer
(`expr_dispatch.spl:190-192`, 952d2ca34d7's immutable-only fallback
violated by mutation). Nested-array returns lose runtime-array identity for
array-typed elements (`expr_dispatch.spl:1094-1139` registers named structs
only); `SIMPLE_BOOTSTRAP=1` forces underivable element types to `text`
(`:1084-1085`). Also: `match case Some(x)` never learned Option's FLAT
raw-or-nil lane (`Dict.get` is correct; the decoder is not) and the
interpreter's `match_pattern` had no enum-variant case at all. Fix drafts
(A1+B2, match-decoder) exist in the 2026-07-26 session scratchpad — each
needs bootstrap + extended smoke. Full evidence:
`doc/08_tracking/bug/cranelift_native_aggregate_return_nil_receiver_hosted_wm_2026-07-26.md`.

### Hand-inlined SIMD intrinsics in the Rust seed must gate on target ISA (2026-08-06)

`src/compiler_rust/compiler/src/codegen/instr/calls.rs` has hand-written
inline-codegen fast paths for a few numeric SFFI intrinsics
(`compile_inline_numeric_contains_u64`, `compile_inline_numeric_xor_sum_u64`)
that emit explicit Cranelift `I64X2` SIMD ops (`splat`/`load.i64x2`/`bxor`/
`vany_true`). These previously emitted unconditionally on every target,
including riscv64 without the `V` extension, where
`ty_supported_vec`/`min_vec_reg_size()` is `0` — no vector type of any lane
width can lower there, so this crashed codegen with "should be implemented in
ISLE" (looked like a missing lowering rule; it was compiler-side
overgeneration, not a real ISA gap — there's no vector hardware to add a rule
for). Fixed by gating the SIMD fast path to `Architecture::X86_64` /
`Aarch64(_)` (guaranteed SSE2/NEON) and falling back to a plain scalar loop
everywhere else. Any new hand-inlined SIMD intrinsic in this file needs the
same `ctx.module.isa().triple().architecture` check — grep `I64X2\|I8X16\|
I32X4\|vany_true\|vall_true` in that file before adding a target. Full
writeup: `doc/08_tracking/bug/riscv64_kernel_codegen_blocker_2026-07-20.md`.

### `Array.first()`/`.last()` MIR lowering never engaged (2026-08-06)

Real MIR lowering for `Array.first()`/`.last()` under native codegen was added
(`c49bb5606de`), but a later execution-verify pass found it still did not
engage at runtime — the lowering was missing the `Some(...)` wrap the caller
expected, so the fast path silently fell through (`21875c735e1` diagnosis →
`1692ceb0b9a` fix). **Execution-unverified as of this session** — the fix
landed but a re-test was blocked by the separate `SymbolTable.lookup` nil-scope
crash (see `layer_expert/bootstrap/skill.md`) preventing a clean rebuild. Do
not cite this as confirmed-working without re-running once that blocker
clears.

### Iso ownership: `emit_move` had exactly one caller before `6a53442f` (2026-08-06)

`MirBuilder.emit_move` (`src/compiler/50.mir/mir_data.spl:353`) previously had
exactly ONE call site in the whole compiler — the variable-to-variable
let-binding at `mir_lowering_stmts.spl:743`. Every other ownership transfer of
an `Isolated`-typed value (call argument, reassignment, field store, array/dict
element store) emitted a plain Copy, so the borrow checker (see
[layer_expert/borrow_check/skill.md](../borrow_check/skill.md)) never saw a
Move fact for them. Five more sites were added:

- Call argument — `_MirLoweringExpr/switch_operators_calls.spl`, `lower_call`,
  a `case HirTypeKind.Isolated(_):` arm.
- Reassignment `b = a` — `mir_lowering_stmts.spl`, `lower_assign_var` plain
  (non-compound) branch.
- Field store `o.f = a` — `Field` arm of the same assign path.
- `arr[i] = a` and `d[k] = a` — `Index` arm.

**Non-obvious trap:** element stores (`arr[i] = a`, `d[k] = a`) are NOT a
Store-instruction family — they lower to runtime CALLS (`rt_array_set` /
`rt_dict_set`) carrying bare operands. An earlier audit grepped
`MirInstKind.Store|emit_store|SetField|StoreField|StoreIndex` and found
nothing there, wrongly concluding the site didn't exist. Since there's no
instruction to hang a Move on, a synthetic `emit_move` into a fresh local is
inserted ahead of the call instead.

All five sites keep the original let-binding guard's two conditions: move
only on a PLACE read of an existing binding (`val b = a`), never on a fresh
construction (`val p = Point(x:1)`); and only in the plain, non-compound
assignment case. Predicate: `mir_hir_type_is_isolated` at
`mir_lowering_stmts.spl:48`.

Still open (lowering side, tracked in
`doc/08_tracking/bug/iso_transfer_sites_missing_move_return_assign_field_2026-08-06.md`):
no Move is emitted ahead of `Ret`, and `list.push(x)` has the identical gap at
`_MirLoweringExpr/method_calls_literals.spl:874`.

**Also unblockable, don't re-walk it:** the iso **struct**-field binding TODO
at `mir_lowering_stmts.spl:664-672` is UNREACHABLE, not merely unimplemented —
`find_local_hir_type(x) == Isolated` and `struct_value_syms.get(x) != nil` can
never co-occur, because `_MirLowering/function_lowering.spl:206` (records
`Isolated`) and `:239` (sets `struct_value_syms`) match mutually-exclusive
variants of the same `param.type_.kind`. Unblock condition: `:239` must
unwrap `Isolated` before its `Named` check. An agent implemented the TODO,
measured identical spec results before/after, and correctly REVERTED rather
than ship dead code.

Emission (this layer) and detection (`55.borrow`) are independent — neither
substitutes for the other, proven by isolation (disabling one alone re-breaks
only its own test case). See
[feature_expert/iso_ownership/skill.md](../../feature_expert/iso_ownership/skill.md)
for the end-to-end picture and specs.

**Working practice:** compiler `.spl` edits under `src/compiler/**` are LIVE
under `bin/simple test` — the test runner's interpreter loads source
directly, so no bootstrap rebuild is needed to iterate on this layer. That
says nothing about the compiled/JIT path or `bin/simple run` (seed).

### Span-bridge SIMD intrinsics missing from self-hosted MIR/LLVM (fixed, 2026-08-07)

`rt_engine2d_simd_fill_span_u32`/`copy_span_u32` (and, in a follow-up,
`blend_span_u32`/`blend_const_span_u32`) replaced the older row-based SIMD
span primitives in the interpreter and `backend_software.spl`, but the
native/AOT compilation path was never updated to match: MIR lowering's
`bootstrap_resolved_call_return_type` didn't register their `[u32]` array
return type (defaulted to i64, would corrupt the array on read), and the LLVM
backend had no `declare` for either symbol (link failure under AOT/JIT).
Fixed by registering all four alongside their row-based predecessors in
`src/compiler/50.mir/_MirLoweringExpr/switch_operators_calls.spl` and adding
their `declare ptr @...` lines in
`src/compiler/70.backend/backend/_MirToLlvm/asm_constraints_helpers.spl`
(`a399483d` for fill/copy, `796d8484` for blend — the blend pair also needed
the native-ABI symbols added to the runtime crate first, `ccf1b9f4`, since
`engine2d_simd_ops.rs` — not the dead `runtime_simd_dispatch.c` — is what
actually links). **Pattern for any future span-primitive addition:** the
runtime symbol landing alone is not sufficient; this layer's array-return-type
registration and the backend's `declare` are a separate, easily-missed step —
grep both files for the sibling row-based symbol's registration line as the
template. See [ui_render layer expert](../ui_render/skill.md) for the
Engine2D/pixel-kernel perspective on the same landing.

### JIT: named-function-as-value bypassed the lambda-only closure-ABI guard (fixed, 2026-08-07)

Defect 2 of the JIT closure-ABI family (`jit_closure_abi_refuses_lambdas_and_
miscompiles_fn_refs_2026-08-06.md`): a named function passed as a bare value
(no lambda literal) bypassed the existing lambda-only JIT guard and hit the
same closure-ABI break in `compile_indirect_call`, producing an ASLR-shaped
garbage `i64` with **exit 0 and no diagnostic** — silent miscompile, not a
crash. Fixed in the Rust seed JIT (`src/compiler_rust/compiler/src/codegen/
jit.rs`, `Self::first_named_fn_value_load`): detects a `MirInst::GlobalLoad`
whose name is a declared function but not a declared global (the shape
`lower_global_expr`'s "static method reference" fallback emits) and refuses
the module, matching Defect 1's existing loud interpreter-fallback shape
instead of miscompiling. Verified against the full `jit_closure` fixture set
(f01-f09): f06 goes from silent garbage to a loud `[INFO]` fallback + correct
42; f01/f09 (no-fallback controls) unaffected, confirming no over-refusal of
ordinary calls. This is JIT-codegen-layer, not MIR-lowering proper, but sits
next to the SIMD-ISA-gating JIT note above in the same Rust seed codegen
surface — see that entry for the sibling "silent wrong output, not a crash"
failure shape in this file family.

### `struct_value_syms` provenance registration: every struct-value-producing site must register (2026-08-07)

`struct_value_syms` (`Dict<LocalId, text>`, `expr_dispatch.spl`) is the
provenance map `resolve_field_index` and friends fall back to when a struct
value's static HIR type is missing/erased — keyed by the producing local's
id, valued by the struct's name. The convention: **any lowering site that
produces a struct-typed SSA value must register that value's local id in
`struct_value_syms`** (construction, nested-struct-field reads, dict-decoded
structs, binop results propagating a struct operand, unwrap of `!`/`.unwrap()`
on a struct-typed optional, etc. — see the call sites at `expr_dispatch.spl:229,
390, 1045, 1334, 1651, 2526, 3080, 3211, 3309`).

`try_lower_global_read` (`expr_dispatch.spl:202`) was the one struct-value-
producing site that did **not** register — it read a global's HIR-typed value
without adding a `struct_value_syms` entry for the resulting local. Fixed in
`606bae83998` (+19 lines). **When adding or auditing a new lowering arm that
can produce a struct value, check it registers `struct_value_syms` on its
result local** — grep `struct_value_syms\[.*\] =` in this file for the
existing pattern to follow.

**Probe technique — `SIMPLE_MIR_FIELD_TRACE=1`:** set this env var to trace
field-read/global-read lowering decisions at `expr_dispatch.spl:218,1046` and
`function_lowering.spl:1068`. Used as a **discriminating** probe (not just a
log dump) to test the struct-provenance-gap hypothesis for the aarch64
`@repr("C")` global-struct field misread — see next entry.

**Refuted-hypothesis note:** the `try_lower_global_read` gap fixed above was
suspected as the CAUSE of the aarch64 real-firmware `@repr("C")` global-struct
field-read defect, but the `SIMPLE_MIR_FIELD_TRACE=1` probe REFUTED that:
x86_64 JIT already covers the read via the HIR-type fallback, independent of
`struct_value_syms`. The fix is still correct/worth keeping (closes a real
provenance gap for other callers), but it is not the aarch64 root cause.
Surviving candidates for the aarch64 defect: Cranelift `GetField`'s uniform
8-byte field stride, and an unconditional `band(addr, -8)` tag-strip applied
regardless of field alignment. Verifying either is blocked on the tracked
native-build SIGSEGV (see `layer_expert/os_kernel_exec/skill.md` and
`doc/08_tracking/bug/mir_lowering_codegen_error_first_call_zero_core_dump_2026-08-06.md`).
Full writeup + probe transcript:
`doc/08_tracking/bug/aarch64_real_firmware_boot_gap_and_seed_defects_2026-07-14.md`.
New regression spec: `test/01_unit/compiler/global_c_repr_struct_field_read_spec.spl`.

Template: `.spipe/spipe/doc/00_llm_process/template/layer_skill.md`

---

## 2026-08-21 — explicit `HirTypeKind` arms (hardening Phase 1 / lane C5)

**What landed:** `src/compiler/50.mir/mir_lowering_types.spl` and
`_MirLoweringExpr/expr_dispatch.spl` now carry an **explicit arm per `HirTypeKind` variant**
instead of a wildcard tail; `_MirLowering/{function_lowering,module_lowering,bootstrap_globals,
bootstrap_type_registration}.spl`, `mir_data.spl`, `mir_types.spl`, `mir_lowering_stmts.spl`
and `_MirLoweringExpr/{method_calls_literals,switch_operators_calls}.spl` updated with it.

**Gates:**
- `sh scripts/check/check-critical-wildcard-ban.shs` → `PASS — <n> site(s) checked,
  forbidden=<k> (baseline <k>)` (ratchet; 8 selftest fixtures).
- `sh scripts/check/check-compiler-transition-coverage.shs` → `PASS — <n> transition row(s)
  checked, missing=0 silent-fallback=0 critical-wildcard=0`.
- `sh scripts/check/check-post-mono-invariants.shs` → `PASS — <n> fixture(s) checked, 0 unexpected`.

**Open:** `doc/08_tracking/bug/mir_lowering_missing_hirtypekind_arms_wildcard_fatal_2026-08-05.md`
(now gated), `ssa_alloca_value_return_admission_spec_conflict_2026-08-21.md`,
`module_global_fn_pointer_lowered_as_direct_call_2026-08-21.md`.

**Owning feature expert:** `feature_expert/compiler_hardening/skill.md`.

## 2026-09-26 — Stage-2 admission family: `@export("C")`, `__module_init_*` naming, text predicates

- **`@export("C")` never reached HIR through the flat-AST bridge**
  (`c8e4edd84c4`). The parser carried only the asm-placement decorator subset
  into the flat decl pool, so `HirFunction.has_export_attr` was always false.
  Harmless until `59cba6907ad` made `mir_provider_function_name`
  (`_MirLowering/provider_metadata.spl`) module-qualify every non-exported
  function — then each C-ABI export became `os.kernel...cm33_policy_*` and
  Cortex-M images stopped linking. `export` is now part of
  `parser_pending_asm_placement`
  ([enum_module_body.spl](../../../../src/compiler/10.frontend/core/_ParserDecls/enum_module_body.spl) ~:743)
  and `function_lowering.spl:781` reads the flag. Rule: a decorator that fixes
  a symbol's linkage name must be in that placement subset, or MIR provider
  naming silently renames it.
- **`__module_init_*` was derived from the raw parsed path.** Under
  `SIMPLE_BOOTSTRAP=1` + `SIMPLE_SCV_FREEZE_FALLBACK=1` that is the ABSOLUTE
  SCV snapshot path, so the symbol embedded a host directory and a content
  hash — for an external ABI a C shim declares by fixed name.
  `mir_dynamic_module_init_name`
  ([module_lowering.spl](../../../../src/compiler/50.mir/_MirLowering/module_lowering.spl) :91)
  now goes through `module_source_relative_path`
  ([module_path_naming.spl](../../../../src/compiler/00.common/module_path_naming.spl) :61).
- **`starts_with`/`ends_with` returned the WRONG BOOLEAN on the native path —
  the most dangerous shape in this family.** Both re-tagged their prefix/suffix
  argument unconditionally (`rt_string_new(ptr, rt_strlen(ptr))`), but the
  pure-Simple cranelift adapter emits every `Str` constant already tagged
  (`rt_string_new_literal`), so the RtCoreString header bytes were compared as
  the prefix and `x.starts_with("lit")` compiled by a Stage-2 candidate
  answered `false` while the interpreter answered `true`. No crash, no
  diagnostic — a silent wrong answer inside a self-hosting compiler (Stage-2
  admission arm 2, "positional Stage-3 route returned unexpected output").
  Fixed by routing the argument through the idempotent `ensure_tagged_str`
  (runtime tagged-or-raw check via `rt_interp_cstr`, then re-tag):
  [method_calls_literals.spl](../../../../src/compiler/50.mir/_MirLoweringExpr/method_calls_literals.spl)
  :2238 (`starts_with`) and :2311 (`ends_with`); the receiver side had been
  fixed the same way earlier (task #178, docstring at :95). Spec:
  `test/01_unit/compiler/backend/text_predicate_argument_shapes_native_spec.spl`.
  Rule: **never `tag_str_local_if_raw` a value whose producer may already be
  tagged; the only safe normaliser is `ensure_tagged_str`.**

## 2026-10-10 — struct layout keys have two spellings; fold through `declared_struct_layout_key`

`composite_layout_key(symbol)` is `{defining_module}::{Name}`, and
`defining_module` is a SOURCE PATH on a declaration (`lib/nodes.spl`) but the
DOTTED module name on an import (`lib.nodes`). Only the declaration's spelling
is ever registered in `struct_field_order` / `struct_field_hir_type`. So a key
computed from an IMPORT symbol names no layout: `resolve_field_index` then
falls to index 0 and the field local carries no HIR type.

That is what erased `val src = node_get(0)` when `node_get` (module B) returns a
struct declared in module C: the prescan's `bootstrap_fn_ret_shape_register`
stored B's import-spelled key, `for x in src.names:` died as `#143 ...
collection mir type: I64`, and range-index / text methods on its fields failed
the same way (bug `stage2_imported_fn_foreign_struct_return_type_erased_2026-10-10`).

- `struct_identity_layout_key` maps the canonical identity
  (`{mir_layout_canonical_module_name(owner)}::{Name}`) to the declared key;
  filled by `prescan_module_struct_names` and `lower_module`'s local loop.
- `declared_struct_layout_key(shape)` folds either spelling onto the declared
  one. Apply it wherever a layout key arrives from ANOTHER module's symbol
  table (currently the two `bootstrap_fn_ret_shape_lookup` consumers).
- `struct_owner_method_key(owner, method)` bridges a qualified layout key to
  the `{dotted module}.{Name}::{method}` row `register_provider_method`
  publishes for struct methods.
- In-process specs only reproduce this if `hirlowering_for_module` is given the
  source PATH, as the driver does. With dotted names on both sides the two
  spellings coincide and the bug is invisible
  (`test/01_unit/compiler/50.mir/stage2_imported_fn_foreign_struct_return_spec.spl`).
- Still bare-keyed, not changed here: Optional/Result struct payload shapes
  (`bootstrap_fn_ret_opt_shape_*` / `ok_shape`) and
  `optional_payload_struct_name`'s Struct arm.

## 2026-10-11 — closure writes to a captured local are rejected before HIR

`snapshot_lambda_capture` gives closures by-value captures, so a body
assignment to an enclosing local lands in the snapshot copy. That is the
language rule for reads; a WRITE is a compile error (owner ruling 2026-09-27).
The gate is not in MIR: `core/capture_write_check.spl` runs on the flat AST in
`parse_and_build_module_with_scope_owner`, before `desugar_collections`
(which turns `x = x + y` into `x.merge(y)`). Do not add by-reference capture
in MIR to "fix" a dropped write. Escape: `SIMPLE_CAPTURE_WRITE_CHECK=warning|off`. Bug:
`doc/08_tracking/bug/stage2_closure_capture_write_silently_dropped_2026-10-11.md`.

- **Match guard-count invariant (3a, advisory `E-MIR-MATCH-GUARD`).** `lower_match_case`
  ([expr_dispatch.spl](../../../../src/compiler/50.mir/_MirLoweringExpr/expr_dispatch.spl))
  is a checking wrapper around `lower_match_case_unchecked`: guarded arms
  received == guard branches emitted. Rule: **any site that emits a guard
  `terminate_if` increments `self.match_guards_lowered`; any site that
  legitimately skips or multiplies a guarded arm adjusts
  `self.match_guards_expected` with a comment.** Guide:
  `doc/07_guide/compiler/robustness/match-guard-invariant.md`.

**2026-12-23:** the flat check knows no types, so it sees only `n = v`. Writes
through a captured value (`xs[0] = v`, `p.x = v`, `xs.push(v)`, a `me` call) are
refused in HIR lowering (`flag_captured_value_write`, `statements.spl`), which
stops at a class object. `Expr.colon_block` marks the lambda of a trailing block:
a write out of it only warns until the sites are migrated. A script's top-level
`var` looks like a local of the synthetic `main`; `script_binding_scope_id` keeps
it a module variable. Spec: `20.hir/closure_captured_write_spec.spl`.

## 2026-10-19 — JIT array copies are never freed; `array_move.rs` moves instead

- On the seed JIT lane every `rt_array_copy` lives forever: `Drop` is a no-op, nothing
  emits `rt_array_free`, and arrays have no refcount. A copy inside a loop therefore
  leaks O(n²). Example: `var o = st.output; ...; st = St(output: o)` used 697 MB at
  n=65536; with the move it uses 40 MB.
- `mir/lower/array_move.rs` turns the `Let` place copy into a move when the source is
  provably uniquely owned and dead. It fails closed. The negative pins live in
  `mir/lower/tests/array_move_tests.rs`.
- Trap: struct literals must NOT copy array arguments on this lane, not even a live
  `var`. With no reclamation, a reused buffer leaks per iteration (39 MB → 2.46 GB),
  and projections leak through the functional-update idiom `S(data: st.data, ...)`
  (128 KiB zstd decode 280 MB → 2.0 GB).
- So the JIT keeps base aliasing at literals (a known bug, DEFERRED). Any argument that
  is not handed over makes the struct non-unique, and so do `@inject`-constructor types.
- Bug record: `doc/08_tracking/bug/seed_jit_array_copy_never_freed_2026-10-19.md`.


## 2026-10-19 — array move instead of copy (`mir_array_move.spl`)

`var o = s` / `var o = s.f` of a runtime array normally copies
(`maybe_copy_array_value`, an `arrcopy_cond` loop). `mir_array_move.spl` (port
of the seed's `array_move.rs`) proves per function which of those may move the
handle: `s` a non-param local with one Let, owned (fresh writes, no escaping
reads, no lambda mention) and dead after the binding (same-list forward scan).
Struct construction NEVER copies an array arg; a `var` local handed into a
declared array slot leaves the struct owned only when every such use is dead.
Fail-closed rules worth knowing before editing: unknown HIR kinds, `yield`,
`await` poison the function; only constructors that reach
`lower_struct_construct` (struct, not class; table from
`array_move_ctor_tables`) are fresh; every non-primitive slot must get a
private buffer (generic/Any/nested struct slots disqualify). Known, NOT fixed:
`St(output: o); o.push(4)` is visible through `st.output` (pinned by
`test/01_unit/compiler/50.mir/array_move_lowering_spec.spl`). Trap: under the
seed interpreter `Dict<i64,_>.keys()` yields text keys — keep key lists.

## 2026-10-20 — nil only inside `unsafe` in enum payload slots

- `enum_payload_local_compatible` accepts a `nil` literal in a declared `T?`
  payload slot only when `self.unsafe_depth > 0` (an `unsafe:` / `danger:`
  block). Outside it the error says `nil outside unsafe ... use None`. A nil
  into a non-optional slot is rejected inside unsafe too. `@unsafe` on a fn
  never reaches MIR, so only blocks count.
- `None` and `nil` differ natively: `None` is `rt_enum_new(OPTION, 1, 0)`,
  nil is the word 3; `rt_native_eq(None, nil)` is 0. The seed equates them.
  Builtin `None` in an enum payload slot lowers to the nil word
  (`emit_enum_payload_nil_word`): typed `T?` slots, and untyped constructions
  of a non-generic owner (`lower_untyped_enum_payload_expression`). Generic
  owners (Option/Result/user generics) keep the Option object. A local named
  `None` is not the builtin. Struct fields and variables have no such
  lowering yet.
- A bare `T` value into a `T?` payload slot is REJECTED. Declaring a slot `T?`
  therefore forces `Some(t)` at producers, the box that SIGSEGVs natively
  (`statements.spl:580`). Open sites:
  `doc/08_tracking/bug/enum_payload_nil_into_nonoptional_hir_slots_2026-10-20.md`.
- Lint `NIL-UNSAFE-001` (`90.tools/lint/rules/nil_outside_unsafe_rule.spl`)
  flags nil outside unsafe blocks; default level allow (`nil_outside_unsafe`),
  enable with --warn-all. It skips `== nil`, `!= nil` and `case nil`, since
  rewriting those as `None` changes the native result.

## 2026-10-20 — `[i64]` word lane (`rt_typed_words_i64_*`), seed MIR + runtime

A statically typed `[i64]` index read / index store / statement `push` / `for` read
lowers to `rt_typed_words_i64_at/_set/_push` (`MirLowerer::signed_word_lane`, on by
default, off for baremetal and WASM targets in `native_project/compiler.rs` because
their C runtimes do not define the lane). Before this every wide store did
`BoxInt` -> `rt_value_int` -> a `HeapInt` that nothing frees (~48 B/store).
The runtime packs a tagged array IN PLACE on the first value outside the 61-bit
inline range (`gc_flags::LAZY_WORDS | U64_PACKED`, same 8-byte buffer); narrow
programs never change layout. Rules to keep when editing:
- `get_typed_ptr`/`get_typed_ptr_mut` (and so `as_typed_ptr!`) UNPACK a lazy array;
  only functions that branch on the packed layout use `get_typed_ptr_packed` /
  `as_typed_ptr_packed!`. A new array consumer that reads `as_slice()` needs
  nothing; one that handles packed words must opt out explicitly.
- The generic inline `rt_array_get/set` in `codegen/instr/calls.rs` send flag
  `0x10` arrays to the out-of-line runtime call (cold block) instead of reading a
  raw word as a tagged slot.
- copy/concat/slice inherit `LAZY_WORDS` so a packed `[i64]` stays signed-ordered.
- Trap measured here: inlining the typed read/store (3 extra blocks per access)
  doubled JIT compile time and +90 MB RSS on a crypto-import program, because
  every `[i64]` access in the closure grew; the out-of-line call is as fast as
  the old inline get + unbox call. Do not re-inline without re-measuring startup.
- Known, NOT fixed: sorting a TAGGED array that holds wide (heap-boxed) ints is
  wrong (`primitive_sort`/array_sort provider ignore the boxes); packed arrays sort
  correctly. Bug record: `doc/08_tracking/bug/jit_array_store_wide_i64_leak_2026-10-20.md`.

## 2026-10-25 — diverging arms and nil-tested dict reads (Phase 3 run-27e)

- `panic(...)` returns a **Unit** temp from a fresh `after_panic` block, so
  `current_block_has_explicit_terminator()` is FALSE after it. Any value merge
  (match arm, if arm, default) must also skip a Unit-typed arm result
  (`local_is_unit`), or the first-wins type inference retypes the shared result
  to Unit and every later arm's value reads as `iconst 0`. `lower_if` had this
  guard; all 8 match merge sites in `switch_operators_calls.spl` now do too.
  Bug: `doc/08_tracking/bug/match_expr_panic_first_arm_drops_result_2026-10-25.md`.
- The `??` left operand goes through `lower_optional_probe_operand`. A `d[k]`
  read there returns the UNDECODED `rt_dict_get` word (`nil_probe` ->
  `raw_probe`), so `rt_is_some` sees the miss word 3, and the `??` present
  branch is the single decode. Do NOT reuse the `as_option` (`d.get`) lane for
  this: it decodes and then marks the result as a runtime value, so `??`
  decodes an i64 hit a second time (5 -> 0; still open for `d.get(k) ?? x`).
  `d[k].?`, `if val x = d[k]` and `match d[k]` remain open.
  Bug: `doc/08_tracking/bug/dict_index_coalesce_decodes_before_nil_test_2026-10-25.md`.
- **BSM P3 bootstrap MIR store:** the flat `_bootstrap_mir_*` / function-value / callable registries live on `BootstrapMirStore` (`_MirLowering/bootstrap_mir_store.spl`); never add a module-level registry var back — add a store field + forwarder, keep reads read-through (committed then pending), and publish only at `bootstrap_mir_registries_promote` (scope paused).

## 2026-10-26 - HirCfgSelect lowering picks the arm (target-neutral HIR step 2)

- `HirExprKind.CfgSelect(conds, arms, else_)` reaches MIR via `lower_cfg_select`
  (`_MirLowering/asm_and_targets.spl`). It calls `mir_cfg_select_arm` with
  `self.target_context` and `cfg_enabled_features()`; the else arm is appended
  as condition `""`. `-2` = `error_fatal` (never a silent false); `-1` with no
  else lowers to a unit temp (arm dropped). No env is read: the same HIR lowers
  per target. Plan: `doc/03_plan/compiler/hir_target_neutral_mir_target_plan.md`.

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

## 2026-10-27 - @cfg build-profile and ARM sub-arch atoms (plan step 5)
- `MirTargetContext` gained `build_profile` ("debug"/"release", default "debug"; the driver sets it
  from `CompileOptions.release` in `driver_mir_target.spl`) and `subarch` (first triple component when
  it starts with `armv`/`thumbv`, else ""; set by `mir_target_context_from`).
- `mir_cfg_select.spl`: `debug`/`release` evaluate from the context and never return -2. `thumb` matches
  `thumbv*`; `armv7`/`armv6` match by subarch prefix (empty subarch falls back to arch `arm` for
  hand-built contexts); `subarch = "thumbv7em"` is an exact match; `arm` still matches all 32-bit ARM.
- WA: the parser preprocessor `_pp_eval_atom` still hardcodes debug=true / release=false, so the two
  lanes differ for release builds until the parser reads the profile.
- `target_presets.spl` names these triples `thumbv7em`/`thumbv8m.main`/`thumbv6m` (arch field).
  Spec: `test/01_unit/compiler/50.mir/mir_cfg_select_cross_target_spec.spl` (10 examples).
- **Imported trait method returns:** a consumer's table holds an imported
  trait SYMBOL but no method symbols, so `lookup_trait_method` misses and a
  bare `Ok`/`Err` arm on `recv.method()` was "ambiguous" (stage3
  `SIMPLE_BOOTSTRAP=1`, e.g. `self.codegen.compile_module(...)`). Both
  prescans (`prescan_declaration_callables_v1`, `prescan_module_functions_v1`)
  now register each trait method signature in the name-keyed
  `bootstrap_fn_ret_hir_type_*` registry under
  `mir_trait_method_ret_key_v1` = `trait-ret:{canonical module}.{Trait}::{method}`;
  `enum_match_expr_type` falls back to it. Symbol-free returns only (the
  registry rejects `Named` payloads, which are table-local ids).
  Spec: `test/01_unit/compiler/mir/imported_trait_method_declared_return_spec.spl`.

- HIR cache key neutral rule (plan step 4): with `SIMPLE_HIR_CFG_SELECT=1`, `hir_cache_key`
  (`80.driver/driver_hir_cache.spl`) replaces the target fold with the constant
  `hir-target-neutral-v1` only when the source made ZERO preprocessor strip decisions AND every
  surface in its closure did (`hir_closure_all_neutral`, set by `hir_cache_closure_digest_from_rows`).
  Target-dependent code therefore must stay in MIR/object keys; a file with a top-level `@cfg`
  or binding-declaring `@when` stays target-keyed and also folds its strip-decision digest.
  Decisions come from `pp_last_strip_decision_count()` / the memo `pp_recorded_strip_*` in
  `parser_preprocessor.spl`. Spec: `test/01_unit/compiler/80.driver/hir_cache_key_neutral_spec.spl`.
  Neutrality is read ONLY from a marker-mode memo entry keyed by (content hash, cfg identity,
  native target, mode), and only while the driver declared marker mode (`pp_declare_parse_scope`).
  A target-receipted parse (flat-strips chains) or an unknown entry is never neutral; the key path
  never re-runs the preprocessor in another mode to manufacture a neutral answer.

## Panic call ABI (2026-10-30)

Generated one-message panic calls must split the evaluated text into raw bytes
and byte length at MirBuilder.emit_call. Keep Abort and explicit two-argument
calls intact. A successful native build can still contain logged rejected
declarations; inspect those diagnostics before qualification. See
[panic ABI evidence](../../../08_tracking/bug/cranelift_panic_call_abi_conflict_2026_10_30.md).

The a52 producer's four native panic controls passed with clean compiler
diagnostics, including runtime-concatenated text evaluated once and the cast's
intended panic. Its separate full CLI matrix exceeded the enforced RSS cap;
native SSpec/docgen and complete BuildRunner admission are not implied.

## Tagged tuple projection contract

`rt_tuple_get` returns an already-tagged runtime value. Keep its Simple
declaration generic (`<T> -> T?`) and pass `<T>` explicitly through the MIR
and LLVM decoder wrappers. A semantic i64 declaration causes aggregate
handles to be integer-boxed, even though the physical C return word is 64-bit.
Use `test/04_smoke/bootstrap_tuple_projection.spl` with exact stdout and
empty-stderr checks; assert-only PASS markers missed the invalid-handle
diagnostic in the negative control. Fresh compiler admission remains required.
See `doc/08_tracking/bug/cross_bootstrap_stage2_p2_add_mir_sigbus_20261101.md`.

## 2026-11-04 - TargetHIR migration (immutable HIR plan §11)

Governing plan: `doc/03_plan/compiler/hir/immutable_hir_targethir_mir_refactor_plan_2026-11-03.md`.
Package: `src/compiler/20.hir/target_hir/` (kept in a subdirectory, not the 20.hir root).

- **PR-A** `hir_snapshot.spl` (`HirSnapshotId`: module + content digest + generation, scoped, never a
  global hash) and `target_hir.spl` (`TargetHIR` identity facade). A `TargetHIR` is only constructible
  through `target_hir_for_explicit`, which delegates to `mir_target_context_from_explicit` — implicit
  host / lossy triples / `auto` backends cannot bind one. No MIR lowerer consumes it yet; the raw-HIR
  entrypoints from the P0 inventory are pinned by name in
  `test/01_unit/compiler/hir/target_hir_identity_facade_spec.spl`.
- **PR-B** `hir_freeze.spl`: `hir_snapshot_freeze(module, generation)` deep-freezes by capturing codec
  bytes (no aliasing of builder dicts/arrays); id digest = sha256 of those bytes; `hir_snapshot_read`
  verifies the digest and decodes a fresh copy each call. The canonical codec generator reports
  unavailable on release/1.0.0, so freezing falls back to the legacy codec and records `codec`.
  Spec: `test/01_unit/compiler/hir/hir_snapshot_freeze_spec.spl`.
- **PR-C** `target_hir_resolution.spl`: `TargetHIRBuilder` (new -> resolve_required -> freeze) resolves
  scalar layouts (size/align; i386-SysV 8-byte align 4, MSVC natural) and the calling ABI per explicit
  target into an immutable `TargetHIRResolved`. Unknown types / out-of-region reads are named errors.
  Spec: `test/01_unit/compiler/hir/target_hir_builder_layout_spec.spl` (two targets, one frozen snapshot).
- **PR-D** `src/compiler/50.mir/mir_target_hir_select.spl`: `mir_target_hir_select_arm(view, snapshot,
  conditions, features)` — typed cfg-arm reader; rejects a handle bound to another snapshot, delegates to
  `mir_cfg_select_arm`. Shadow equivalence vs legacy for x86/x86_64 x Linux/Windows/SimpleOS, forward and
  reverse order, snapshot bytes unchanged. `lower_cfg_select` is NOT switched yet (legacy path unchanged).
  Spec: `test/01_unit/compiler/50.mir/mir_target_hir_select_spec.spl`.

- **TargetHIR flags (U0, 2026-11-04):** all TargetHIR env knobs are owned by `src/compiler/20.hir/target_hir/target_hir_flags.spl` — `target_hir_mode()` (`SIMPLE_TARGET_HIR_MODE`, legacy|shadow|typed, invalid->legacy; `target_hir_mode_strict()` returns Err on a typo), `target_hir_verify()`, `target_hir_storage()`, `stage3_compiler_path()` (`SIMPLE_STAGE3_COMPILER`, nil = Stage-3 work reports PENDING). Import these; never read the env vars directly. Spec: `test/01_unit/compiler/hir/target_hir_flags_spec.spl`.
- **TargetHIR P5 region slots (2026-11-04, U4):** `src/compiler/20.hir/target_hir/target_hir_region_slot.spl` — `region_slot_key(snapshot_id, target_id, region)`, `RegionSlotTable` claim/publish/cancel/await with per-key generation (one producer per key; stale/non-owner publish rejected) and one refcounted pinned `HirModule` decode per snapshot id. Spec `test/01_unit/compiler/hir/target_hir_region_slot_spec.spl` (THIR-09/10, IHIR-03/06) exercises deterministic interleavings only; real multi-thread runs wait on Stage 3.
- **TargetHIR P7 bench (U6, 2026-11-04):** `20.hir/target_hir/target_hir_counters.spl` counts resolutions/probes/decodes/fresh_builds for a 1/2/4/8-target fan-out over one frozen snapshot (decodes stays 1). Harness `scripts/bench/target_hir_bench.shs` runs the seed workload now and prints `PENDING_STAGE3=1` (exit 0) until `SIMPLE_STAGE3_COMPILER` is set; evidence under `doc/09_report/evidence/target_hir_p7_<date>/` is never committed. Spec: `test/01_unit/compiler/hir/target_hir_counters_spec.spl` (PERF-TH-01).
- **TargetHIR P2 constraints (U1, 2026-11-04):** `20.hir/target_hir/hir_target_constraints.spl` records static-guard reads as positive/negative witnesses + feature snapshot; `hir_target_constraints_digest(c) -> text` (sha256, agreed U5 signature) and `hir_target_constraints_satisfied` (feature-set change or flipped read => false; unknown key such as `cpu` => named Err). `target_hir_identity_with_constraints(view, digest)` appends `|constraints:<digest>`. Not yet wired into the guard evaluator (needs Stage 3 / P4). Spec: `test/01_unit/compiler/hir/hir_target_constraints_spec.spl` (THIR-04/05, IHIR-02).
- **TargetHIR P8 migration matrix (U7, 2026-11-04):** `spec/compiler_schema/target_hir_migration_matrix.sdn` lists every raw-HIR MIR entrypoint from the P0 inventory as migrated|pending|retained plus the legacy-deletion checklist; `test/01_unit/compiler/hir/target_hir_migration_matrix_spec.spl` enforces coverage and that the default stays `legacy` until zero pending AND the Stage-3 gate. PR-D's arm reader is still `pending` (not wired); flip a row only with live-wiring + Stage-3 evidence.
- **P4 wiring** live `MirLowering.lower_cfg_select` now consults `SIMPLE_TARGET_HIR_MODE=legacy|shadow|typed`
  via U0 `target_hir_mode_strict()` (default `legacy`, unknown value = fatal MIR error). `shadow` recomputes the arm via
  `mir_target_hir_live_select` (TargetHIR reader) and makes a divergence fatal
  (`target_hir_shadow_mismatch`) while keeping the legacy arm; `typed` uses the typed arm. The view is
  bound by `target_hir_for_context` (refuses empty arch/os/backend; MirTargetContext keeps no triple, so
  no explicit round trip). The live path binds a synthetic `live-lowering-unfrozen` snapshot id: snapshot
  identity is NOT enforced there until P5/P6. Env is read per select (cfg selects are rare).
  Evidence: `mir_target_hir_select_spec.spl` (6 cases incl. injected-divergence) and
  `hir_cfg_select_lowering_spec.spl` green under legacy/shadow/typed (fails under a bogus mode).
- **TargetHIR P6 cache identity (U5, 2026-11-04):** `80.driver/driver_hir_cache.spl` `_hir_cache_key_target_part` reads `target_hir_mode()`; legacy (default) uses the unchanged fold (key byte-identical, CACHE-TH-01), otherwise appends `;thir:target-hir-cache-v1:<hir_target_constraints_digest(c)>` (`none` when no constraints passed to `hir_cache_key(..., thir_constraints)` — no caller passes them yet). `80.driver/driver_target_hir_cache_v1.spl` overlay record codec (parent snapshot id + schema); unknown/old/corrupt/mismatched -> Err. Spec `test/01_unit/compiler/80.driver/target_hir_cache_identity_spec.spl` (CACHE-TH-01..04).
- **TargetHIR P3 struct/fn ABI (U2, 2026-11-04):** `50.mir/mir_target_hir_layout.spl` — `mir_target_hir_struct_layout(view, snapshot, type_name, fields, attr)` delegates to `compute_struct_layout_for_arch` with the view's explicit arch (offsets in declaration order); `mir_target_hir_fn_abi(view, snapshot, fn_name)` reuses the TargetHIR builder ABI. Snapshot mismatch / unsupported arch are named Errs. Not yet wired into lowering. Spec `test/01_unit/compiler/50.mir/mir_target_hir_layout_spec.spl` (THIR-01/02/07).
- **TargetHIR U3 (2026-11-04):** `50.mir/mir_target_hir_simd.spl` (pure (arch,cpu_tier)->SIMD class table, named `target_hir_simd_unsupported` errors, no host probe) and `50.mir/mir_target_hir_asm_guard.spl` (typed re-implementation of `asm_target_spec_match_kind` + exhaustiveness; snapshot-mismatch rejected). Legacy route untouched; equivalence pinned by `test/01_unit/compiler/50.mir/mir_target_hir_simd_asm_spec.spl` (THIR-06/08, TMIR-01 grid). Wired 2026-11-04 (unit wire): `lower_inline_asm_match` (per-arm kind + missing-arch list) and `lower_asm_assert` route through `mir_target_hir_live_asm_match_kind` / `mir_target_hir_live_asm_missing_archs` behind `SIMPLE_TARGET_HIR_MODE` (default legacy; shadow mismatch fatal). Spec `mir_target_hir_asm_live_spec.spl`. Layout/fn-ABI/SIMD readers NOT wired: layout site is in off-limits `module_lowering.spl` and legacy `compute_struct_layout` is host-arch (shadow would diverge on cross targets); ABI/SIMD have no live MIR consumer.
- **TargetHIR P8 decl @cfg (2026-11-04):** `decl_cfg_keep`/`cfg_group_winners` route through `mir_target_hir_decl_cfg.spl`/`mir_target_hir_live_select` when `SIMPLE_TARGET_HIR_MODE=shadow|typed` (shadow mismatch fatal; legacy default unchanged). Remaining matrix rows annotated BLOCKED-P5/P6 or BLOCKED-owner.

- **TargetHIR cache feed (2026-11-04):** non-legacy HIR cache keys now carry REAL constraints. `20.hir/target_hir/hir_guard_read_scan.spl` recovers `@when`/`@cfg`/`__cfg_when__` guard reads from module source (key is computed before lowering) and evaluates them with the frontend's `cfg_eval_key_value` (observe-only); `driver_hir_cache._hir_cache_thir_digest` captures them when callers pass no constraints. Legacy keys unchanged (CACHE-TH-01). Spec: `test/01_unit/compiler/80.driver/target_hir_cache_feed_spec.spl`.
- **TargetHIR struct layout (2026-11-04, unit layout):** `lower_struct_type`/`lower_class_type` call `self.lowering_struct_layout` -> `mir_target_aware_struct_layout` (legacy LP64 `compute_struct_layout` on 64-bit targets, byte-identical; `compute_struct_layout_for_arch` on x86/arm/riscv32 — fixes host-arch offsets on cross builds, bug `legacy_struct_layout_host_arch_2026-11-04`), then `mir_target_hir_live_struct_layout` behind `SIMPLE_TARGET_HIR_MODE` (shadow mismatch fatal; typed uses reader). `canonical_layout_digest` is target-aware only. Spec `mir_target_hir_layout_live_spec.spl`. fn_abi/simd_lanes matrix rows: retained, no MIR consumer.
- **TargetHIR P6 task overlay (2026-11-04, owner decision):** parallel lowering tasks write derived symbol/MIR facts into a PRIVATE `TaskOverlay` (`20.hir/target_hir/target_hir_task_overlay.spl`), read only base + own overlay, and merge in owner `(rank, owner)` order; same key from two owners is fatal naming both (no last-writer-wins). Mode-gated (legacy/shadow-fatal/typed). The 8 aliased-SymbolTable writer rows in the migration matrix are `pending-stage3` until MirLowering carries a frozen HirSnapshot. Spec `target_hir_task_overlay_spec.spl`.
- **TargetHIR P6 symbol-writer wiring (2026-11-04):** the 8 writer rows record every live `SymbolTable` allocation into `MirLowering.symbol_write_ledger` (`50.mir/mir_target_hir_symbol_writes.spl`, value struct of parallel arrays — no Dict field). `lower_module_guarded_v1` opens it at the `self.symbols = module.symbols` alias (strict mode read once; snapshot = module id + `next_symbol_id` watermark); `lower_module` resolves it (shadow: owner-order overlay merge must equal the legacy journal, same key re-written with a different id is fatal; typed: merge conflicts fatal). Nested lambda lowerers are child owners adopted on success. Legacy records nothing. Typed does NOT yet read through the overlay; rows stay `pending-stage3` until a self-hosted shadow run. Spec `mir_target_hir_symbol_writes_spec.spl`.

## 2026-11-06 — trait-bounded erased generics take the trait object ABI, decided by the signature
- `fn f<R: Tr>(r: R)` lowers like `fn f(r: Tr)` when `R`'s ONLY bound is an object-safe trait, `R` appears only as direct parameter types, and the function SYMBOL carries a declared type (HIR types a generic symbol only when it has a return type). Otherwise `R` stays the erased tagged `i64` word.
- Both sides must read the same data: callee `with_native_bounded_params` (`_MirLowering/function_lowering.spl`) and callers `resolved_call_hir_param_types` (`expr_dispatch.spl`) both apply `native_bounded_param_types` to the symbol's declared signature. Never decide from the caller's own type-param context.
- Trap: teaching only the dispatch predicates (`native_trait_owner_for_kind`, `trait_receiver_identity`) about `TypeParam` vtable-calls a tagged word. The ABI has to change at the call boundary, where the concrete type is still known.
- The body may use the object only as a method receiver or a positional argument to a native-trait slot. `native_bounded_param_escape` makes any other use a compile error.
- Record: `doc/08_tracking/bug/mir_generic_trait_bound_receiver_unresolved_2026-11-06.md`; spec `test/01_unit/compiler/mir/generic_trait_bound_receiver_spec.spl`.

## 2026-11-07 — `Optional(Any)` at integer sinks: use `option_payload_for_int_sink`

`list` is `Array(Any)`; its native `get`/`at` (`lower_array_first_or_last`)
returns an `Optional(Any)` handle whose payload is already int-decoded
(`lower_type(Any) = i64`). `option_scalar_payload_of` unwraps only plain-scalar
inners, so `-> i64` tails/returns and `val y: i64 =` handed the HANDLE pointer
to the caller (4 read as 200634408607585). Integer sinks now call
`option_payload_for_int_sink` (switch_operators_calls.spl). Trap: the if-val
binder still decodes that payload a second time (4 -> 0) — producer/consumer
disagree on whether an `Any` payload is tagged. Bug:
`doc/08_tracking/bug/native_list_any_get_i64_sink_returns_option_handle_2026-11-07.md`.

## 2026-11-12 — array-HOF lambda parameters need the element record

`resolve_field_index` returns 0 when the base local has no `struct_value_syms`
row and no HIR `Named` type, and an untyped lambda parameter has neither. The
`for` loop publishes the element record (`array_element_struct_syms` ->
`struct_value_syms[loop_var]`); `lower_array_map` (inlined lambda) and the
lifted `filter`/`any`/`all`/`fold` lambdas did not, so `xs.map(\f: f.c)` read
`f.a` natively. `array_hof_element_record_owner(arr)` gives the element record;
pass it as `param_records` to `lower_lambda_value[_for_type]` when you add a
new array HOF. Trap: a direct call (`g(s)`) is correct and hides the bug,
because the argument local already carries its record. Bug:
`doc/08_tracking/bug/stage2_array_hof_lambda_record_param_field0_2026-11-12.md`;
spec `test/01_unit/compiler/50.mir/array_hof_lambda_record_param_field_spec.spl`.

## 2026-11-12 — all-untyped `Ok`/`Err` if/elif joins own `Result<ok, err>`

- `val r = if c: Ok(a) else: Err(b)` has no HIR type on the native path. The
  merge join (`remember_merged_result_ctor_arm_type`, `mir_lowering_stmts.spl`)
  adopted a Result only from an already-typed arm, so an all-constructor join
  stayed untyped and `match r: case Ok(x)` died "bare variant ambiguous" once
  another enum declared `Ok`/`Err`.
- Fix: `lower_enum_construct_named` records each untyped ctor's payload witness
  (`untyped_result_ctor_payload_witness`: local HIR type → expr type → declared
  non-generic field type → MIR `Str`; Infer/Error/Any refused) in
  `untyped_ok_ctor_payload_types` / `untyped_err_ctor_payload_types`;
  `remember_all_untyped_result_ctor_join` owns `Result<ok, err>` only when every
  arm is such a ctor, both sides are present and each side agrees. New
  per-function maps must be reset in `function_lowering`, saved/restored in
  `native_trait_thunks`, and released in `transient_owner`.
- Trap: on a seed-compiled Stage 2, `hir_types_equal` returns true for most
  mismatched kinds (seed binds bare fieldless variants in tuple patterns —
  `seed_tuple_pattern_bare_fieldless_variant_binds_hir_types_equal_true_2026-11-12`),
  so "disagreeing arms stay unknown" holds only in pure-Simple-compiled code.
- Harness trap: `parse_full_frontend` MIR specs lower 0 functions on the seed;
  `untyped_if_result_ctor_join_spec` now reports that instead of passing
  vacuously. Behavioural check = a Stage 2 built from the worktree by the seed
  (stage2-command.transcript argv, ~250 s) native-building
  `test/fixtures/compiler/hir_untyped_if_result_subject/*.spl`.
- Follow-up (post-merge review): the match join (`lower_enum_match_flat` ->
  `remember_merged_arm_identity(.., expected_type == None)`) now withholds the
  all-ctor join under an expected type, like the if/elif joins; and every
  witness tier refuses a payload type that mentions a type parameter
  (`Ok(x)` with `x: T` -> no witness). MIR-level probe: `SIMPLE_ANYQ_PROBE=1`
  prints `early-Let remember ... init_hir_type=` per Let; the generic fixture
  flips non-nil -> nil. Open, NOT fixed here: an annotated
  `val r: Result<i64, text> = if/match .. Ok(x_u8) ..` still copies the join's
  `Result<u8, text>` over the annotation (`let_declared_type_override_v1`
  returns 0 for a Result init); no native behaviour difference observed.

## 2026-11-12 — struct ctor operands are in DECLARED order (pinned, no-repro)

`Aggregate(Struct)` operands are the field values in declared order regardless
of the named-argument order at the call site (`M(z: 3, x: 1, y: 2)` -> `1,2,3`),
and `GetField` carries the declared slot. A negative literal arrives as
`UnaryOp(Neg, Copy(<const local>))`, not as a negative `Const` — a MIR probe
that only reads `Const` operands sees a plain local there. The s3_fable44
`P(a: 7).a == 7` FAIL did not reproduce on Stage 2 `bootstrap-fable-13`
(cranelift + llvm). Spec `test/01_unit/compiler/50.mir/struct_i64_field_ctor_spec.spl`;
native twin `test/fixtures/compiler/struct_i64_field_ctor_native.spl`; bug
`native_struct_i64_field_ctor_reads_wrong_value_2026-11-05`.

## 2026-11-14 — seed JIT reclamation design (options, not implemented)

The seed JIT frees heap objects at one lowering site only (`lowering_stmt.rs`, the
`array_move.rs` field-release proof); every other array, string, dict, tuple, closure,
enum and `rt_alloc` struct block lives until exit, and struct blocks are invisible to the
`rt_heap_*` counters. The JIT also aliases arrays where the interpreter copies (call
return, struct-literal argument, capture, global write, push into an outer array, plain
assign, tuple, and seven more measured forms), so a release is safe only for a proven-unique local. Measured per-operation
leak table, the aliasing matrix, the options (proven-unique block-end release, refcount,
regions, do nothing, tracing GC) and the recommended first slice are in
`doc/05_design/compiler/jit_memory/seed_jit_array_reclamation.md`. Read it before
emitting any `rt_*_free` from lowering; `emit_function_drops` is not a safe hook.

## 2026-11-14 — JIT block-end array release (slice S1)

- On the in-process JIT lane (`lower_to_mir_jit` only) lowering emits `rt_array_free(local)`
  where a statement list falls through, for array locals with int/bool elements that
  `block_release_locals` (`mir/lower/array_move.rs`, `ReleaseScan`) proves have one holder.
  Design: `doc/05_design/compiler/jit_memory/seed_jit_array_reclamation.md`.
- It is an allowlist. The only uses that keep a local eligible are `a[i]` reads yielding a
  scalar, `a[i] = scalar`, and `a.len()`, each with the receiver typed exactly as the local.
  Any other mention disqualifies it, because the JIT aliases arrays where the interpreter
  copies (call results, struct-literal args, captures, assigns, `for r in rows`, and more).
- Two gates must both hold: the analysis, and `block_release_ready`, which the `Let`
  lowering sets only when it stored a fresh literal or an emitted `rt_array_copy` result.
- Trap: lambda bodies lower in the enclosing function's local index space, so every local
  a lambda mentions is disqualified. A list containing `return`/`break`/`continue` after
  the declaration is skipped whole; `Defer`/`Yield`/`Await` disqualify the function.
- Trap: `len_local_sources` and `array_capacity_local_sources` are keyed by function-scoped
  indices and are now cleared in `lower_function`. A stale entry makes a loop pre-header
  read a slot with no HIR `Local` mention, which the analysis cannot see.
- Trap: the freed handle stays in the slot. `MirInst::Drop` is a no-op today; making it
  real would double-free these locals.
- Runtime: `rt_array_free` now removes the array from the open transient scope and session
  (`transient_untrack_freed`). `SIMPLE_ARRAY_FREE_QUARANTINE=1` keeps freed headers
  unregistered and aborts on a registry lookup of one; it prints `quarantined=<n>` at exit.
  It does not catch reads through Cranelift-inlined accessors.
- Tests: `mir/lower/tests/array_release_tests.rs`, `runtime/src/value/transient_scope_state_tests.rs`,
  `test/01_unit/compiler_core/interpreter/jit_block_array_release_spec.spl` (9 release
  forms, 27 forms that must stay unreleased incl. float arrays, one open-transient-scope case).
- Float and u64 arrays are excluded: `from_float` / `from_u64` heap-box each element, so a
  shallow free leaks the boxes (2M-iteration `[1.5, 2.5, 3.5]` loop: 212 MB vs 39 MB empty loop).

## Provider type relocation retraction (2026-11-14, opt-in)

`relocate_provider_type_symbol` copies provider class/struct/enum/trait symbols
into the CONSUMER's persistent HIR table (`self.symbols = module.symbols`); the
per-consumer p1 native-trait walk makes even a facade retain every type a
provider trait signature names (~955 KiB/module on the bootstrap_main closure).
`SIMPLE_MIR_RETRACT_PROVIDER_TYPES=1` / `retract_provider_type_relocations`
retracts the journaled copies (`provider_type_relocation_journal`) after
`s5_scope_end` on the success path of `lower_module_transient_scoped`, via
`SymbolTable.retract_symbol_rows_v1`. Default OFF until a Stage 2 run flips it
(record: `stage2_compiler_cli_build_mir_shard_share_unbounded_2026-11-06.md`,
"Item 1" section). Traps met:

- **Byte-identical MIR means identical ids**: `mir_json` serializes
  `Struct/Enum(symbol)` as the raw id, so any design that changes WHICH
  provider types get relocated (demand-driven p1, a shared relocation table)
  renumbers MIR. Only post-promotion retraction keeps the MIR unchanged.
- **Demand-driven p1 is unsafe anyway**: `native_trait_conversion.spl` builds a
  concrete type's runtime trait-cast dispatcher from ALL impls of that owner,
  including traits the lowering module never names.
- **Never rewind `next_symbol_id`** on a retraction: a reissued id would alias
  a stale holder to a different symbol; a retired id can only miss.
- **`Dict.remove` differs by lane** (returns a new dict interpreted, mutates
  natively): rebuild the map without the keys, filtering by VALUE for the
  text->id indexes (`qualified_types`, `module_callables`).
- **No new `SymbolTable` field**: `20.hir/generated/hir_codec.spl` constructs it
  literally; a field means regenerating the codec. Add methods instead.
- **Journal fields follow the Stage 4 rule**: copy, push, store back; add the
  field to `transient_owner.spl`'s promote inventory
  (`check-mir-transient-scope-boundary.shs`) and hand it across the lifted-
  lambda nested lowerer in both directions (`switch_operators_calls.spl`).
- **`mir_module_canonical_fingerprint_v1` is not run-to-run stable on the seed
  for type-defining modules** (`{t.kind}` struct Display, hash order) -- compare
  serialized rows, not the fingerprint
  (`mir_canonical_fingerprint_type_row_hash_order_seed_2026-11-14.md`).

## 2026-11-14 — an annotated `val x: T` does not launder a `T?` initializer

`val x: T = if c: opt else: plain` keeps the initializer's `T?` (a `T?` / `T` join is `T?` in
either arm order; `let_declared_type_override_v1` only lets the annotation win over Infer / Error /
erased / Result). `Enum.Variant(x)` into a non-optional slot is then refused, now with
`optional 'T?' value into non-optional payload slot ... unwrap it first`. Fix the source with
`if val`, or bind the plain value once; do not make the annotation win. Struct fields and
plain parameters still accept the same value silently. Red/green in about 30 s on the seed:
`test/01_unit/compiler/mir/let_annotated_optional_join_spec.spl` (it also pins the three
`HirStmtKind.Let` sites in `statements.spl`, lost once to a rebase). Record:
`doc/08_tracking/bug/stage3_let_payload_unguarded_optional_arm_2026-11-14.md`.

## 2026-11-14 — dict literal payloads, and what module coverage can show

- HIR gives every dict literal the key type `Infer(0, 0)`; MIR must read that as "no
  ascription" (`enum_payload_dict_key_is_ascribed`). Treating it as a key type refused every
  inline `Enum.V({...})`. Seed-interpreted proof only; the `@workaround` sites stay until a
  native Phase 2 lowers the inline form.
- `enum_constructor_payload.spl` is unit-testable without a Stage 2: lower a small module,
  then call the helpers on the `MirLowering` with a synthetic temp
  (`test/01_unit/compiler/mir/enum_payload_local_evidence_spec.spl`). Add temps to
  `lowering.builder` inline in the `it` body: a lowering passed to a helper function is not
  updated in the caller. Private free functions come in through the module's wildcard import.
- Measure coverage on a seed that contains PR #9041. An older seed does not record an
  `if` / `match` in expression position and made this module look capped at 82.2%; on the
  current seed it is 100.0% (237/237) lines. Check the seed's base commit before believing a
  coverage ceiling.
- The per-entry check in `lower_dict_lit` reads nil's I64 carrier as an integer, so a dict
  literal payload vetoes a `nil` key or value unless the declared entry type is optional or
  `Nil` (`enum_payload_dict_entry_nil_vetoed`). A top-level `E.N(nil)` into an `i64` slot is
  still accepted; see `doc/08_tracking/bug/enum_payload_nil_into_scalar_slot_accepted_2026-11-14.md`.
- A method call on a receiver that is not a variable (constructor temporary, call result,
  field, array element) reaches `lower_method_call` as `Unresolved`; its user owner is only
  known after the receiver is lowered (`struct_value_syms`). Any builtin fallback that gates
  on the method name and `Unresolved` alone steals a same-named user method. Ask
  `receiver_local_owns_user_method_v1(local, method)` first and pass the lowered local on as
  `prelowered_method_receiver`, so the receiver is not lowered twice. `join/1`, `char_at/1`,
  `index_of|find|find_str/2` and `len|length/0` were stolen until 2026-11-18
  (`test/01_unit/compiler/mir/user_method_builtin_name_lowering_spec.spl`,
  `doc/08_tracking/bug/native_user_method_builtin_name_hijacked_2026-11-18.md`).
- A `Result<(…, Option<T>, …), E>` payload slot is ONE native word (the canonical Option
  handle or the nil sentinel), the same contract as an Optional struct field — never
  `lower_type(Optional(T))`'s inline `(Bool, T)` pair. `result_try_tuple_field_type`
  admits it as `MirType.i64()` when `result_optional_inner_supported(inner)` holds, and
  `remember_result_try_tuple_projection` marks the projected local
  `option_value_locals` + runtime value so `if val` / `.is_some()` decode it. Missing until
  2026-11-18 ("slot 2 is Optional", Phase 4 `machine_fresh_workload_lifecycle_v2`;
  `test/01_unit/compiler/mir/result_payload_shape_gaps_spec.spl`,
  `test/fixtures/native_result_try_tuple_optional_slot/`). The `case Ok((a, b, c))`
  match-binding route (`wrapper_native_tuple_field_type`) still has no Optional arm.
- A destructured slot (`val (n, note) = f()?`) gets its MIR decode only if HIR typed the
  NAME: `lower_tuple_destructure` (`20.hir/hir_lowering/statements.spl`) typed elements
  from `local_tuple_types` (bare Var) or `fn_tuple_returns` (bare Call) only, so a `f()?`
  initializer left every name `Infer` although the temp was the full tuple. Then `if val s
  = note` on a `text?` slot skipped the present-edge `rt_interp_cstr` decode (native printed
  the raw word, e.g. `note=218313411616753`) and `note.unwrap()` was "unresolved method
  call"; `t.1` worked because MIR types the Index receiver from the base tuple. Fixed
  2026-11-18 by `hir_binding_tuple_elements` (binding_types.spl): settled elements of the
  temp's own tuple type (also used by `lower_hir_tuple_destructure_assign`).
  `test/01_unit/compiler/mir/result_tuple_destructure_optional_slot_spec.spl`.
- Native `text` is tagged-or-raw: a `for x in [text]` binder, an indexed local `[text]`
  element and literals are raw `char*`, and a `text` parameter is whatever the caller
  passed. Externs in `tagged_text_value_arg_indices` (`text_extern_abi.spl`) skip the
  `rt_interp_cstr` bridge; until 2026-11-18 the operand then crossed unchanged, so strict
  decoders (`rt_core_as_string`) rejected a raw one: `rt_hash_text(key)` was 0, the
  selected-export key table missed every lookup and Stage 3 died `bounds_check
  index=-1` on hello world. `lower_call_with_value` now runs `ensure_tagged_str` on those
  operands (identity owners excluded: `tagged_text_value_arg_is_identity`).
  `test/01_unit/compiler/mir/tagged_text_extern_raw_operand_spec.spl`,
  `test/fixtures/native_tagged_text_extern_raw_operand/`. OPEN: a raw text returned out of
  a transient scratch scope cannot be promoted and dangles
  (`test/fixtures/native_transient_scope_raw_text_escape/`); see
  `doc/08_tracking/bug/stage3_selfbuild_raw_text_strict_extern_2026-11-18.md`.

## 2026-11-27 — Rust seed: typed `f64?` locals are an inline (tag, bits) pair

`src/compiler_rust/compiler/src/mir/float_option_inline.rs` runs at the
`lower_module` choke point (next to `apply_string_accumulation_to_module`), so
JIT, native archive and LLVM share it. Each declared `f64?` / `Option<f64>`
local loses its one-word slot and gets two hidden locals, `<name>$tag: i64`
(`0` nil, `4` None enum, `1` Some raw-bits enum, `2` flat float, `3` Some over a
boxed float; presence = `tag & 3`) and `<name>$bits: f64`.

- Default boxed, allowlist inline: a read stays a pair only for `rt_is_some`,
  `rt_is_none`, `rt_option_float_bits`, `rt_unwrap_or_self` + raw self-cast and
  a store into another pair local. Any other consumer gets the one-word form
  from `rt_option_float_pack`. Adding a typed reader means adding it to that
  allowlist, not teaching a consumer about raw bits.
- A local with an escaping read also has `<name>$word`, its one-word form,
  written AT EVERY STORE: the `Some` / flat float / nil the one-word slot
  stored, or the very word that came in. Two traps this closes. (1) Packing at
  each escaping read boxed again per read (a loop-invariant local passed to a
  call 2e7 times grew 843 MB where the one-word slot grew 0). (2) Packing
  lazily at the FIRST escaping read tied the box to the transient scope open
  at that read: assigned outside a scope, read inside one, read again after
  `rt_transient_array_scope_end` returned a freed pointer (1081.0 for 1.25).
  A copy into such a local makes the source read an escaping read, so the word
  is copied, not rebuilt.
- `c.unwrap_or(d)` on an `f64?` local with a literal or local `d` is lowered
  in HIR (`lower_builtin_method_call`) as the typed coalesce; other receivers
  still reach the lossy dynamic `rt_unwrap_or_value`.
- The lowering marks a typed `Some(<f64>)` payload with an F64 self-cast
  (`mark_typed_f64_option_payload`); the pass keys on that, never on a guess
  about a vreg's type.
- Traps: a local captured by a lambda must keep the one-word slot (the
  outliner binds captures through the parent `LocalAddr` + `Load` of the SAME
  local index); functions with implicit local slots, redefinitions, `EndScope`
  on the local, futures/actors/generators/`Yield`/`Await` are skipped.
- No ABI change: params, returns, struct fields, `[f64?]` elements and
  closure captures are still the one-word form. `f32?` is untouched.
- Kill switch `SIMPLE_NO_F64_OPTION_INLINE=1` (covers the pass, the typed
  `Some` marker cast and the HIR `unwrap_or` rewrite). Measured on aarch64: a 4e7
  `Some` + `??` + `.unwrap()` loop 2043 MB / 11.5 s -> 214 MB / 0.87 s; compile
  of a 3000-function all-`f64?` file +4.7% time, +14% peak RSS; a float loop
  with no option 4.68 s -> 4.70 s.
- Tests: `mir::float_option_inline::tests`,
  `native_inline_f64_option_carriers_and_readers_are_exact_against_c_runtime`,
  `test/01_unit/language/f64_option_inline_layout_spec.spl`.

## 2026-12-01 — desugared `x = x + y` is `__plus_merge__`, not `merge`

`collection_desugar` Pattern B now emits the reserved `x.__plus_merge__(y)`;
a user type's `merge` (method or UFCS free fn) can no longer capture `+`.
`lower_desugared_plus_merge_v1` keeps the array/text/scalar
`lower_unresolved_array_merge` lowering and sends a record receiver through the
ordinary binary `+` (`__add__`). Any new "is this mutating" list that names
`merge` must also name `__plus_merge__`. Pattern E (drop `x = x.merge(..)`)
was removed: it discarded value-returning `merge` results. Bug:
`doc/08_tracking/bug/hir_interp_desugared_merge_unresolved_2026-12-01.md`.

## 2026-12-01 — JIT array release S2: borrowing callees and exit edges

- `array_move.rs` `BorrowSummary` (built once per module in `lower_module`,
  JIT lane only): free functions whose scalar-array parameters are only
  borrowed. A local passed to such a parameter stays releasable. Every
  co-compiled definition of the name must qualify; a direct call can bind to
  any of them.
- `ArrayMoveSites.exit_release_locals`: `return` / `break` / `continue` free
  the proven locals declared before them, keyed by the statement's ADDRESS in
  the analysed body. Lowering must see the same `&HirStmt` the analysis saw;
  a cloned statement finds no entry and leaks on that edge (never a wrong
  free).
- Trap: each `[T]` annotation registers its own `TypeId`, so comparing an
  argument's array type with a parameter's by `TypeId` never matches. Compare
  the element type.
- Trap: an imported function carries the attribute
  `__simple_flatten_module_owner__=<path>`; "has no attributes" excludes every
  imported function.
- Trap: `hir::lower` (strict, used by the Rust unit tests) rejects a callee
  that writes its parameter (`x[0] = 9`, W1006); `simple run` only warns.
- Specs: `jit_block_array_release_s2_spec.spl`, `array_release_tests.rs`.
  Design: `doc/05_design/compiler/jit_memory/seed_jit_array_reclamation.md`
  section 5a.

## 2026-12-01 — JIT array release S3: fresh call results and field-store sources

- `BorrowSummary.fresh_returns`: free functions whose every result (trailing
  expression and each `return`, `if` expressions split) is a scalar array
  literal or repeat, a call to another such function, or a local holding one
  that nothing else can reach. A `Let` from a direct call to one is a fresh
  initializer; the local is then released by the S1/S2 rules.
- `lower_call_expr` records the plain `MirInst::Call` it emits
  (`last_plain_call`). The `Let` trusts a call result only when the stored
  register is that one, and a call to ANY summarized name that leaves by
  another arm is a lowering error.
- `obj.f = x` is an allowed mention of a released local: lowering copies and
  the local is still released, or, when the store is a direct member of the
  declaring list and the last mention, hands the buffer over
  (`ArrayMoveSites.field_store_move_stmts`, keyed by statement address).
  `block_release_locals` and the move pass's `field_store_locals` are
  disjoint; a store of a released local that neither copies nor hands over is
  a lowering error.
- Not covered: the REPLACED field value through a parameter receiver
  (`self.f = x` leaks what the field held), arrays inside a struct a call
  returns, method results.
- Trap: RSS per frame on the GPU paths varies by 10 MB between runs of one
  binary (mimalloc, untouched pages). Compare `rt_heap_array_capacity_bytes`
  and `rt_heap_free_count` instead.
- Trap: with `SIMPLE_JIT_SPEC_ENTRY=1`, `simple test <spec>` printed
  `executed on cranelift-jit` for 8 of 131 swept specs; `simple run <spec>`
  compiled 85 of them without `[engine-demotion] reason=jit-compile-error`.
  Check for one of the two lines before calling a run JIT evidence.
- Trap: `hir::lower` (strict) rejects `h.xs = a` on a struct PARAMETER
  (W1006); pin field stores through a `me` method of a class.
- Specs: `jit_block_array_release_s3_spec.spl`, `array_release_tests.rs`
  (`s3_*`). Design section 5b.

## 2026-12-01 — pure-Simple twin frees consumed string temporaries (Lane P)

- Bug: `doc/08_tracking/bug/pure_simple_twin_string_temporaries_never_dropped_2026-12-01.md`;
  port of the seed's #13318. After each `rt_strcat_tagged` (`+` arm and
  `lower_string_interpolation` in `_MirLoweringExpr/expr_dispatch.spl`, `+=`
  in `mir_lowering_stmts.spl` `lower_compound_combine`) the lowering calls
  `rt_string_free` on consumed operands marked in `fresh_text_temps`: concat
  results, scalar renders made by `coerce_concat_operand`, interpolation
  segments. A pass-through operand is freed only when its HIR expression is a
  `+` or an interpolated literal (`hir_expr_is_fresh_text`), so a let-bound
  value that reuses the temp's LocalId is never freed.
- Trap: `MirInstKind.Drop` is a no-op in LLVM codegen; emit the runtime call.
- Trap: never mark `rt_value_to_string` / `rt_to_string` results fresh: the C
  runtime returns a string argument unchanged.
- Trap: every new runtime symbol the lowering emits for all lanes must also be
  in `baremetal_runtime_symbol_names_v1` and `bm_rt.spl` / `bm_rt32.spl`
  (here a no-op `rt_string_free`; the arena has no per-object free).
- Gap: `s += "x{i}"` keeps the right-hand interpolation (no HIR expression at
  `lower_compound_combine`). The twin lowers `"{x:.2}"` with no renderer and
  no concat (seen 2026-12-01).
- Spec: `test/01_unit/compiler/mir/string_temp_drop_spec.spl` (asserts no MIR
  lowering errors, so a fixture that fails to lower cannot pass vacuously).

## 2026-12-01 — JIT block-end release of struct/class locals

- A struct/class literal is `MirInst::StructInit` -> `rt_alloc` block tagged
  with bit 0 (vtable at offset 0 of the same block). Nothing freed it before
  its transient scope ended: ~72 bytes per instance, linear
  (bug `seed_jit_class_instance_never_freed_2026-12-01.md`).
- `ReleaseScan.obj_init_ok`: a local whose single `Let` is a `StructInit` of
  exactly its non-generic, non-snapshot `HirType::Struct` joins the S1
  candidates. Its only allowed mention is `p.f` (read or write target) at
  the declared field type (`object_field_access`); method receivers
  (including a user `len()`), index, arguments, aliases, stores and returns
  all mark it bad. Summary modes (`deps`, `fresh`) skip it. `&p.f` and `new &T(p.f)` disqualify; any `defer` already poisons the function.
- Lowering trusts the slot only when the stored register is the `dest` of the
  `StructInit` just emitted (not an `@inject` constructor call). Release =
  `Load(I64)`, `& !0x7`, `rt_free` (no new `rt_*` symbol).
- Not covered: receivers, call arguments, factory results, unbound
  temporaries, module-init loops, and the field values of a freed block.
- Specs: `jit_block_object_release_spec.spl` (RSS budget + escape cases; run
  it with `SIMPLE_MEM_HARDEN=1` too), `object_release_tests.rs`.

## 2026-12-02 — object release through borrowing receivers and arguments (todo 611)

- `object_borrow.rs` -> `BorrowSummary.obj_params`: per function or `T.m`
  method, which struct/class params are only BORROWED (every mention a
  field-chain root via `local_escapes_except`, or lent on to another
  borrowing receiver/direct-call param; greatest fixpoint). `ReleaseScan`
  then admits `p.m(..)` (`lent_receiver`) and `f(.., p, ..)`
  (`borrowed_call_arg`) for an object candidate.
- Trap: the summary is HIR, the dispatch is chosen later. Lowering re-checks
  each lend in the releasing function AND in every summarized body
  (`borrowed_obj_params`): receiver -> `last_plain_method` set only by the
  two final `MethodCallStatic` arms; argument -> `last_plain_call`.
  Mismatch = hard `internal:` error (`check_object_lend`), never a late
  demotion: an exit-edge release inside an inner loop may already be
  emitted.
- Trap: a `p.m = v` target can stay a `MethodCall` (property setter, by-name
  store); it is never a lend on either side.
- Trap: a trait-typed parameter (`Sq` into `Area`) is refused by the exact
  `arg.ty == param.ty == local_ty` rule, not by the summary.
- (Fix 3) Method arguments: `q.m(.., p, ..)` lends `p` to position `pos + 1`
  of the static `Q.m` (`lent_method_arg`; the lowering re-check lists arg
  positions too).
- (Fix 3) Class factories: `compute_fresh_objects` (greatest fixpoint) ->
  `BorrowSummary.fresh_objects`; the caller releases `val p = f(..)` like a
  literal once `last_plain_call` confirms the register. Classes only
  (`!copies_as_value_struct`, never two mechanisms for one slot), no
  `@inject` ctor types, no `$dupN`. Trap: the factory body may be lowered
  from a rewritten clone, so `arm_fresh_object_checks` re-derives its shape
  from the lowered tree and confirms every result source in `lower_expr`
  (`fresh_obj_pending`), failing closed. Trap: `return_leaves` does not
  enumerate an if-STATEMENT tail; write `return` or an if-expression.
- Not covered: static/method factories, site-J entry copies, field values of
  a freed block, value-struct temporaries, array/string module-init locals.
- Specs: `jit_receiver_object_release_spec.spl` (red on `dfb9e76b`, run plain
  AND with HARDEN), `it_loop_receiver_release.spl` (it-denial),
  `object_release_tests.rs`. Fix 3: `jit_factory_object_release_spec.spl`.
- Fix 4 (temporaries): `object_borrow::compute_temp_object_releases` plans
  address-keyed (consumer -> temporaries); `lower_expr` records the temp's
  register (`record_temp_object`), the consumer arm frees it after checking
  the EMITTED instruction (`release_temp_objects`: `FieldGet` object or a
  `Call`/`MethodCallStatic` operand at a borrowed position). Unconfirmed =
  not freed, never `internal:`. Module-init functions admit object locals
  only (their `Let`s come from global-initializer expressions). Spec:
  `jit_temporary_object_release_spec.spl`.
- Fix 5 (2026-12-03, heap fields + `T.m` factories). The block proof says
  nothing about FIELD VALUES: `object_field_access` exempts every `p.f`
  read, a "borrowing" callee may park `p.f`, and a "fresh" factory may
  return `Outer(inner: self)`. So owned fields are a separate, narrower
  plan: `object_borrow::owned_fields_of_local` (literal-bound, never lent,
  every non-scalar chain consumed in place by a scalar index or `len`) ->
  `ArrayMoveSites::block_release_owned_fields`; `lower_struct_init_expr`
  records which fields were stored raw (`struct_init_raw_fields`), the `Let`
  confirms (`confirm_owned_fields`), and `emit_owned_field_releases` reads
  each value through a synthesized `FieldAccess` (ordinary `FieldGet`
  layout) before the block's `rt_free`. Factories: `fresh_factory_name_ok`
  admits `T.m`; a method-factory `Let` confirms through
  `last_method_result` (the `MethodCall` arm now always takes
  `last_plain_method` on the JIT lane). Pins:
  `tests/heap_field_release_tests.rs`; spec:
  `jit_heap_field_object_release_spec.spl`.
- Fix 5 traps: an array literal `[a, b]` is typed `[T; 2]`, the field `[T]`
  (compare elements, not TypeIds); `collect_local_uses_stmt` counts the
  `Let` itself as one mention; an interpolation already emits one string
  `Drop` of its own, so pin drops as a delta; a 16 MB budget over 500,000
  iterations is too close for a 32-byte-per-instance leak (15.6 MB): use
  1,000,000.
- Traps: a module-level `val r = _rss_kb()` is a global initialised BEFORE
  the spec-entry `main` runs the top-level loop, so two such reads are equal;
  `/usr/bin/time %M` of `bin/simple test` is the daemon client unless the log
  says "running directly"; a spec factory named `mk` is never summarized
  (use `make_pt`).

- Fix 6 (2026-12-03, factory-built and lent instances). Three summaries in
  `object_borrow.rs`: (a) the `self` of a `me` method on a class handle is
  a borrower (`compute_object_borrows`, `class_handle`); (b)
  `compute_field_dirty`: per borrowed parameter, the top-level fields the
  body or a callee it lends to may hold or replace (least fixpoint, the
  `OwnedFieldUse` walk rooted at the parameter, lends included); (c)
  `compute_fresh_owned`: per fresh factory, the fields every result leaf
  fills with a fresh value (meet over leaves and definitions, greatest
  fixpoint). `owned_fields_of_local` = source fields (literal or factory)
  minus own dirty uses minus the dirty set of every lend. Lowering:
  `check_field_keep_summary` re-runs the walk on the tree actually lowered,
  `confirm_fresh_object_source` requires the promised fields stored raw;
  both are `internal:` errors, never a wrong free. Pins:
  `tests/engine_shape_release_tests.rs`; spec:
  `jit_engine_shape_object_release_spec.spl`.
- Fix 6 traps: `clear` was in `RECEIVER_DENY`, so `eng.clear(..)` was
  never a lend (removed: codegen's `rt_clear` table is used only when no
  `T.clear` function exists); a method body may read a field bare (`buf`
  for `self.buf`, a `Global` until lowering), so a `Global` that names a
  receiver field counts as holding it; the MIR test harness rejects bare
  field reads (`UnknownVariable`), so that rule has no MIR pin; the
  product `Engine2D` one-shot frame is NOT reached (factory returns
  through `match` on a `Result`, buffer behind a trait-typed field,
  `shutdown()` does `self.buf = []`).
## 2026-12-01 — `return` inside a lambda or an inlined `it` is scoped to it

Two lowering contexts look like a function body but are not one. (1) A lambda
body is lowered into the PARENT's blocks and outlined later, so
`HirStmt::Return` there used to read the parent's `return_type`, contracts,
defers and drops. A bare `return` in a nil-bodied lambda became `Return(None)`
in an outlined function declared I64, which codegen lowers to `ud2` (SIGILL,
exit 132). `return 7` was boxed for a `-> i64?` parent and came back as 56.
(2) On the JIT spec entry an sspec `it` is INLINED into `main`, between
`rt_bdd_it_start_rv` and `rt_bdd_it_end`, so its `return` left `main`.

The fix: `lambda_frames` (whose declared type comes from
`codegen::lambda_outlined_return_type`, the same rule as
`create_outlined_function`) plus `lower_lambda_return`, and `example_scopes`
plus `lower_example_return`, which jumps to the block holding
`rt_bdd_it_end`. The innermost scope wins. A lambda's `defer` is scoped to the lambda
(depth recorded on entry, run on every lambda exit, stack truncated after), and
generator/future bodies hide both scope stacks (`lower_outlined_body_expr`).
Because an example `return` skips forward over spliced `Let`s, `ExitReleaseWalk`
denies S1 release for `Let`s declared directly in a list holding
`rt_bdd_it_start_rv` (they leak; releasing them double-freed in a loop), and
`compute_struct_return_releases` skips such lists for the returned-struct plan.
Spec:
`test/01_unit/compiler/driver/jit_lambda_early_return_spec.spl`. Bug:
`doc/08_tracking/bug/jit_spec_it_early_return_after_class_binding_sigill_2026-12-01.md`.

## Fresh struct call-argument temporaries (seed, 2026-12-03)

`f(g(x))`: when `g` is in `fresh_struct_returns` and `f`'s parameter is in
`entry_copy_params` (`returned_struct_free::compute_entry_copy_params`: every
definition keeps the site-J entry copy and mentions the parameter only as a
field chain, a result leaf, or a bare argument to another copying parameter),
the caller frees the temporary after the call. `lower_expr` records the
temporary's register (`record_struct_arg_temp`, plain call arm only, poisoned
on a second lowering) and the `Call` arm releases it
(`release_struct_arg_temps`) after checking the register sits at that position
of the emitted `Call`. Inner frees are `fresh_inner_fields(g)` intersected with
`entry_copy_deep_value_fields`. Widening `site_j_keeps_entry_copy` elision
moves this proof with it. Tests:
`src/compiler_rust/compiler/tests/returned_struct_arg_temp_free.rs`.

## 2026-12-03 — pure-Simple twin: literal-bound object locals released on the Cranelift JIT lane (todo 611, slice 1)

- The self-hosted JIT lane had no instance release at all. The driver JIT path
  runs `cranelift_jit_run_main`, where `Aggregate(Struct)` is an `rt_alloc`
  block tagged with bit 0. `CodegenPipeline` (stack slots) is only behind the
  HIR entry points, so the "stack slots" comments do not describe that path.
- Opt-in `MirLowering.free_literal_object_locals`, set by
  `driver_mir_frees_literal_object_locals` (JIT mode and lane name `cranelift`).
  It reuses the returned-struct release frames in `returned_struct_free_v1.spl`;
  both opt-ins share the frames, the escape scan and the guarded `rt_free`.
- Two proofs are needed: the HIR one (`rsf_expr_is_object_literal_v1`, escape
  scan, `total == 1 + later`) and the lowering one (the bound local is
  `last_literal_object_local`, the Aggregate dest just emitted).
- Trap: a runtime import needs its exact provider signature. `rt_free` is
  `(i64) -> ()`; the adapter's default `i64 -> i64` import is refused as
  `E-JIT-RUNTIME-EXTERN-UNBOUND`. A MIR-shape spec cannot see this. Run the
  code through `k1_jit_lane_run_modules_v1`
  (`test/01_unit/compiler/backend/k1_jit_literal_object_release_exec_spec.spl`).
- Trap: a holder that is itself only field-read is released. In
  `val b = Box(held: p); b.held.x` the `Box` block is freed and `p` is kept.
- Measured: 8,000,000 instances cost 576 MB with the release off and nothing
  with it on. The slice 2 section below ports part of Fix 2 and Fix 3.
  See `doc/08_tracking/bug/seed_jit_class_instance_never_freed_2026-12-01.md`.

## Fresh struct call-argument temporaries, pure-Simple twin (2026-12-03)

Twin of seed #13941. `compute_entry_copy_params_v1` (`returned_struct_free_v1.spl`) admits a
by-value struct parameter only when every definition keeps its site-J entry copy and mentions
it as a field chain, a result leaf, or a bare argument to another copying parameter; a
read-only leaf shape is refused (this HIR often lacks field types, so elision cannot be ruled
out). The direct call arm records each plain fresh-call argument (position, register,
producer) and `release_struct_arg_temps_v1` frees it after the call only if the emitted `Call`
carries that register at that position exactly once. Spec:
`test/01_unit/compiler/50.mir/returned_struct_arg_temp_free_spec.spl`. Bug doc: "Arg temp free
twin" in `doc/08_tracking/bug/native_struct_arg_per_call_leak_2026-12-01.md`.

## Site F in place, entry-copy exit plan, gated wrapped release (seed, 2026-12-03)

- Site F (`lower_struct_init_expr`): a field initialiser that is an inline
  `StructInit` of exactly the declared field type, and lowered to a
  `MirInst::StructInit` of that type, is stored without `copy_if_value_type`
  (`is_inline_struct_literal_block`). Anything else keeps the copy.
- Site-J exit free: `returned_struct_free::param_copy_exit_plan` replaces the
  bare `struct_param_copy_escapes` gate. A bare argument at an
  `entry_copy_params` position is a lend, not an escape (a result leaf IS an
  escape here); each lend must be confirmed by `confirm_param_copy_lends`
  (plain `Call <callee>`, operand count, a `Load` of the parameter slot at
  that position) or the copy is kept. `ParamCopyFree::inner` lists the
  deep-copied blocks freed with it, only when all other mentions are scalar
  field reads. Trap: a `mut` relay returns the caller's block, so "every
  callee copies anyway" is false; sabotaging the lend rule SEGVs.
- `emit_wrapped_release`: the seed gates the payload free on the heap tag
  only, so a `Result` with a heap `Err` type (`WrappedStruct::err_gated`) must
  read `rt_enum_check_variant(r, 0, Ok)` BEFORE `rt_enum_release_fresh` and
  free the payload in the `Ok` branch only. Count tests cannot see a missing
  gate; `returned_result_free.rs` has a reachability test for it.

Tests: `struct_literal_inline_field_in_place.rs`,
`struct_param_copy_exit_free.rs`, `returned_result_free.rs`.

## Inner-free plans are trees (seed, 2026-12-03)

`fresh_inner_fields`, `entry_copy_deep_value_fields` and `ParamCopyFree::inner`
hold `returned_struct_free::InnerFree { index, ty, nested }`, not flat
`(index, type)` pairs. Literal leaves list every level of inline literal
(`literal_inner_fields`); entry copies list the `AggregateFieldCopy.nested`
tree of `struct_deep_fields`. Combine plans only with `intersect_inner`
(recursive); `Vec::contains` on trees silently drops whole fields.
`emit_guarded_struct_free_with_inner` frees children first. Caller proofs
(scalar field chains) are depth-independent. Tests:
`returned_struct_deep_inner_free.rs`.


## 2026-12-03 — pure-Simple twin, slice 2: factory results, lends, loop exits (todo 611)

- Same opt-in (`free_literal_object_locals`), same frames. All of it is in
  `returned_struct_free_v1.spl` below the slice-2 banner.
- Two per-module summaries, built by `compute_object_borrow_summaries_v1`:
  - `object_borrow_params`: link name to one entry per parameter. The entry is
    the struct or class symbol id when every mention of the parameter is a
    field chain (`rsf_escape_scan_v1 == 0`), else -1.
  - `fresh_object_returns`: link name to the result's symbol id. Every
    `return e` and the tail must be a literal of the declared return type, or
    a local bound once to one and otherwise only field-accessed.
- Caller rule (`scan_object_release_let_v1`): the bare-mention count of the
  local must equal its lend count (`rsf_object_lend_count_v1`). A lend is a
  positional argument of a direct call at a borrowed parameter of the same
  symbol. Named arguments and an arity mismatch are not lends.
- Lowering re-checks, as in the seed:
  - A lend is confirmed in `lower_call` when the call left
    `last_plain_struct_call_name` equal to the summarized link. An unconfirmed
    lend revokes the release. If a free was already emitted on an earlier
    edge it is a fatal `internal: object release proof failed` error.
  - A factory body is checked at each `return` and at the tail: the result
    local must be in `literal_object_dest_locals`. Otherwise it is a fatal
    `internal: fresh object factory result is not a fresh instance` error.
  - A caller binding of a factory result is released only when it holds the
    result of the plain direct call of that factory.
- `break` and `continue` release every frame whose recorded
  `loop_stack.len()` (`returned_struct_release_frame_loops`) is at least the
  current one. The frames stay on the stack. `?` exits already released in
  slice 1; they share the `return` path.
- Trap: a top-level `defer` is not a HIR node. The frontend replays its body
  as plain statements before each `return` and at the end of the body
  (`convert_nodes.spl`, bug #172), and saves the return value first. So the
  release follows the deferred body. The exec spec runs this shape.
- Trap: closures do not run on this lane yet (`rt_closure_get_capture` is
  unbound in the provider table), so closure negatives are MIR-shape only.
- Trap: an ineligible FREE definition poisons its bare name. Methods no
  longer do (slice 3).
- Not ported here: unbound temporaries (Fix 4), heap field values (Fix 5,
  6), and the array release S1 to S3. Slice 3 below adds method lends,
  transitive lends and forwarding factories.
- Specs: `test/01_unit/compiler/50.mir/object_lend_factory_release_spec.spl`
  and `test/01_unit/compiler/backend/k1_jit_object_lend_factory_release_exec_spec.spl`.
  `OBJ_RELEASE_CONTROL=1` on the exec spec doubles the frees of `main`;
  `SIMPLE_MEM_HARDEN=1` then reports `double free of block`.
- Overlap with the argument-temporary pass (`release_struct_arg_temps_v1`,
  `free_returned_structs`): the two cannot free one value. That pass frees
  only an unbound call-expression argument; the lend release frees only a
  `Let`-bound local passed as a bare name. A binding of a
  `fresh_struct_returns` call belongs to the returned-struct scan
  (`call_link != ""`), and the lend scan stands down for it. The exec spec
  runs the three shapes with both opt-ins on. The per-function slice state is
  saved and restored around a nested `lower_function`, like the frames.

## 2026-12-03 — pure-Simple twin, slice 3: method lends, transitive lends, forwarding factories (todo 611)

- Same opt-in and frames. Code is in `returned_struct_free_v1.spl`
  (`compute_object_borrow_summaries_v1` and the `*_method_*` helpers).
- `object_borrow_params` now also holds instance methods, keyed by link name
  (`app.main.Pt.sum`). Entry 0 is `self`. A `me` method's `self` is admitted
  for classes only.
- A method lend is `p.m(..)` or `q.m(.., p, ..)` whose HIR resolution is
  `InstanceMethod(type_id, method_id)`. The receiver also needs
  `type_id == the local's symbol`. Any other resolution (`Unresolved`,
  trait, UFCS, static) is not a lend.
- Transitive rule: a parameter is borrowed when its bare mentions are all
  lends to borrowed parameters. It is a greatest fixpoint (start optimistic,
  drop until stable), so direct and mutual recursion are admitted.
- Forwarding factories: a result may be the direct call of a function already
  in `fresh_object_returns`, or a local bound once to a literal or to such a
  call. The local may be lent before it is returned. It is a least fixpoint,
  so a self-recursive factory is not a factory.
- Lowering re-checks:
  - The `InstanceMethod` arm of `lower_method_call_by_resolution_v1` records
    the call it emitted (`note_plain_method_call_v1`: callee name, operand
    count, receiver symbol). The `MethodCall` dispatch in `expr_dispatch.spl`
    then confirms or revokes (`confirm_object_method_lends_v1`).
    `lower_method_call` has many early exits; none of them records, so they
    all revoke.
  - `object_borrow_proof_lends` lists, per link, the parameters and factory
    result locals whose summary entry relies on lends in that body.
    `reset_object_release_function_state_v1` loads them as
    `object_borrow_proof_syms`. A lend of one of these that does not lower as
    the plain call is a fatal `internal: object borrow proof failed` error at
    that call, because callers already rely on the summary. They are checked
    one by one, not counted.
  - `confirm_fresh_object_result_v1` also accepts the result of the plain
    direct call of a factory of the same symbol, and a local bound to one.
- Trap: `lower_block` does not lower the statements after a `return`,
  `break` or `continue`. A lend there is counted by the HIR scan and never
  confirmed. (Follow-up 2026-12-04) `note_object_lends_skipped_v1` counts,
  per released sym (`object_lend_symbol`), the lends inside each dropped
  suffix into `object_lend_skipped`; the end-of-function backstop accepts a
  shortfall of exactly that sym's own skipped lends, never another sym's
  (spec pins `k_dead_local` and a direct backstop case).
- (Follow-up 2026-12-04) A receiver-less call `stash()` in a method lowers to
  `Call(Error)` in HIR (probed), a body hazard, so such a method is never
  summarized; the dead `rsf_body_calls_symbol_in_v1` guard was deleted.
- Trap: `len` is in `am_call_name_intercepted` (the free call `len(x)`), so
  `rsf_name_eligible_v1` refused a user method `len` — HIR does resolve
  `b.len()` on a class as `InstanceMethod`. (Follow-up 2026-12-04) instance
  methods use `rsf_instance_method_name_eligible_v1`, which admits `len`;
  builtin `.len()` on arrays/text never resolves to a user method.
- Trap: a method and a free function of one name have different link names
  (`app.main.Pt.sum`, `app.main.sum`). Two methods with one link name
  (overloads) drop each other.
- Not ported: conditional factories (`if c: A(..) else: A(..)` as the
  result), static and method factories, unbound temporaries (Fix 4), heap
  field values (Fix 5, 6), the array release S1 to S3.
- Specs: `test/01_unit/compiler/50.mir/object_method_lend_release_spec.spl`
  and `test/01_unit/compiler/backend/k1_jit_object_method_lend_release_exec_spec.spl`.
  Five slice-2 pins moved on purpose (`k_method`, `k_me`, `k_forward`,
  `k_receiver`, `k_me_receiver`: 0 to 1).

## Literal-bound struct locals released on native (seed, 2026-12-03)

`val p = S(..)` (value struct) joins `StructReturnReleases::release_locals`
via `literal_locals`; the todo-611 `block_release_locals` path that also
covers it is JIT-only (`block_array_release`), so native freed nothing.
Lends: bare args at `literal_lend_params` = `entry_copy_params` +
`compute_leaf_borrow_params` (non-`mut` read-only leaf), confirmed by
`confirm_param_copy_lends` (entries share `param_copy_lends`, keyed by local
index); `emit_struct_release_of_local` skips the free while any lend of the
local is unconfirmed. Trap: a probe that reads an alias only inside the same
iteration cannot see a wrong free at list end; hold the alias in an outer
`var` across iterations (`relay_mut`, generic identity). Tests:
`struct_literal_local_release.rs`.

## Site F, lent entry copy, heap-Err release: pure-Simple twin of #13963 (2026-12-03)

- Site F: the twin's struct construct never copied a field initialiser, so the
  seed's in-place literal fix needs no twin. Local and global initialisers are
  shared, not snapshotted (a named gap); pinned by
  `struct_literal_inline_field_in_place_spec.spl`.
- Lent entry copy: `rsf_param_copy_exit_plan_v1` replaces
  `struct_param_copy_escapes_v1`. Bare lends to `entry_copy_params` positions
  are planned while `arg_temp_enabled` holds and confirmed in the call arm by
  `confirm_param_copy_lends_v1`; confirmed must equal planned or the copy is
  kept. In a plain frame where every field chain ends in a primitive scalar,
  the deep-copied inner blocks are freed too (`emit_param_copy_frees_v1`
  `inner_lists`). Spec: `struct_param_copy_free_on_exit_spec.spl`.
- Heap `Err`: `rsf_wrapped_enum_name_v1` admits any `Err` type, because
  `emit_wrapped_release_v1` was always variant-gated. Spec:
  `returned_result_free_spec.spl`.
- Bug doc: "Pure-Simple twin of #13963" in
  `doc/08_tracking/bug/native_struct_arg_per_call_leak_2026-12-01.md`.

## 2026-12-03 — pure-Simple twin, slice 4: unbound object temporaries and conditional, static, and method factories (todo 611)

- Conditional factories: `rsf_def_fresh_object_shape_v1` enumerates all
  `Return(Some(e))` and tail `If`/`IfChain`/`Block` leaves via
  `rsf_collect_return_leaves_v1`; `lower_if`/`lower_if_chain` call
  `rsf_mark_joined_fresh_object_v1` when an `else` covers every reaching arm and
  each arm yields a fresh local; `confirm_fresh_object_result_v1` checks
  `rsf_local_is_fresh_object_v1`.
- Static and method factories: in pure-Simple HIR, `static fn` has
  `fn_def.is_method == false` and `fn_def.is_static == true`, so
  `compute_object_borrow_summaries_v1` and `rsf_static_method_shape_eligible_v1`
  must gate on `fn_def.is_static` directly (keeping `method_symbol_ids` strictly
  for instance methods `fn_def.is_method and not fn_def.is_static`).
- Method calls on unbound temporaries (`Pt(..).sum()`, `Pt(..).twin()`,
  `Pt.origin()`, `Pt.make_at(..)`) frequently carry `MethodResolution.Unresolved`
  under MIR lowering when type inference did not populate `resolution`:
  - `method_calls_literals.spl` records `note_plain_static_method_call_v1` and
    `note_plain_method_call_v1` + `release_resolved_method_temp_objects_v1` in
    the `case Unresolved:` static-method and instance-method dispatch paths in
    addition to `StaticMethod`/`InstanceMethod`;
  - `rsf_fresh_object_call_link_v1` uses `rsf_unresolved_static_method_link_v1`
    and `rsf_unresolved_instance_method_link_v1` so nested factory temporaries
    (`Pt(..).twin().sum()`) and conditional static/method leaves are recognized
    both in HIR scans and at lowering confirmation.
- On the Cranelift JIT lane (`k1_jit_lane_run_modules_v1`), module-level class
  globals (`G_BASE`, `G_PARK1`, `G_PARK2`) are not pre-initialized before
  `main`, so JIT fixtures must assign them inside `main` rather than relying on
  top-level non-constant struct initializers.
- Specs: `test/01_unit/compiler/50.mir/object_temp_conditional_factory_release_spec.spl`
  (8/8) and `test/01_unit/compiler/backend/k1_jit_object_temp_conditional_factory_release_exec_spec.spl`
  (3/3; `+934 MiB` RSS saved at 1M churn under `SIMPLE_MEM_HARDEN=1` +
  `SIMPLE_ARRAY_FREE_QUARANTINE=1`).
- Not ported yet: heap-field ownership summaries (Fix 5/6) and scalar array
  release (S1–S3).

## 2026-12-04 — text accumulator release (TODO 510)

- `text_accum_release_v1` (`50.mir/array_move/text_accum_release_v1.spl`) runs on every
  lowered function right after `end_function()` (`_MirLowering/function_lowering.spl`) and
  emits `rt_string_free(L)` before a self-append copy-back `L = Copy(<rt_strcat_tagged result>)`.
- Proof, all on the finished MIR: `L` is a `LocalKind.Var` `Opaque("str")` local; every write
  is a strcat result or a text-literal `Const` through a single-use temp defined earlier in the
  SAME block (a hoisted def would be stored, and freed, every iteration); every read outside a
  `MirCallOrigin.Runtime` call to
  `rt_strcat_tagged` / `rt_string_char_count` / `rt_string_len` / `rt_text_eq_any` is an
  escape, and no release site may be reachable (CFG, back edges included) from an escape.
  Unmodelled instruction/terminator kinds leave the function unchanged.
- Trap: a lowering change that routes a text read through a new runtime call (e.g. a
  conversion that may return its argument) is automatically an escape -- add a call to the
  allowlist only if it neither returns nor retains its argument.
- `StringBuilderOpt` treats `rt_string_free(s)` inside a chain as part of the chain and drops it.
- Not handled: params, fields, globals, call-seeded accumulators, lambda bodies (separate
  `end_function()` in `lower_lambda_value_for_type`). Class methods are covered (same call
  site) but only observed on boot path `""` in the spec harness. Spec
  `test/01_unit/compiler/mir/text_accum_release_spec.spl`; record
  `doc/08_tracking/bug/native_text_concat_reassign_leak_2026-12-04.md`.

## Nested inner free and literal-bound struct local, pure-Simple twin of #14093 (2026-12-04)

- Inner-free plans are trees, encoded as a flat `[i64]` of
  `rsf_tree_node_v1` nodes (`[index, child word count, ..children]`; helpers
  `rsf_tree_split_v1`, `rsf_tree_children_v1`, `rsf_intersect_indices_v1`).
  Emission recurses (`emit_guarded_struct_free_with_inner_v1`,
  `emit_param_copy_frees_v1`); a sub-field is freed before its owner, each behind
  its own heap-tag guard. Never list a level the entry copy did not duplicate:
  `rsf_entry_copy_inner_tree_v1` mirrors `copy_struct_value_recursive`.
- `val p = Memo(..)` joins the release set (`scan_literal_struct_let_v1`,
  `maybe_register_literal_struct_let_v1`). Lends use `literal_lend_params`
  (entry-copy positions plus read-only-leaf borrows), planned in
  `param_copy_lend_*` at the `Let` (after the per-function reset) and confirmed
  per call; the release edge checks `param_copy_lends_confirmed_v1`. Traps: read
  `last_literal_object_local` before `maybe_register_literal_object_let_v1`
  zeroes it; the leaf-borrow predicate is positive, never "not
  `site_j_keeps_struct_entry_copy_v1`" (that also admits `mut` siblings and short
  params); `compute_entry_copy_params_v1` must not require a fresh return.
- AOT LLVM only (`free_returned_structs`); `free_literal_object_locals` (JIT,
  todo 611) turns this release off. Spec
  `test/01_unit/compiler/50.mir/struct_literal_local_release_spec.spl`; bug doc
  "Pure-Simple twin of #14093" in
  `doc/08_tracking/bug/native_struct_arg_per_call_leak_2026-12-01.md`.

## 2026-12-04 — Option methods must read a presence-bit word's bit

- `d.get(k)` over int values, `.?` and `.ok`/`.err` produce a DECODED
  payload-or-nil word and record its presence bit in `presence_word_locals`
  (`presence_word_bit(id)`, copied onto `val` bindings). A present `3` IS the
  nil word (`RT_NIL`), so no runtime helper can answer presence from the word.
- Every consumer must test the bit: `== nil`, `.?`, `??` did; `.is_none()`,
  `.is_some()` and `.unwrap()` in `try_lower_option_method` did not, and
  `.unwrap()` also decoded the word a second time (`4 >> 3 == 0`). The P4
  compiler then lost the `print` (3) and `println` (4) builtin tags.
- A new Option consumer must check `presence_word_bit` first and must not mark
  the payload as a runtime value. Spec
  `test/01_unit/compiler/50.mir/dict_get_option_method_presence_spec.spl`; bug
  `doc/08_tracking/bug/native_option_method_ignores_dict_get_presence_bit_2026-12-04.md`.

## 2026-12-05 — a `var` keeps its presence bit in a mutable bool slot

- The Let copy path gives every presence-word binding (`val` and `var`) its
  own bool slot: `presence_word_locals[binding] = slot`, `slot = copy(bit)`.
  A `val y = x` therefore snapshots `x`'s bit instead of aliasing its slot.
- `lower_assign_var` routes a write to such a `var` through
  `assign_presence_word_var`, which always writes the word AND the slot:
  another presence word copies both; `nil` writes word 3 and `false`; a
  provably scalar payload (`x = 5`) writes the raw word and `true` (no
  `rt_enum_new`); any other optional value is classified once at the write
  (`rt_is_some` + `rt_unwrap_or_self`). The var's markers and HIR type are
  never changed there.
- The slot is a mutable local, so loops and `if` merges are sound by
  construction. Never remap or erase a var's `presence_word_locals` entry
  after its binding: the maps are flow-insensitive, and a reader lowered
  before the write (a loop body) would disagree with one lowered after it.
- Consumers that do NOT read the bit get the handle it describes,
  `presence_word_as_option_handle` (`switch_operators_calls.spl`):
  `bit ? Some(word) : nil`. Wired at `ensure_option_handle` (returns,
  arguments, Optional-typed stores and bindings), the `lower_enum_match_flat`
  scrutinee, and every Option method except `is_some`/`is_none`/`unwrap`. The
  runtime classifier used to read a present 3 as nil there and decode the
  already-decoded word again.

## 2026-12-05 — presence-bit consumer audit (box only where a value is kept)

- Two rules for an int presence word (`presence_scalar_word_bit(local) >= 0`):
  - A consumer that keeps an Option VALUE gets the handle, through
    `presence_optional_value_handle`. That helper boxes only while the
    local's own HIR type is `Optional`. The `if val` / `while val` binder
    also has a bit, but it is payload-typed and must stay a plain int; an
    ungated version boxed `xs.push(v)`. `box_runtime_value`
    does this first: the word is marked a runtime value, so it used to go into
    containers unchanged. That one hook covers array literals, `push`, index
    stores, dict values and generic `T` arguments. Tuple literals and closure
    captures do not box, so they call `presence_word_as_option_handle` directly.
  - A consumer that only tests or compares reads the bit and the word, with no
    runtime call. These are `lower_cond_operand` (`.?` and a bare `if x:`),
    `lower_scalar_optional_eq_plain` / `_eq_optional` (through
    `scalar_optional_is_none_v1`), and the `rt_unwrap_or_self` path of
    `option_scalar_payload_via`, where the word is its own payload.
    `rt_unwrap_or_trap` still goes through the handle, so absence traps on
    the bit.
- An inline `.ok` in a container used to be boxed with `rt_value_int_wide`,
  as a plain int rather than an Option.
- Still open:
  - (Closed 2026-12-05, see the section below.) String interpolation of an
    Optional.
  - (fixed 2026-12-05) `for v in opt` over a scalar Optional lowers as the
    `if val` desugar inside a one-shot loop frame (`lower_for_optional_scalar_v1`,
    `for_opt_exit`). Detection is `for_optional_scalar_payload_v1`; an inline
    `d.get(k)` is typed from the receiver's declared Dict.
  - (fixed 2026-12-05) Generic-class `T` arguments: the slot is masked raw,
    so the handle is built in `adapt_class_erased_raw_operands_v1` via
    `presence_optional_value_handle`. This happens ONLY when the receiver
    instantiates `T` as Optional (`class_erased_slot_is_optional_v1`).
    `Bx<i64>.put(hit)` must stay raw.
    - Trap: the receiver local's HIR type is the constructor's inference.
      `Bx(v: nil)` gives `Bx` with no type arguments, and `Bx(v: 0)` gives
      `[i64]` from the literal. Read the symbol's declared type first.
    - Spec: `optional_for_and_generic_class_arg_spec.spl`.
  - The for-opt body is lowered directly rather than through `lower_if`.
    `lower_if` returns the unit join slot, so the discarded body tail could
    not be freed through it.
  - Measure consumer changes with a control: lower the same body with
    `hit: i64?` as a parameter and diff the MIR call and label lists against
    base. Binder and control lines must stay byte-identical.
  - Spec: `test/01_unit/compiler/50.mir/presence_word_consumers_spec.spl`.

## 2026-12-04 — pure-Simple twin, slice 5: owned nested class-literal fields (todo 611)

- A released literal-bound local (`val o = Outer(inner: Pt(..), n: ..)`) also
  frees a field whose named initializer is a class literal of the field's
  declared class type, through the existing `returned_struct_inner_syms` +
  `emit_guarded_struct_free_with_inner_v1` path (inner guarded `rt_free`
  inside the outer guard, on every release edge).
- Scan: `rsf_literal_owned_object_fields_v1`, only when the local has zero
  bare mentions (no lend, method call, alias: the borrow summary proves where
  the BLOCK goes, not where `o.f` goes). Every outermost chain through `f`
  must be exactly `o.f.g` with `g` scalar (`rsf_layout_field_is_scalar_v1`);
  any other chain drops `f`. Classes only (`rsf_class_layout_key_v1`): a value
  struct is copied on store. Positional arguments and repeated names: kept.
- Lowering confirmation: `lower_struct_construct_core` resets
  `last_literal_object_local` before each field value and records the fields
  whose stored operand IS the nested literal's own `Aggregate(Struct)` dest
  (`last_literal_object_owned_indices/_names`, consumed by
  `maybe_register_literal_object_let_v1`). Unconfirmed = leak, never a free.
- One level only: `Deep(mid: Outer(inner: Pt(..)))` frees `mid`, not
  `mid.inner`. Array and string fields are not ported: array literals do not
  run on the Cranelift JIT lane (`rt_array_push` signature refused,
  `rt_value_int_wide` unbound; probed 2026-12-04).
- Specs: `test/01_unit/compiler/50.mir/literal_object_owned_field_release_spec.spl`
  and `test/01_unit/compiler/backend/k1_jit_literal_object_owned_field_release_exec_spec.spl`.

## 2026-12-06 — todo 878 group A: `x = []` / `x = fresh()`, void-tail push, iterated array

- Seed `ReleaseScan::fresh_array_overwrite` admits an empty literal and a plain call whose every definition
  returns a fresh array of the slot's element (`returns_fresh`); the `Assign` arm confirms the stored register
  is that call's result (`value_plain_call`) or fails closed. Twin: `rsf_prim_array_call_link_v1` +
  `last_plain_struct_call_local` in `maybe_free_overwritten_array_v1`.
- Void tail: seed `block_release_locals` runs `stmt_list(body, return_type == VOID, ..)`; twin passes
  `rsf_returns_unit_v1(fn_)`. Seed trap: an UNANNOTATED fn whose body ends in a value is `Any`, not void
  (`body_produces_value`), and returns the array; twin defaults unannotated to `Unit`.
- Seed `iterated_array_local`: `for v in x` over a scalar-array local is not an escape, because a body that may
  change `x` walks the #14468 entry snapshot. Twin keeps `rsf_iterated_v1` (no snapshot there).
- `[text]` arrays stay unreleased (S1 condition 4). Specs: `jit_block_array_release_group_a_spec.spl`,
  `array_local_overwrite_push_release_spec.spl`, `source_authority_cache_transient_scope_spec.spl` (#14367).

## 2026-12-05 — pure-Simple twin: array local overwrite + dead-value push (seed #14446 / #14463)

- Builds on the primitive / push-built array release of #14481 (`scan_array_release_let_v1`, modes 3-5).
- Push value: `x.push(v)` evaluates to the array (`lower_unresolved_array_push` returns the receiver).
  `rsf_push_scan_v1` counts every push wherever it stands, so `fn f() -> [i64]: var x: [i64] = []; x.push(n)`
  and `val y = x.push(n); y` released the array the caller then received. The scan now also requires
  `push_count == rsf_array_stmt_events_v1(..).0`: only a push whose value is dropped counts (an expression
  statement that is not its block's last evaluation, or the last evaluation of an `if` arm / loop body in
  statement position whose own value is dead). A function body's last evaluation is its result.
- Overwrite: a primitive-layout local with a literal initializer may be overwritten by a plain `x = [..]`
  statement (empty, or primitive elements; a declared `[prim]` type vouches for the elements). The scan calls
  `rsf_escape_scan_ex_v1(.., allow_overwrite)` and adds the overwrite count to the exempt sum;
  `array_overwrite_syms` marks the sym and `maybe_free_overwritten_array_v1` (from `lower_assign_var`)
  frees the old buffer just before the store, the new value being already evaluated.
- Not admitted: an array a `for e in x` iterates (the loop reads the buffer across its body), a struct /
  class element array, a non-literal value, an overwrite inside a `match` arm or any value expression.
- Narrower than the seed: `[v; n]` literals and lends to borrowing callees. The tail of a function body
  always counts as its result, also in a function that returns nothing: that local is kept (a leak).
- An overwrite value that is not its literal's own aggregate (`array_lit_owned` miss) revokes the release.
- Spec `array_local_overwrite_push_release_spec.spl` (MIR level only).

## 2026-12-05 — pure-Simple twin: array literal place copy + fresh array release (seed #14249 / #14275)

- `lower_array_lit` (`method_calls_literals.spl`) snapshots a value struct read from a named place
  (`Var`/`NamedVar`/`Field`/`Index`) through `maybe_copy_struct_value` (not opt-in), so `[x, x]` holds two
  blocks. An `Index` place is NOT snapshotted: the decoded element local is `i64`-typed and the copy declines
  (same limit as `val e = xs[0]`). The last bare mention of a by-value parameter in a returned literal MOVES
  its entry copy (`compute_array_literal_moves_v1`, decided from HIR: one return-leaf literal, every mention
  a direct bare element, param keeps its site-J entry copy). Spec `array_literal_place_copy_spec.spl`.
- Release (opt-in `free_returned_structs`, `returned_struct_free_v1.spl`): `compute_fresh_array_returns_v1`
  admits callees whose every leaf is a non-empty literal of struct literals, fresh-struct calls or
  entry-copy parameters; `scan_array_release_let_v1` admits `val r = [..]` / `val r = fresh_array_fn(..)`
  whose other mentions are `r.len()` or scalar field reads through an index (`rsf_array_read_exempt_count_v1`;
  HIR fields carry no types, the element layout decides); `maybe_register_array_let_v1` confirms the binding
  is a plain `Copy` of the `ArrayLit` aggregate / plain call result; `emit_fresh_array_release_v1` loops
  `rt_array_len`/`rt_array_get`, guarded `rt_free` per element, then `rt_array_free`. Elements are freed only
  when `array_lit_owned` (every element confirmed a snapshot, moved entry copy, struct literal or fresh
  call) holds; class arrays and unconfirmed literals free the buffer only. Spec `array_literal_release_spec.spl`.
- Rust seed twin (`returned_struct_free.rs`, 2026-12-05): also releases `[i64]/[i32]/[f64]/[bool]` fresh arrays (buffer
  only; packed `[f64]` literal confirmed by `rt_array_new_with_cap_f64`) and `var r: [S] = []` arrays built by `push`
  (elements owned only when EVERY push arg is a struct literal / fresh-struct call: `push` does not snapshot, so a
  pushed place aliases and is never owned); a callee `var r = []; r.push(make(i)); r` is a fresh-array callee. The Simple
  twin has none of this yet.
- Traps: flat HIR has no `type_` on literals/fields (`has_type_` false), so modes come from elements and
  params; a `Let` carries a present-but-uninformative declared type, so compare only a resolved one.

## 2026-12-05 — pure-Simple twin: text-loop character release (seed #14468)

- `for ch in s:` / `for ch in s.chars():` lowers to `chars = rt_string_chars(s)` plus the counted array
  loop (`lower_for_array_indexed`); the loop variable is `Copy(rt_interp_cstr(rt_array_get(chars, i)))`, an
  interior pointer into the element string. Nothing freed the element strings.
- `text_loop_char_release_v1` (same file as `text_accum_release_v1`, run right after it at the end of
  function lowering, under `free_returned_structs` like the other twin releases) inserts `rt_string_free(element)` at the top of the block that steps the
  counter. It is a proof on the finished MIR, not on HIR: twin HIR is mostly untyped, so "only read" is
  decided from what lowering emitted.
- Rules: the array is single-def `rt_string_chars`, read only by `rt_array_len` and one `rt_array_get`;
  aliases are the element, `rt_interp_cstr` of an alias and single-def `Copy`/`Move` of an alias; every
  other alias read is a `TAR_BORROWING_CALLS` argument; each read is dominated by its alias's definition
  (reachability with the defining block removed); the counter has two defs (start = `Copy` of a constant 0
  in the `chars` block, `i = Copy(i + 1)` in one block); that block is reached only through the body and no alias is read
  after it.
- Kept (never miscompiled): pushed (`rt_interp_cstr` again, then `rt_string_new`), stored, returned,
  passed to a user function, captured, copied into a reassigned variable, a named `val cs = s.chars()`.
  `break` / `return` free the element at the end of their own block (`tlc_exit_blocks`, 2026-12-06):
  a block the element's block dominates whose terminator is `Ret` or a `Goto` out of that region. A
  conditional exit (`If` / `Switch`) keeps the string.
- A `defer` in a loop body, the seed's last negative, cannot be written in the twin (top-level `defer` is
  replayed as statements, any other placement is a build error).
- Runtime contract read in `src/runtime/runtime_native.c` only: `rt_string_free` refuses shared cache
  strings and unregistered pointers, `rt_array_free` is shallow. Not yet run natively.
- Spec `text_loop_char_release_spec.spl` (MIR level); its last group runs the pass on hand-edited MIR for
  the rules source cannot break.

## 2026-12-05 — string interpolation of an Optional

- Owner decision (2026-12-05, second ruling): `"{x}"` prints EVERY Optional
  bare, as the payload or `nil`. That covers `d.get(k)`, `.ok()` / `.err()`
  and typed `T?`. The debug form `"{x:?}"` prints `Option::Some(<payload>)` /
  `Option::None`, the text of `rt_opt_value_to_string` (owner rule
  2026-11-06). A non-Optional lowers identically under both forms.
- `:?` reaches MIR as `HirInterpolation.has_format` / `format == "?"`.
  `lower_string_interpolation` passes `debug` into
  `render_optional_interp_operand`, and `render_option_by_presence` takes
  `bare = not debug`. The parser sets the flag in
  `flat_bridge_build_string_regions` through
  `parse_interpolation_fragment_formatted_at` (`core/string_interpolation_expand.spl`).
  It strips `:?` only when the region fails to parse as written.
- `render_optional_interp_operand` (`expr_dispatch.spl`) handles only
  operands whose HIR type is `Optional` with an int or text payload:
  - int: branch on presence (the bit, else `rt_is_none`), then render the
    payload with `rt_raw_i64_to_string` in the `interp_opt_some` arm;
  - decoded text word: the same branch;
  - boxed text handle (`render_boxed_option_text`): `rt_is_none` decides
    presence FIRST, and the `rt_unwrap_or_self` payload is the Some-arm
    text. It no longer calls `rt_opt_value_to_string`, which had decided
    absence by comparing the payload word with nil.
- Pure-Simple interpreter: `eval_interpolated_string` renders through
  `interp_value_to_string(value, debug)`. `value_to_string` (9 other
  callers) keeps the Option form.
- Trap: a scalar Option handle stores its payload RAW. Never send an
  unwrapped int payload to `rt_opt_value_to_string`: a present 3 is the nil
  word and would print `Option::None`.
- Do not render an Optional through `coerce_concat_operand`. Its MIR type is
  the nominal `(bool, T)` tuple, but the value is one handle word.
- Open: `bool?`, `f64?` and struct payloads keep the old lowering under
  both forms. The k1 Cranelift lane binds no `rt_enum_new` or
  `rt_unwrap_or_self`. The Rust seed literalizes `{x:?}` and prints a typed
  `T?` in the Option form.
- Specs: `test/01_unit/compiler/50.mir/optional_interpolation_render_spec.spl`,
  `test/01_unit/compiler/frontend/interp_debug_format_spec.spl`,
  `test/feature/usage/string_interpolation_optional_debug_spec.spl`.

## 2026-12-06 — boxed text copy freed after `rt_string_builder_push` (seed #14486 twin, todo 878)

- `box_text_abi_args` (`_MirLoweringExpr/switch_operators_calls.spl`) copies each text argument of a
  `boxed_text_arg_indices` extern with `rt_string_new(ptr, len)`. It now also returns the copies to
  free; `emit_resolved_direct_call` frees them right after the call (`emit_boxed_text_copy_frees`)
  when `boxed_text_copy_freed_after_call(name)` (`text_extern_abi.spl`) holds. Only
  `rt_string_builder_push` qualifies: the runtime copies the bytes into the builder buffer. The other
  boxed callees keep their copy (nothing shows they do not retain it).
- The seed's LLVM backend has the same rule at both boxing sites (`free_boxed_text_copies`,
  `codegen/llvm/backend_core.rs`); cranelift had it since #14486.
- Spec `test/01_unit/compiler/50.mir/boxed_text_push_copy_free_spec.spl` (MIR level, red 0 frees on the
  base, green 1 and 2 frees; `rt_text_to_bytes` keeps its copy).

## 2026-12-07 — `d.get(k)` over f64 is a real `f64?` Option handle (TODO 889)

- Owner decision: no presence-bit side channel, no NaN sentinel. `lower_dict_runtime_read` sends
  `as_option` + F64 value type to `dict_get_f64_option_handle` (`expr_dispatch.spl`): miss = bare nil
  word 3 (no allocation), hit = decode on that edge + `emit_option_handle_with_disc(.., 0)`.
- The result is registered like any `f64?` handle (`option_value_locals`, runtime value, HIR `f64?`),
  so consumers need no change: after the handle the callee sequence equals the `f64?` parameter control.
- Trap: a decoded F64 word typed `f64?` silently routes `rt_is_none`/`rt_is_some` onto the double; the
  int/text/bool presence tricks do not transfer to floats.
- Spec `test/01_unit/compiler/50.mir/dict_get_f64_option_handle_spec.spl` (base 10 red, fix 15/15).
- Follow-up: F32 takes the same helper (handle holds widened f64 bits, typed `f32?` so `{x}` uses
  `rt_raw_f32_to_string`); spec 26/26.
- Enum Optionals branch on `rt_is_none`; `Result`/`Option` are not `Named` enums, so no exclusion
  is needed (pinned). Trap: an enum Optional's MIR type is the `(bool, T)` tuple, so without the
  nominal arm it fell into the tuple render. `rt_is_none` is safe on a user enum handle (only
  `enum_id` 1 is Option).
- Superseded 2026-12-07 (owner decision, branch work/enum-interp-variant-name): a user enum renders
  its VARIANT in every lane, `Color::Red` / `Shape::Circle(2.0)` / `Fig::Box(3, 4)`, not `<Color>`.
  `render_enum_interp_text` (`expr_dispatch.spl`) reads `rt_enum_discriminant`, compares it against
  the static `enum_variant_index(_q)` / `enum_variant_discriminants(_q)` tables (the ones
  `rt_enum_new` used), and each `interp_enum_variant` block emits a constant `Enum::Variant(`
  segment and renders slots by their declared type: one payload via
  `decode_declared_enum_payload_slot`, 2+ via `rt_tuple_get` + `decode_enum_tuple_payload_slot_v1`
  (exactly the match-binding decode), then `rt_raw_{i64,u64,f64,f32,bool}_to_string`, text copied,
  a nested enum recursively (depth 3), struct/class as `<Name>`/`<object>`. The Optional arm (payload
  kind 6) unwraps with `rt_unwrap_or_self` (Option-tagged only; a bare enum handle passes through).
  `.to_text()` / `.to_string()` on an enum without its own method takes the same render.
  Trap: a unit variant may be registered as an empty TUPLE (kind "tuple", 0 types), so "no slot
  types" means unit, not "unknown payload". Open: other slot types render `<?>` (TODO 1007).
  The C runtime's `rt_enum_register_name` / `rt_core_format_enum` (seed codegen registers names at
  construction) stays unwired in pure Simple, so any native path that reaches `rt_to_string` with a
  user enum (e.g. a bare `print c`, not covered by this change, not measured) gets its opaque fallback.
- 2026-12-07 (work/enum-render-shared-fn, TODO 1007): the variant branches live in ONE function per
  enum per module, `__enum_to_text_<Enum>_<hash16>` (`fn(handle) -> text`; hash over
  `current_module_id` + variant-table key), built by `enum_render_function_v1` and published through
  `native_trait_thunks` (so lambda lifts copy it in/back and both publish lanes emit it). Every site
  (interpolation, Optional, `d.get`, `.to_text()`, `print`/`println`/`eprint`) emits one call. A
  placeholder is pushed BEFORE the body is lowered, so a recursive enum calls itself (no depth cap).
  Trap: lowering a synthesized function inside `self` needs a fresh `MirBuilder` (module carried
  over, copied back) AND every `reset_function_local_tracking` table saved/reset/restored -- LocalIds
  restart at 0, so a leaked `fresh_text_temps[n]` becomes a stray free in the caller. Payload slots
  follow the interpreter's `value_to_string` (never bare): char `rt_char_from_code`, Optional
  `Option::Some(v)`, `[i64]`/`[text]` `rt_to_string`, tuple/dict constant `<tuple>`/`<dict>`. Open:
  generic `T` slots and other array element types render `<?>`.
- 2026-12-08 (work/todo1007-enum-text-20261208, TODO 1007 b): an array slot goes through
  `rt_to_string` when `enum_payload_array_self_describing_v1` admits it -- signed or <= 32-bit ints,
  f64, bool, text, `[u8]`, nested arrays of those. Rule: admit only element types whose BOXED form
  (`box_runtime_value`, used by every array literal) the C formatter decodes as the interpreter
  prints: char boxes as a tagged int (prints its code), f32 widens to f64 (long form), u64 >= 2^63
  boxes signed, records/enums carry no runtime name -- those stay `<?>`. A generic `T` slot is
  stored RAW per instantiation (`decode_instantiated_enum_payload_slot_v1`), so the per-enum function
  cannot render it without per-instantiation functions. `rt_enum_register_name` exists in C but
  `rt_core_format_enum` renders payloads with `rt_to_string` over raw words: wiring it is only
  correct for payloadless variants.
- 2026-12-08 (work/todo1007-ac-20261208, TODO 1007 a/c): a generic enum renders through one
  `__enum_to_text_*` function PER CONCRETE INSTANTIATION -- `enum_render_instance_key_v1` adds the
  `hir_type_shape_key` of `Hold<i64>` to the name hash only when the type has arguments and none is
  still a type parameter (non-generic names are byte-identical; a render inside a generic body keeps
  the per-enum function, `T` -> `<?>`). `enum_render_slot_type_v1` substitutes slots with
  `substitute_enum_payload_type_params_v1` and keeps the result only for Named / scalar / text, the
  kinds where `decode_declared_enum_payload_slot(raw, inst)` equals the match-binding
  `decode_instantiated_enum_payload_slot_v1`. Every render site passes the static type
  (`local_interp_enum_instance_v1`, the Optional inner, a nested slot type). Trap: the pure-Simple
  interpreter cannot construct a generic enum (`unresolved method call: Full (receiver kind
  function)`), so there is no interpreter oracle for generic payloads. (c): `rt_enum_register_name`
  is emitted at the cold `rt_to_string` sites (`coerce_concat_operand`, print aggregate) for the
  PAYLOADLESS variants of every user enum the aggregate's static type names
  (`emit_enum_name_registrations_v1`), never next to `rt_enum_new`: the FV2 region contract
  (`verification_region_effects.spl`, `verification_ir.spl`) admits only rt_enum_new /
  _discriminant / _payload on the construction path. `enum_payload_array_self_describing_v1`
  rejects ints wider than 64 bits (`i128` itself lowers to `Int(64, true)` in HIR).
- 2026-12-08 (work/generic-enum-decode-20261208, TODO 1007): a user generic enum built in a
  FREE generic body decodes at the call. The storage convention is unchanged: a concrete
  `Hold.Full(2.5)` stores the RAW slot word, and `fn mk<T>(x: T) -> Hold<T>: Hold.Full(x)` stores
  the TAGGED `T` word (`lower_call` boxed it). `decode_erased_user_enum_call_payload_v1`
  (`enum_constructor_payload.spl`, chained after `decode_erased_scalar_call_payload` in
  `lower_call`) is the user-enum twin of the Option/Result M1 decode. When every enum argument is
  a type parameter bound from an encoded argument slot, it branches on `rt_enum_discriminant`.
  Each single-slot bare-`T` variant bound to an int (not u64), float, bool or char is decoded and
  REBUILT, never mutated. That costs one `rt_enum_new` per decoded result; concrete construction
  is unchanged. The merged word carries the `Hold<f64>` instance type, so match binding and the
  per-instantiation render read it raw.
  - Gates:
    - Any parameter carrying a generic nominal (`Hold<T>`, also nested) is excluded. Such an
      argument enters raw, so the result could be either encoding.
    - Tuple payloads are excluded. They are tagged on both sides
      (`encode_enum_tuple_payload_slot_v1`).
    - Methods are excluded. Generic-class methods keep `T` plain and never reach this path.
  - Spec: `test/01_unit/compiler/50.mir/generic_enum_result_decode_spec.spl`.
- 2026-12-08 (work/generic-enum-decode2-20261208, TODO 1007): the same decode walks the declared
  result type. `erased_enum_decode_plan_v1` builds a per-variant table for one concrete instance:
  a bare-`T` scalar slot, or a nested generic user enum slot (`Wrap<T>.W(h: Hold<T>)`) whose own
  plan decodes. `emit_erased_enum_rebuild_v1` decodes the inner enum, then rebuilds the outer one.
  A slot `Hold<T>?` (`WO<T>.W(h: Hold<T>?)`) goes through `emit_erased_option_rebuild_v1`
  (`rt_is_some` / `rt_unwrap_or_self`, then `Some` is rebuilt). Each rebuilt level costs one
  `rt_enum_new`.
  - The admission is unchanged: no parameter carries a generic nominal, so every enum in the
    result was built by the erased body.
  - Trap: a self-referential slot (`Nest<T>.More(n: Nest<T>)`) makes the static walk recurse
    forever. `visiting` holds the enum keys on the walk, so that slot is not walked; the other
    slots still decode.
  - Superseded 2026-12-08 (work/generic-enum-shapes-20261208): a TOP-LEVEL `Hold<T>?` result
    is now rebuilt and typed `Hold<f64>?`. Trap: HIR types the `if val` binder's arm pattern
    as the declared `Hold<T>`, so `enum_arm_payload_instance_v1` picked that and decoded a
    tagged `T`. It now prefers a concrete subject instance of the same enum over an arm type
    that still names a type parameter; `match`, `!`, `??`, bound locals and render agree.
  - Also rebuilt now: a native tuple result whose elements are generic-built enums or carry no
    type parameter (new tuple aggregate), an array `[Hold<T>]` (new array, one rebuild per
    element; the new array keeps the call result's MIR array type, else `.map` unboxes the
    handle with `rt_value_as_int_wide`), and enum slots of a multi-slot (runtime tuple) payload
    (new payload tuple). Still open: `(Hold<T>, T)` tuples (the `T` word is tagged),
    `Result<Hold<T>, E>`, recursive slots. Spec:
    `test/01_unit/compiler/50.mir/generic_enum_result_shapes_decode_spec.spl`.
  - Parameter side, open as one item: `pick<T>(h: Hold<T>, x: T)` and the mirror direction.
    - MIR shape: a free body int-boxes (`rt_value_int_wide`) a single-slot bare-`T` match binder
      when it is returned or passed to a `T` parameter. That is right only for a raw i64
      payload.
    - Tagging the enum argument needs every caller to comply. Callers in a generic context
      where `T` is unbound, unbound concrete instances and indirect calls cannot, and their
      raw i64 payloads would flip from right to wrong.
    - Neither single storage convention closes it:
      - Always-tagged slots break generic-class methods, which build and match raw.
      - Converting in the erased body fails because a raw record pointer and a tagged int
        share tag 000.
  - Spec: `test/01_unit/compiler/50.mir/generic_enum_nested_result_decode_spec.spl`.
- 2026-12-08 (work/enum-runtime-render-20261208, TODO 1007 c): the runtime calls the emitted
  render function. `emit_enum_name_registrations_of_type_v1` also emits
  `rt_enum_register_renderer(enum_id, <addr of __enum_to_text_*>)` (address = `emit_const(Str(name),
  FuncPtr)`, the fn-value shape the LLVM backend maps to `@name`), and `rt_core_format_enum` (C)
  / `heap_value_to_display_string` (Rust seed) call it before the name table. Traps: (1) the table
  is keyed by enum id, shared by every instantiation, so register ONLY the instantiation-free
  function (`enum_render_function_v1(owner, None)`; `T` slots render `<?>`); (2) call
  `enum_render_function_v1` BEFORE `var b = self.builder` -- it swaps the builder while lowering
  the body; (3) never at `rt_enum_new` (FV2 contract). An array payload slot of a user enum is now
  self-describing (the render body registers its element enums first). Still open: `.to_text()` of
  an aggregate (lowering not located) and `rt_value_to_string` over `any` (reaches the table, but
  nothing registers at an untyped site). C selfcheck:
  `src/runtime/test/enum_renderer_selfcheck.c`.

## 2026-12-07 — large integers in promoted roots are walked as pointers

- The transient promote walk (`rt_transient_heap_promote`) asks
  `rt_transient_raw_words` about every child word. A tag-0 word (an integer,
  stored as `value << 3`) that equals the start address of a registered raw or
  struct block is followed as that block. The runtime has no type information,
  and the C and Simple twins use the same rule.
- 2026-12-07, general fix (owner option 2), enforcement OFF by default: a struct
  allocated by the LLVM lane (opt-in: `SIMPLE_LLVM_STRUCT_PTRMAP=1`) carries a pointer map (`rt_alloc_ptrmap`,
  `src/runtime/rt_ptrmap.h`) built from `MirTypeDef.scalar_word_mask`, i.e. the
  DECLARED HIR field types (`mir_declared_scalar_word_mask_v1`), never from
  `lower_type` output, which erases to `I64`. `SIMPLE_TRANSIENT_PTRMAP=census`
  reports scalar-typed fields that hold a live reference; `enforce` stops the
  walk following scalar words. Trap: an `i64` field holding an `rt_alloc`
  result or an extern handle is a real reference; run the census before
  enforcing. Status and commands: round 5 of
  `doc/08_tracking/bug/mir_unit_per_module_cost_scales_with_closure_2026-11-28.md`.
- Canonical type ids are `1000000000 + 30-bit digest`, so their words fall at
  7.45-15.45 GiB. Once the worker heap covers that band, thousands of ids
  alias live blocks and one promote walks the persistent graph (44-60 s per
  module at closure 1649, under 0.3 s at closure 513).
- `promote_transient_owner` therefore walks `canonical_type_symbols` and
  `canonical_type_symbol_names` only when `canonical_type_symbols_epoch` moved
  since they were last retained (`canonical_type_symbols_need_promotion_v1`).
  Every writer must call `canonical_type_symbols_touch_v1` (mint, legacy
  reverse fill, preseed). A nested lowering gets the dicts through
  `canonical_type_symbols_lend_v1`, which counts a change up front, and gives
  them back through `adopt_canonical_type_symbols_v1`; never assign them
  directly. The counter is explicit so the guard does not rely on
  `Dict.len()`. `check-mir-transient-scope-boundary.shs` pins the helpers.
- A new closure-sized table of large integers in a promoted root will hit the
  same cost. Check it with the gdb method in
  `doc/08_tracking/bug/mir_unit_per_module_cost_scales_with_closure_2026-11-28.md`
  ("2026-12-07 (round 3)").
- In the seed interpreter a Dict assignment copies. On the native lane the
  dict handle stayed the same across three modules, which suggests sharing but
  does not prove it. Do not rely on either when a table crosses a nested
  lowering.

## 2026-12-08 — per-binding / per-method-call scans inside one module's transient scope

- Everything allocated while one module is lowered is retained until the module's scope
  ends, so a per-binding or per-call helper that allocates is multiplied by the size of the
  module. The full-CLI MIR worker was killed in `switch_operators_calls`
  (`doc/08_tracking/bug/mir_shard_first_module_lowering_growth_2026-12-08.md`).
- Read one local in place: `MirBuilder.local_short_borrow(id)` and
  `copy_local_short_provenance` go through `_local_position`. Never write
  `for definition in self.builder.locals`: it binds each element to a `MirLocal` copy.
- Read one symbol's kind with a `SymbolTable.symbol_is_*_scalar_raw(raw)` accessor
  (`symbol_is_type_param_scalar_raw`, `symbol_is_type_declaration_scalar_raw`). On a hot
  path, never use `get_symbol_raw(...)` just for `.kind`: it allocates an Option box.
- The `compute_struct_return_releases_v1` walkers (about 1 GiB on that module) now share
  one per-function body index; see the 2026-12-09 section below.
- To measure one heavy module from the same starting state, seed the MIR queue with
  claims for every other module. A claim file is `sha256(module name).claim` holding
  `owner\nname\nkey\n`. The worker then lowers only the unclaimed targets.

## 2026-12-09 — returned-struct release scan: one body index per function

- `compute_struct_return_releases_v1` (`_MirLowering/returned_struct_free_v1.spl`) asks
  many whole-body questions about each candidate `Let`: escape, mentions, tail mentions,
  lends, pushes, scalar field / unwrap chains, read exemptions, iteration, wrapped reads,
  variant tests. Each used to be a fresh `hir_children_of` BFS over `fn_.body`, and every
  walk's child arrays stay alive until the module's transient scope ends.
- `RsfBodyIndexV1` lists the body once in `hir_children_of` preorder: `nodes` plus `kind` /
  `sym` / `aux` / `aux2` columns and `end[i]` (subtree end). It is built lazily by
  `ensure_v1` on the first question and is local to `compute` (a `MirLowering` field would
  have to be listed in `transient_owner.spl`'s promote list). It is a class, so it is passed
  by reference.
- Porting a walk: "do not descend" is `i = end[i]`; a `Let`'s init starts at `end[i + 1]`
  (child 1 is the declared type); a block's statements and value are consecutive siblings,
  so a let's tail is the next `rest` siblings after `end[let_pos]`. DFS order is safe only
  because every question is a count or any/all — keep it that way.
- Keep the per-node rule identical; a prefilter may only skip nodes the original rule
  ignores. Module-prologue passes (`compute_entry_copy_params_v1` and friends) still use
  the walks, and `returned_struct_free_body_index_spec.spl` compares every indexed question
  with its walk for every symbol of a fixture. Add a new question there when you port one.
  `returned_struct_free_let_verdicts_spec.spl` pins the per-let verdicts on both lanes.

## Seed: `op=` with an `any` operand, and erased-receiver user methods (2026-12-09)

- **`x op= v` takes the type of `x op v`, not of the slot.** The HIR desugar
  (`hir/lower/stmt_lowering.rs`) builds `x = x op v`. With a numeric `x` and
  an `any` `v`, MIR computes the op through `rt_any_*` (boxing `x`), so the
  value is TAGGED and must be typed `any`
  (`Lowerer::numeric_op_any_right_is_any`, the same predicate
  `lower_binary` uses). The local / field / element store decodes it from
  that HIR type; typed as the slot, the tagged sum was stored
  (`i += 7` held 57).
- **A class argument is not specialized into an untyped callee; a value
  struct is.** So `fn ug(b, i): b.get(i)` sees a class object as an erased
  `ANY` receiver. `get` then
  falls to the collection `rt_get`, and a trait declaring the name pulls the
  call onto that trait's vtable even for an object that has none.
- **Rule:** on an erased receiver, MIR tests each unit owner that declares an
  instance method of that name and arity (`erased_receiver_method_owners`)
  with `rt_struct_check_type` and calls a hit directly
  (`lower_erased_receiver_owner_chain` / `finish_erased_receiver_owner_chain`,
  `mir/lower/lowering_expr_method.rs`); a miss takes the original fallback
  (`rt_get`, or the vtable call with trait implementers skipped from the
  chain). The owner result is converted to the fallback's representation.
- **Erased-receiver chain cost:** one `rt_struct_type_id(recv)` read (C-only
  registry, designed-C-only row, owner 2026-12-09), then inline compares.
  **Trap:** a runtime call result has no vreg type unless the backend
  lists it (`build_vreg_types`, LLVM `functions.rs`); an untyped `==` is an
  `rt_native_eq` CALL, which made a 32-owner hit 9x slower.
- **Trap (trait return):** HIR types the erased call with the TRAIT's return
  type, so an owner returning another type must stay OUT of the trait chain
  (it was reinterpreted: `-> text` printed as an integer). It still reaches
  the vtable call (pre-fix crash) until HIR can type such a call `any`.
  Only `get` has the chain on the builtin path; other
  `is_bare_builtin_collection_method` names (`contains`, `find`, ...) on an
  erased class receiver still reach their runtime builtin.
- **Trap (native):** `qualify_native_struct_layouts`
  (`pipeline/native_project/compiler.rs`) renames each `StructInit` owner to
  `{module}__Name`, and the allocation's runtime type id hashes that name.
  A tested id must be qualified the same way (done there now); before, every
  native type test missed, including `match v: case Bag(..)` on an erased
  value.
- **Trap (LLVM):** gate typed allocation on the pre-declared
  `rt_struct_alloc_typed`, not on `rt_struct_check_type` (i8 return, declared
  only at its first call: earlier functions allocated untyped).
- **Limit:** allocation is typed only in a module that contains a type test,
  so an object built in another module still misses the test.
- Tests: `mir/lower/tests/erased_receiver_owner_dispatch.rs`,
  `tests/seed_jit_untyped_assign_class_get.rs`,
  `test/01_unit/bugs/untyped_assign_class_get_spec.spl`.

## Seed JIT: fresh text in call args, accumulator writes, trim/case, `T.m` (todo 1125, 2026-12-10)

- **Borrowed text params:** `compute_text_borrows` (`array_move.rs`) marks a
  free fn's `text` param that every def only reads (`text_local_only_read`)
  or lends bare to another borrowed param (greatest fixpoint). The plain
  `Call` arm (`lowering_expr_call.rs`, `text_arg_drops`) drops each owned
  fresh text argument (unconverted `raw_arg_regs`) right after the call.
- **Trap (shadowing):** `s.len()` is a read only while no user `len` /
  `text.len` exists; a user free `len` can keep `s`
  (`jit_fresh_text_arg_shadow_spec.spl`).
- **Accumulator writes:** `string_overwrite_locals` admits fresh-text calls;
  every write goes through `own_fresh_text_write` (`lowering_stmt.rs`), which
  stores the confirmed register or a private `rt_string_concat(v, "")` copy,
  because the slot is freed on the next write and at the list's end.
- **trim/lower/upper:** runtime returns the shared `""` for an empty
  receiver (never the receiver). The confirmation is skipped when a
  co-compiled `rt_string_*` definition exists (`core_string.spl`'s
  `to_upper` returns an empty receiver itself).
- **Limits:** `substring` (identity fast path returns the receiver),
  `replace` (no MIR emission site), untyped lambda receivers, method/lambda
  call arguments. Design: `seed_jit_array_reclamation.md` section 5c.

## 2026-12-14 — Replaced holder snapshots: nested, class, plain local

Bug `jit_replaced_holder_array_copy_never_freed_2026-12-13`. The fix is
static only, with no refcount and no struct header:

- **Nested:** `Analysis::inline_owned` (`array_move.rs`) collects buffers
  inside inline nested value-struct literals, met across every write. They
  are freed via `OwnedKind::Inline`, which frees fields and never the shell.
  A nested non-primitive read in a holder-creating context adds the root to
  `nested_read_roots`, and that root's nested buffers are kept.
- **Class:** `replaced_snapshots` no longer requires `is_value_struct`. Rule
  (3) of `release_bad` makes a surviving class local the sole reference.
- **Plain local:** `fresh_array_overwrite` admits `h = b` when `b` is in
  `copies`. The `Assign` arm checks that the stored register is that
  `rt_array_copy`, and a hard internal error is raised if it is not.
- **Trap:** a test that pins `b = a` as an alias must not write `b` in place
  afterwards. A later write makes the planner snapshot `a`, and then `b` is
  released (A10 in `array_release_tests.rs`).

## Option local ownership: `None`-init, wide resets, and scope-token checks (todo 1384, 2026-12-15)

- **Seed MIR lowering (`returned_struct_free.rs`):** `is_direct_scalar_none` accepts `Nil`,
  `None`, and `Option.None` variants (`Option.None()` / `Global`). `scalar_option_local_is_private`
  tracks `some_writes` and `none_writes` separately and admits `None`-initialized private scalar
  Option locals only when `require_some_write => some_writes > 0`. `option_releases_ok`
  (`!func.has_suspension && !has_defer`) admits creation-token-guarded `scalar_option_locals`
  even when `has_transient_scope_control` is true, while non-Option struct/array `Let`s stay
  gated on `releases_ok`. Direct `Assign` in
  `lowering_stmt.rs` checks the live creation token (`rt_object_release_ok`) and frees prior
  private boxes on wide/scalar Option resets without freeing rooted/escaped/retired copies.
- **C runtime twin (`runtime_native.c`):** `rt_option_release_local` guards raw-f64-payload
  Option boxes with `core_rc_is_rooted(e)` before unregistering and freeing.
- **Verification:** `cargo test -p simple-runtime --lib object_tests`,
  `cargo test -p simple-compiler --test scope_object_release`, and
  `src/runtime/test/rt_option_release_local_selfcheck.c`.

### Reassigned & `None`-init `Option<Struct>` / `Result<Struct, E>` wrappers (todo 1384 wave 2, 2026-12-15)

- **`returned_struct_free.rs` & `lowering_stmt.rs`:** `wrapped_locals` now admits `None`-initialized `Option<Struct>` locals (`is_direct_scalar_none` with `fresh_writes > 0`) and reassignments (`r = fresh_call(..)` / `r = None`), freeing the prior wrapper + payload after RHS evaluation via creation-token-guarded `emit_struct_release_of_local` and collecting loop exits (`collect_loop_exits`).
- **Mixed inner-field intersection (`wrapped_inner_locals`):** Inner `InnerFree` fields are intersected across all fresh `Some`/`Ok` writes (`intersect_inner`), so mixing a fresh-inner producer with a non-fresh-inner producer safely drops inner frees while still reclaiming the wrapper and outer payload.
- **Native/JIT symbol parity:** `rt_option_release_local` is registered in `elf_utils.rs` and `common_backend.rs` (`runtime_symbol_is_codegen_root`) and marked unstubbable alongside `rt_enum_box_free` / `rt_enum_release_fresh` in `pipeline/native_project/stubs.rs`.

### Conditional `if`/`else` Option/Result init & reassignment + `Cast` tightening (todo 1384 wave 3, 2026-12-15)

- **P2 `Cast` tightening (`returned_struct_free.rs::wrapped_read_exempt`):** `HirExprKind::Cast` is exempted as a scalar read only when `is_primitive_scalar(expr.ty) && chain_local(expr, l).is_some()`, preventing non-primitive field casts (`r.unwrap().inner as i64`) from bypassing escape rejection.
- **Conditional `if`/`else` & tail-block sources (`returned_struct_free.rs`, `lowering_expr_control.rs`, `lowering_stmt.rs`):** `wrapped_expr_sources` and `scalar_option_write_kind` recursively admit `HirExprKind::If { else_branch: Some(..), .. }` and tail-expression `HirExprKind::Block` arms whose every leaf is a fresh wrapped call / scalar `Some` / `None` (with at least one fresh write). `lower_if_expr` and `lower_block_expr` confirm arm provenance (`confirm_wrapped_expr_for_slot`, `confirm_scalar_option_expr_for_slot`) without unboxing coercions before setting `last_fresh_wrapped_{if,block}` / `last_fresh_scalar_option_{if,block}`. Creation-token guards (`rt_object_unscoped` / `rt_object_release_ok`) remain active across all reassignments, branch-local exits, and early returns.

### `match`-expression Option/Result ownership & P2 slot/loop-exit tightenings (todo 1384 wave 4, 2026-12-15)

- **P2 `confirm_scalar_option_expr_for_slot` slot-type parity (`lowering_core.rs`, `lowering_expr_control.rs`, `lowering_stmt.rs`):** `confirm_scalar_option_expr_for_slot` now takes `slot_ty: TypeId` and validates `same_scalar_option_slot_type` (covering `Option<scalar>`, `T?` via `optional_inner`, `TypeId::ANY`, and `TypeId::NIL` polymorphic `None`/bottom arms), while `last_fresh_scalar_option_{if,block,match}` track `(VReg, TypeId)` pairs.
- **P2 `collect_loop_exits` expression traversal (`returned_struct_free.rs`):** `collect_loop_exits` + `collect_loop_exits_expr` now traverse `HirExprKind::Block`, `HirExprKind::UnsafeBlock`, `HirExprKind::If`, and `HirExprKind::LetIn` (`match`) RHS expressions (including `HirStmt::If::condition` and `HirStmt::For::iterable`) without entering nested loop bodies, `Defer`, or deferred closure/async bodies.
- **`match`-expression Option/Result init & reassignment (`returned_struct_free.rs`, `lowering_expr_control.rs`, `lowering_stmt.rs`):** `Expr::Match` lowers to HIR `HirExprKind::LetIn { local_idx, value, body }` (with optional `match_exhausted_panic` `rt_panic` fallthrough). `wrapped_expr_sources` and `scalar_option_write_kind` recurse through `LetIn` and synthetic `is_match_exhausted_panic` bottom leaves, intersecting `wrapped_inner_locals` across all match arms and reassignments. `lower_let_in_expr` and `lower_int_switch` confirm every arm (`allow_none = true`, including `TypeId::NIL` polymorphic `None` and `is_confirmed_panic_bottom_expr`) before setting `last_fresh_wrapped_match` / `last_fresh_scalar_option_match`, preserving RHS-before-release ordering and creation-token guards (`rt_object_unscoped` / `rt_object_release_ok`).

### Direct wrapper construction & qualified `Option`/`Result` ownership (todo 1384 wave 5, 2026-12-15)

- **Qualified callee leaves & `UnsafeBlock` parity (`returned_struct_free.rs`):** `wrapper_ctor` normalizes both bare (`Some`/`Ok`/`Err`) and qualified (`Option.Some`/`Option.some`/`Result.Ok`/`Result.Err`) constructors, while `def_returns_fresh_wrapped` and `compute_fresh_wrapped_array_returns` accept `is_direct_scalar_none` (including `Option.None()`). `wrapped_expr_sources`, `scalar_option_write_kind`, `confirm_wrapped_expr_for_slot`, and `confirm_scalar_option_expr_for_slot` treat `UnsafeBlock` identically to `Block`.
- **Direct wrapper construction in local init, reassignment, `if`/`else`, `match`, and `for` loops (`returned_struct_free.rs`, `lowering_core.rs`, `lowering_expr_control.rs`, `lowering_stmt.rs`):** `wrapped_expr_sources` admits direct `Some`/`Option.Some`/`Ok`/`Result.Ok` over a `fresh_struct_returns` call or a `literal_value_struct` `StructInit` (rejecting borrowed locals/params/globals/classes to avoid double-free), plus `Err`/`Result.Err` (subject to `err_gated || scalar_payload`), and intersects `WrappedInnerSource::Callee` / `WrappedInnerSource::Inline` into `wrapped_inner_locals`.
- **Polymorphic wrapper confirmation & `Assign` `raw_plain_call` fix (`lowering_core.rs`, `lowering_expr_control.rs`, `lowering_stmt.rs`):** `WrappedConfirmProof` tracks concrete vs polymorphic (`Some`/`Ok`/`Err`/`None`/`Panic`) provenance across `If`/`Block`/`LetIn`/`Switch` merges without losing inner `last_plain_call` provenance in `HirStmt::Assign` (`raw_plain_call` unfiltered by `raw_val_reg` vs `value_plain_call`). `confirm_direct_wrapper_payload` checks the emitted `OptionSome`/`ResultOk`/`ResultErr` and underlying `StructInit` or `last_plain_call`, preserving RHS-before-release ordering and creation-token guards (`rt_object_unscoped` / `rt_object_release_ok`).

### Safe `Option`/`Result` read methods & loop-local ownership (todo 1384 wave 6, 2026-12-15)

- **P2 `is_unparameterized_builtin_wrapper`, `Err` gating, & `is_direct_float_some` alignment (`lowering_core.rs`, `lowering_stmt.rs`, `returned_struct_free.rs`):** `is_unparameterized_builtin_wrapper` now checks `HirType::Enum` template/`ANY` payload structure rather than treating concrete non-struct `Option<i64>`/`Result<i64, E>` wrappers identically; `WrappedConfirmProof::PolymorphicResult` / `PolymorphicResultErr` propagate `requires_err_gated` / `scalar_err` across polymorphic merges so `Err(non_scalar)` cannot bypass `err_gated` checks; `is_direct_float_some` accepts `("Option", "Some" | "some")` matching `wrapper_ctor`; `wrapped_value_struct` directly returns `None` when `self.variant_tests_shadowed` is set.
- **Safe non-escaping read methods & `while`/nested-block loop-local ownership (`returned_struct_free.rs`):** `wrapped_read_exempt` and `wrapped_mentions_are_scalar_reads` accept zero-arg `MethodCall` variant tests (`is_some`, `is_none`, `is_ok`, `is_err`). `scalar_option_local_is_private` admits `rt_unwrap_or_self` (`args[0].ty != TypeId::ANY`, `expr.ty != TypeId::CHAR`) for `T?` unwraps / `f64?.unwrap_or`, zero-arg `MethodCall` variant tests (`is_some`, `is_none`) on `T?` (`i64?`/`u64?`), and `MethodCall("unwrap_or", [default])` ONLY when `e.ty == TypeId::ANY` in guaranteed scalar-unboxing sinks (`collect_safe_scalar_unwrap_or_calls`: `Let`/`Assign`/`Return`/tail `Expr`/`Cast`/concrete-numeric `Binary`/`If` & `While` conditions), rejecting suffix-guessed non-`ANY` `unwrap_or` calls, untyped `ANY` escapes, captures, and stashes while preserving creation-token cleanup across `while`/`for`/nested `if` loop locals and `break`/`continue`/`return` exits.

### Safe `??` coalesce, `if val`, & `match` scalar-Option ownership (todo 1384 wave 7, 2026-12-16)

- **Runtime-unboxing & helper-shadowing parity (`lowering_core.rs`, `returned_struct_free.rs`):** `MirLowerer.option_payload_helpers_shadowed` extends `scalar_option_releases` disabling to modules defining bodies for `rt_unwrap_or_self`, `rt_enum_payload`, `rt_enum_id`, `rt_value_as_bool`, `rt_value_as_u64`, or `rt_option_float_bits`. `compute_struct_return_releases` receives `is_tagged_optional` (`ty != TypeId::ANY && self.slot_holds_tagged_optional(ty)`), matching `lower_builtin_call_expr`'s exact unboxing gate on `rt_unwrap_or_self`.
- **Decoded `??`, `if val`, `while val`, & `match` scalar reads (`returned_struct_free.rs`):** `lower_coalesce` emits a 2-statement `HirExprKind::Block` (`Let $coalesce_subject = opt; If(..., rt_unwrap_or_self($coalesce_subject), default)`), and `if val`/`while val`/`match` emit `$if_let_subject`/`$match_subject` `Let`/`LetIn` + `If` chains. `scalar_option_local_is_private` validates these compiler-generated subject scopes (`scalar_subject_matches_block`, `scalar_subject_matches_let_in`, `scalar_subject_matches_stmt_pair`) by counting exact `subj` mentions (`total_subj == consumed + 1`) across safe `VARIANT_TESTS` / nil-payload checks and decoded scalar extractions (`rt_unwrap_or_self` / `rt_enum_payload` / `rt_enum_id` dual-form, excluding `TypeId::ANY` and `TypeId::CHAR`), rejecting untyped `val`/`any?` reads, `else`-arm escapes, lambda captures, bare-identifier bindings, and condition-time mutations while preserving `wrapped_locals` conservative `match`/`if val` boundaries and 200k-iteration bounded RSS.

## Pure-Simple MIR Filter/Reduce, Text Accum, & Scope-Token Free Parity (2026-12-15)

- **Filter/reduce `[f64]` & mixed literals (`_MirLoweringExpr/builtin_method_extras.spl`, `method_calls_literals.spl`, `expr_dispatch.spl`, `switch_operators_calls.spl`):** Contextual float lookup and typed `[f64]` filter/reduce predicates preserve native `f64` slots without redundant loop-body boxing (`array_filter_f64_callback_spec.spl`, `hosted_simple_core_packed_f64`, `hosted_simple_core_scalar_reducer`).
- **Fresh text loop accum & returned-struct wrapper release (`array_move/text_accum_release_v1.spl`, `_MirLowering/returned_struct_free_v1.spl`):** Creation-time ownership tokens guard transient-scope struct/text releases before `mir_lowering_stmts.spl` cleanup.
- **List release asks for the owner token (`returned_struct_free_objects_v1.spl`, `returned_struct_free_arrays_v1.spl`):** the release of a local list, also of a list in a `Result` and of the old list on `xs = <new list>`, goes through `emit_object_release_for_sym_v1` and frees only when `rt_object_release_ok` accepts the token taken at the store. Row: `native_list_release_owner_token_spec.spl`. Checked memory (`SIMPLE_MEM_HARDEN=1`) is not given to a new owner, so run such programs without it as well.
- The parts an owner frees with itself (pushed structs of a `var xs: [S] = []`, the struct in an `Ok`) can have another
  owner token than the owner: `rsf_note_part_of_owner_v1` compares the tokens when a part is stored, and a list with a
  foreign part frees only its buffer, a result nothing. Functions that run only constructors and number
  operators skip the question (`rsf_scope_quiet_v1`; an operator or "{x}" of a user type is a call too); asked at each push it cost 25 % of a loop that only pushes.
- A field access is quiet only for a stored field (a method can be called without parentheses), and nothing is quiet in
  a program with advice (`advice_follows`: advice is woven after the lowering). The token functions are in
  `returned_struct_owner_token_v1.spl`.
- **A for loop frees its copy of a record (`returned_struct_loop_copy_v1.spl`):** `for it in items` copies each record; the body
  frees it at the end of the turn and on each exit when every call that got it is a confirmed lend
  (`param_copy_lend_confirmed`) and the token is current. An exit counts only the lends that stand before it
  (`release_edge_end`). Row: `native_loop_struct_copy_release_spec.spl`.

## Narrow integer results (2026-12-22)

- `narrow_int_result_code` (`20.hir/hir_operators.spl`) is the one rule for which `left op right` is narrow. HIR lowering types the node with it and MIR picks the destination type with it, so the HIR interpreter and native code wrap the same results. Change it there, not in one lane.
- `+ - * **` run at the narrow type. Division, remainder, bit operations and shifts run in 64 bits and are cast afterwards, which also covers MIN / -1 and over-wide shift counts.
- A comparison of different widths widens the narrow side. Casting the wide side down made `5i32 < 4294967296` false.
- LLVM `nsw` is for `i64` only.
- `x = x + y` with a name on the right reaches HIR as `x.__plus_merge__(y)`, and a block tail loses its HIR type. Both need their own handling when a rule depends on a node's type.
- Bug: `selfhosted_signed_narrow_int_no_wrap_2026-12-22`. Spec: `test/01_unit/compiler/mir/narrow_int_same_width_wrap_spec.spl`.
- A store narrows too. The HIR interpreter asks `check_narrow_slot` at each slot (it also raises E1003) and then calls `interp_narrow_init`; a new kind of slot needs both. HIR lowering gives an assignment target its narrow type (`narrow_typed_assign_target`), which is how the interpreter knows the slot of an inferred name.
- `[0 as u8]` and `[0 as u8; n]` are `[u8]` (`binding_narrow_cast_array_type`). A literal that does not fit is E1003 in a declared or inferred slot and as an arithmetic compound operand, stricter than the seed; a bit pattern or shift count is not checked.
- An array or tuple narrows only where it is built: `interp_builds_wide_elements` names the expressions that build one (literal, repeat, comprehension, `map`). A new builder of an array must be added there, or its elements stay wide. A tuple type is a narrow slot when any of its slots is.
- A literal added by `push`/`append`/`insert`/`extend` is checked by `validate_added_element_literals` (HIR lowering, all lanes).
- Bug: `selfhosted_hir_interp_narrow_cast_store_keeps_wide_2026-12-22`. Spec: `test/01_unit/compiler/backend/interpreter_narrow_cast_store_spec.spl`.

### Two generic call results under one operator (2026-12-22)

- A free generic `-> T` result is a tagged word and stays `T`-typed; its consumer decodes it. An operator decodes an erased operand to the type of the plain operand beside it (`decode_erased_binop_operands`).
- Two erased operands have no plain side. `erased_scalar_result_types` holds, per result local, the scalar type the call bound `T` to from its arguments (`remember_erased_scalar_call_result`); both operands are decoded only when both have a record. Unary `-` and `~` read the same record. A `val` binding copies it, a `var` does not.
- A new per-local table needs: the field, `module_lowering.spl` init, the reset in `function_lowering.spl`, both `saved_N` blocks (`expr_dispatch.spl`, `enum_payload_structural_eq_v1.spl`) and `native_trait_thunks.spl`.
- Still open: an operator inside a generic body (`a + b` with `a, b: T`) computes on the boxes.
- Bug: `native_generic_result_pair_arithmetic_on_tagged_words_2026-12-22`. Spec: `test/01_unit/compiler/mir/generic_result_arithmetic_spec.spl`.

### u64 results keep the type (2026-12-22)

- Both native backends and the HIR interpreter read the sign of `>>` from the type of the left operand; LLVM reads `/ %` and ordering from either operand.
- `+ - * / % ** & | ^` of two u64 and `<< >>` of a u64 have MIR type u64 (they were i64, so `(a + b) >> n` was an arithmetic shift). An i64 initializer of a declared u64 binding is cast.
- HIR puts the u64 type on those expressions and on the left operand of a u64 shift; a bare name carries no type in HIR.
- Still open: `/ %` and ordering of two u64 on the HIR interpreter are signed.
- Bug: `selfhosted_u64_shift_right_sign_fills_2026-12-22`. Spec: `test/01_unit/compiler/mir/u64_shift_right_unsigned_spec.spl`.

### Operators on a bare `T` are chosen at run time (2026-12-23)

- In a generic body a `T` value is a tagged word. `+ - * / %`, unary `-` and `< <= > >=` with a bare `T` operand call `rt_any_*` (`lower_erased_dynamic_binop_v1`), as the Rust seed does; the inline operator computed on the boxes (`sum(5, 7)` = 96). A plain int or float beside the `T` is boxed first, and the arithmetic result stays a tagged `T`, so the return does not box it again.
- "Bare `T`" is `local_is_unbound_type_param_word`: HIR type `TypeParam` and no entry in `erased_scalar_result_types`. A generic call result that bound `T` to a scalar keeps the decode path.
- An `if` whose arms are all a bare `T` joins to that `T` (`remember_join_of_type_param_words_v1`). `x += rhs` decodes a tagged `rhs` of known scalar type and combines a bare `T` place at run time.
- Limits: `rt_any_add` adds integers as raw words, so `+` is wrong outside -2^60..2^60; a generic struct's getter returns a raw i64 field that the caller decodes as tagged (`native_generic_struct_getter_int_field_zero_2026-12-23`).
- To run generated IR against the real C runtime in a probe, link a `libsimple_rt.a` with `-Wl,--allow-multiple-definition`; the spec's C entry only stands in for the integer lane.
- Bug: `native_generic_body_operator_on_tagged_words_2026-12-23`. Spec: `test/01_unit/compiler/mir/generic_body_operators_spec.spl`.

### u64 `/ % < <= > >=` (2026-12-23)

- The HIR interpreter reads signedness from the operand expression's type, and a bare name has none. HIR lowering stamps the operands (`int_typed_operand_v1`) when one side is `u64`; `eval_binop_values` then divides unsigned (`interp_u64_div`) and orders by value (`interp_mixed_order`).
- Native code was already unsigned for two `u64` operands. A signed operand against a `u64` is lowered as "signed side negative" joined with the unsigned compare; a single unsigned compare made `-1 < 5u64` false.
- `==` and `!=` follow the same by-value rule. `/` and `%` of a signed value and a `u64` are refused in HIR lowering (`E-HIR-MIXED-SIGN-DIV`): no result is right for a negative value.
- Interpreter cost: test `has_type_` before `interp_hir_expr_unsigned`. Asking for both operands of every integer operator cost 12% on an i64 loop.
- To time the HIR interpreter on a loaded host, compare user CPU seconds over alternated runs, not wall time.
- Bug: `selfhosted_u64_divide_and_order_signed_2026-12-23`. Spec: `test/01_unit/compiler/mir/u64_unsigned_ordering_spec.spl`.

### A bare `T` in generic code (2026-12-23)

- A bare `T` field of a generic **struct** always holds the tagged word: the constructor boxes, a read through a known scalar instance decodes, a write boxes. A generic **class** keeps raw words in fields and methods (`is_class_erased_container_owner_v1`); free generic code over a class field is still wrong (`native_generic_class_field_raw_word_in_generic_code_2026-12-23`).
- `+` on two `T` words calls `rt_tagged_add`, not `rt_any_add`: the C `rt_any_add` adds the words, which is wrong for a heap box and past ±2^60.
- A join of `T` arms (`if`, `match`) must be recorded as a `T` word (`remember_join_of_type_param_words_v1`), or the return boxes it twice.
- `~` on a `T` is an integer operator (decode, complement, box). `**` on a `T` is refused (`E-MIR-GENERIC-POW`).
- A generic result whose call bound `T` to a narrow integer is decoded by that type before a cast (`erased_scalar_result_types`).
- Probe f64, text and struct results with `~/.claude/handover/rel100-bugfix-c21f/bin/irprobe.sh <file> <n>`: it runs `answer(k)` on the HIR interpreter and as LLVM IR linked against the C runtime. The spec harness with a C stand-in runtime covers integers only.

### `~` and `-` keep the operand's type (2026-12-22)

- HIR types `-x` and `~x` with the type of a narrow operand, signed or unsigned, and with `u64` for a `u64`; the interpreter wraps, and native code already lowered at the operand's type. `~0u32` is 4294967295 on both self-hosted lanes.
- The Rust seed differs (-1) and its two lanes disagree with each other on a following shift, so it is not the reference here.
- Bug: `selfhosted_unsigned_bitnot_lanes_disagree_2026-12-22`. Spec: `test/01_unit/compiler/mir/unsigned_bitnot_width_spec.spl`.

### Named nested functions that call themselves (2026-12-22)

- `fn NAME(...)` in statement position is `val NAME = <lambda>` with `Stmt.binds_named_fn`; HIR defines NAME before the body, so the body reads the binding's own symbol. Ask `hir_local_fn_calls_itself(symbol, init)`; do not infer it from names.
- Such a binding never enters `lambda_bindings`: inline expansion would not end. In the lifted body the name is the hidden environment argument, or the code pointer without captures (`self_symbol_id` in `lower_lambda_value_for_type`), and never a capture.
- Specs: `test/01_unit/compiler/mir/nested_fn_self_call_spec.spl` (HIR interpreter, and LLVM IR built with clang and run).

### Top-level statements of a module (2026-12-23)

- A file without `fn main` keeps its statements in a synthetic `main` (zero span). For an imported module `lower_parser_module_unstub(module, false)` turns them into `_expr_` initializers of type Unit, in source order; before that they were lost without an error. A direct `lower_module` call does not do this. An assignment is lowered in a block of its own (`lower_hir_const_decl`) and writes the symbol of the module variable; MIR refuses it for a `val`.
- Order between modules: `hir_module_initializations_in_order` (`20.hir/module_initialization_order.spl`): imports first, depth first, once each, as the Rust seed; a `use` inside a function counts, after the module-level ones; a module that no `use` names binds its variables and runs no statement. It reads `HirModule.initialization_imports`: the module names as import resolution found them. `HirModule.imports` has the module-level lines only; about twenty readers bind or digest them, so a `use` inside a function must not go there. The interpreter uses the order; when nothing else makes progress, a `val` of literals and of numbers, bools and texts in bound `val`s may be bound before an earlier statement (`is_free_of_statements`); any other stays an error. Statements keep their order. Native code still sorts the initializers by symbol name, which can give a wrong value: `native_module_initializers_sorted_by_name_2026-12-23`.
- An imported file that ends with `main()` or `exit(main())` therefore runs on import. Guard such a line on the program arguments, or keep it out of files that others import.
- Specs: `test/01_unit/compiler/backend/imported_module_statements_run_spec.spl`, `test/01_unit/compiler/50.mir/module_statement_initializers_spec.spl`.

### Script bindings have one copy, set at their place (2026-12-23)

A script (a file with a non-declaration top-level statement and no `main`) gets a
synthetic `main` that replays every top-level statement. Its top-level
`val`/`var` are module constants too. Until 2026-12-23 HIR gave each replayed
binding a second symbol, a local of `main`: a function and the statements
changed different copies, and every initializer ran twice.

- HIR (`statements.spl`, `replayed_module_symbol`) binds the replay to the module
  symbol. It matches by name **and** declaration span (`module_const_spans`); the
  symbol's own span is empty. A lambda-valued `val` stays a local.
- MIR (`_MirLowering/script_main_v1.spl`) sorts the replayed bindings of the
  entry module. One that no function and no closure names leaves
  `module.constants` and is a plain local, with the metadata and speed of a
  local. Each other one gets a function `__script_step_<module>_<id>`, called at
  its `Let`, and is left out of the startup initializer.
- A folded constant keeps its compile-time storage and gets no step.
- An imported module keeps the startup initializer. Its own `main` never runs
  (`script_main_never_runs`); its statements are initializers (see above).
- A second assignment to a top-level `val` is refused, as inside a function.

Spec: `test/01_unit/compiler/mir/script_module_var_one_copy_spec.spl` runs the
emitted LLVM IR through clang. Its C stand-ins must define `rt_alloc`, and the
emitted entry is `__simple_main`.

## An element that leaves an array (2026-12-23)

- An array slot holds a tagged word, a `[u8]` slot holds the raw byte. `rt_array_get` gives the slot as it is stored;
  `rt_array_remove` and `rt_array_pop` give a tagged word for every storage. Decode a tagged word where it leaves the array
  (`decode_runtime_value` with the element type, `struct_value_syms` for a record); `mark_runtime_value_local` alone let
  `xs.remove(0)` read as eight times the value (`native_array_remove_returns_tagged_word_2026-12-23`).
- Read a slot for a decode with `emit_array_slot_word_v1`, never with a bare `rt_array_get`: it is right for `[u8]`, and for a
  `list` or `[T]` that holds one at run time (`rt_index_get`). An element of `[T]` keeps its tagged word, it is not decoded.
- A `[char]` slot holds a text handle while the type `char` is a 32-bit code point
  (`native_char_value_is_text_handle_2026-12-23`): decode the element as text.
- An element of a `list` is a tagged word: HIR type `Any` plus `is_runtime_value_local`. `local_is_unbound_type_param_word` is true for
  it, so the operators of a bare `T` serve it. A place with a declared scalar calls `decode_erased_word_v1(local, target)`; a `match`
  key calls `decode_match_word_v1`; arms of a join call `adapt_join_arm_v1`. Never mark a decoded integer as a runtime value while
  its type is `Any`: the next consumer decodes it again (`native_list_element_untagged_twice_2026-12-23`,
  `native_option_of_any_payload_2026-12-23`).
- A new local that copies an old one needs both facts, the HIR type and the runtime-value mark. `copy_local_hir_type_metadata` copies
  the type only; `snapshot_lambda_capture` lost the mark that way. The fixtures `list_copies` and `list_closures` send an element
  through every such place.
- New use of an element: add a function to `test/fixtures/compiler/array_element_reads/list_table.spl` and its line to
  `list_table.txt`. Take the line from the seed with `SIMPLE_EXECUTION_MODE=interpreter`; `simple run` uses the JIT, which is wrong.
- To see ownership in a native harness set `free_returned_structs = true` on the lowering and `SIMPLE_NATIVE_TEXT_RC=3`;
  without the first nothing is ever released.
- Test with a multiple of eight and with a number that is not one: `rt_array_set` untags only words whose low three bits are
  zero, so 100 and 7 stay right by luck. An own native harness must call `prescan_module_struct_names`, or every
  omitted default argument reads 0. Spec: `array_element_native_reads_spec`.

## A new field of `MirLowering` or `MirBuilder` (2026-12-23)

- Add it to `promote_transient_owner` (`_MirLowering/transient_owner.spl`), also when it is a per-function table. `transient_owner_promotes_every_field_spec` checks the list.
- A table keyed by `LocalId` must also be emptied in `reset_function_local_tracking`.

## Elements of a `[T?]` of numbers or bools (2026-12-23)

- A slot holds one of three words: nil (3), the tagged value of a bare element
  (`7` in a literal, `xs.push(7)`), or an option handle (`Some(7)` in a literal,
  an element of type `i64?`). A read must accept all three:
  `optional_slot_value_v1(word, element)`, with `scalar_optional_element_type(arr)`
  to find `element`. Decoding the word as `T` gave 56 for 7.
- Index, `for`, `map`, `filter`, `any`, `all` and `fold`, `enumerate` and
  comprehensions use it, and `first`, `last`, `get`, `pop` and `remove`.
- Never compare slots by word. `contains`, `index_of`, `==` and `!=` go through
  `optional_array_scan_v1`: same presence, and absent or same payload. Storing
  bare words instead does not help: `d.values()` and generic code write handles.
  The runtime still compares by word for a `[T?]` inside a list, struct or enum
  (`native_optional_list_copy_unequal_inside_containers_2026-12-23`).
- 3 is also the nil word. A needle not known to be optional is boxed as a plain value, never
  sent through `ensure_option_handle`; `x.?` of a number asks `rt_is_some`, not `rt_is_present`.
- A kept `x.?` (`kept_exists_int_locals`) as a condition is bit AND payload != 0, in a `bool` parameter the bit.
  A bare `T?` condition still asks only for presence. A copy of a presence word needs its own bit;
  `bind_local` drops the bit of a `var`. A `u64?` handle holds a boxed payload (`rt_value_as_u64` to read).
- A kept integer `x.?` is `T?` with a presence bit. The binder of `if val v = x.?` is the number:
  HIR gives its unknown type `Infer(0, 1)`, and the Let drops the `T?` (`binds_exists_payload_v1`).
  Every reader of a Let type must take level 1 as "no annotation" like level 0: both use variable 0.
- Do not turn elements into handles in the literal: text, `contains`, `==` and
  generic code take the word as the runtime has it, and all of them broke.
- `??` after a slice takes the type of the container; HIR types it as one element.

## Index rules (2026-12-23)

- `xs[-1]` is the last element, for a read and for a write. `remove(i)` and `insert(i, v)` do not count from the end: a negative
  index stops. `insert` at the length appends (`emit_insert_index_check_v1`).
- One text in every lane: "array index out of bounds: index is I but length is N". The C runtime functions ignore a bad index, so
  lowering has to emit the check before the call.

## Tuples are raw aggregates (2026-12-23)

A native tuple has no header: `rt_native_eq`, `rt_array_len` and `rt_contains`
cannot read one. `==` therefore compares member by member
(`lower_tuple_eq_v1`), and a constant member read emits no bounds check. An
optional tuple is an option: test it with `rt_is_some`, then recover the tuple
with `recover_optional_tuple_payload`; its word is not the tuple. The reverse trap: an
optional value (`i64?`, `P?`) can carry the MIR type `(bool, payload)`, so MIR
`Tuple` alone does not prove a tuple; ask the declared type first
(`tuple_eq_arity_v1`). Structs and
tuples in arrays compare per element (`element_equality_v1.spl`) when both sides are
proven to hold that type; an `any` is a tagged word, so without proof the runtime compares.
Tuple and record keys and a bare `T` still compare addresses
(`native_container_struct_tuple_equality_by_address_2026-12-23`).

## Trait values compare by the concrete value (2026-12-24)

A trait object is `(data, table)` and every conversion makes a new one, so never compare its address or give it to
`rt_native_eq`. Table words: copy function, reference flag, methods, cast function, `==` function, type id. New words go
after the methods. `lower_native_trait_eq_v1` compares the type ids, then calls the `==` function of the concrete type:
the same object for a class, equal contents for a struct. `lower_trait_operands_eq_v1` takes a plain class or struct value on
one side. The function is emitted for every converted type, compared or not: an error in it must not stop the build.
Row: `native_trait_list_equality_by_address_2026-12-24`.

## Enum payloads compare by type (2026-12-25)

`rt_native_eq` sees a payload word without a type. `enum_eq_slot_needs_structural_v1` decides whether a payload needs the
typed comparison and `enum_eq_slot_compare_v1` writes it; a new kind of type needs a case in both, else it is compared by
address without an error. Pass `visiting` on: an enum that holds a list of itself never ends otherwise. The function of a
generic enum is named by `enum_eq_instance_key_v1`, not by the key of the render function, which gives `Box<(i64, text)>`
and `Box<(i64, P)>` one name. Row: `native_container_struct_tuple_equality_by_address_2026-12-23`.

## A list literal must not retype a struct field (2026-12-25)

`try_register_local_struct_type` (`20.hir/hir_lowering/statements.spl`) learns field types from every `val x = S(...)` of a
struct. It may type a field `[i64]` from a list literal only when the declared type is not fully known: overwriting a known
one made each element of a `[i64?]` field an `i64`, and `case None` was refused.
Row: `native_match_none_on_optional_field_element_refused_2026-12-24`.

`xs[a..b]` has the type of a list of the same elements when the type of `xs` is known (`expression_core.spl`). Untyped, a text list slice was taken for a
text: `contains`, `index_of` and `len` gave wrong values. A changing method on a slice stores nothing back
(`receiver_is_range_slice`): the slice is a new list. Test: `list_field_literal_element_type_native_spec`.

## An `if` or `match` with an absent arm is a `T?`, made by each arm (2026-12-24)

A bare 3 and nil are the same word, so a join of bare words cannot be repaired after the merge. HIR types the node
(`optional_join_type_v1`, numbers, bool, char) and `lower_block_expected` hands the type to every arm. A `match` on a bool
or tuple is a `Block` around the `if` chain: every place that passes an expected type to `If`/`MatchCase` needs the `Block`
case too, and `hir_block_tail_value` drops the type of a block tail unless it is named there. `x.?` in a bool place is
the presence (`hir_exists_places_v1.spl`); a binder `if val v = b.?` over a `bool?` looks the same in MIR, the node type
bool tells them apart. Row: `dotq_match_arm_value_compiled_reads_true_2026-12-24`.

## A join of unequal arms: refuse, never convert a word (2026-12-25)

An i64 slot can hold a number, an option handle or a tagged word, and `mir_merge_arm_types` sees only MIR types.
`check_float_join_words_v1` looks at the HIR type of each arm: option, `T` and `any` beside a float are refused, a word
without a type is converted and counted (`W-JOIN-UNTYPED-WORD`). Do not refuse "unknown": `d.len()` was such a word.
Beside nil `join_untyped_optional_arms` gives the same warning. The one classifier of arm types is HIR `join_arm_value_type_v1`; add a missing form there, not a second classifier in MIR.
A declared f64 place puts its type on the join node (`hir_float_slot_part_v1`), so MIR sees it as declared.
A builtin that returns an integer needs its type in two places: HIR `builtin_call_int_type_v1`, and MIR
`remember_local_hir_type` on the result, else its 3 is read as nil in an `i64?` place (`val n: i64? = s.len()` gave nil).
Row: `native_undeclared_optional_arm_beside_other_number_is_garbage_2026-12-25`.

## `Some(p)` with a `p: T?` in a `T?` place stores `p` (2026-12-25)

One level: an absent `p` stays absent. `some_of_optional_v1` runs in the slot hook, the wrapper slots and the function tail,
where the type of a local is known only after the statements (`late_slot`). A written `T??`, an untyped binding and the `T?`
of a generic keep both levels. Interim until `[W-SOME-OF-OPTIONAL]` is an error.
Row: `native_some_of_optional_into_optional_slot_is_address_2026-12-25`.

## A `char` slot uses unboxed `i32` / boxed `RT_CHAR` (2026-12-26)

With `SIMPLE_CHAR_LITERAL_LEXER` kept **OFF**, a one-scalar literal `'x'` still parses as `StringLit`, so MIR lowering converts
it at every `char`-typed sink via `mir_single_scalar_code_point` / `lower_expr_for_char_slot_v1` / `coerce_local_to_char_v1`
(`_MirLoweringExpr/expr_dispatch.spl`). Untyped and text-typed literals stay `text`.
- **Unboxed:** `MirTypeKind.Char` (`i32` in LLVM and Cranelift). Unannotated `Let` (`mir_lowering_stmts.spl`) must preserve
  `local_is_char_v1(init_local)` or it widens `Char` to `i64` (printing decimal code points).
- **Boxed:** `RT_CHAR(cp) = (((1<<40) | (cp & 0x1FFFFF)) << 3) | 3` (`TAG_SPECIAL`, never `TAG_INT`). `decode_runtime_value`
  checks `SPECIAL_CHAR_BASE` (bit 43) first, cold-path heap text (`tag == 1 && raw > 0x1FFFFF`) second, and raw unboxed scalars
  (`0..=0x10FFFF`, from `Option<char>` constructors) last — checking only `tag == 3` mis-decodes `'c'` (99) and `'a'` (97).
- **HOFs:** `hof_elem_needs_type_v1` includes `MirTypeKind.Char` so `filter`/`any`/`all` inline callbacks with the `Char` type.
- **Overlap:** `work/rel100-native-list-print-20261225` rewrites `HirTypeKind.Char` to `Str` in
  `render_enum_payload_array_elements_v1`; after this fix `[char?]` stores `RT_CHAR` and must keep `Char`.
- Row: `native_char_value_is_text_handle_2026-12-23` (kept open pending Stage 2/3 rebuild and Cranelift native run).

## A struct store refills the block its own slot made (2026-12-30)

`f = e` and `h.s = e` in a loop: `plan_struct_refill_v1` picks, per body, the slots whose block nothing else can hold;
`emit_store_into_own_block_v1` keeps a hidden word with the block that the last such store made, and writes only into that block.
- One whole read of the slot (`g = f`, a call, a capture, `h.s = f`) takes the slot out of the plan; a field read or `return f` does not.
- Cranelift marks a struct address with tag 1, LLVM does not. A test on tag 0 is always false in the JIT: values are right and memory
  grows. Check memory on both backends, not values only. A boxed option also has tag 1: ask `rt_enum_id`.
- Growth in steps of exactly 256 or 512 MB is the allocation table doubling. Compare allocation and release calls in the IR first.
- A probe that writes `h.s = f` measures the unplanned path for `f`.
- Row: `native_struct_store_leaks_old_block_2026-12-30` (nested structs, per-call blocks and dead-source writes are open).
- A function never stores in place through a `mut` list or dict parameter (2027-01-02): the results of `slice`, `filter`, `+`,
  `map`, `first`, `get` and `values` share the element blocks, and only the caller knows that it holds one. The old block stays
  allocated: row `native_mut_param_element_store_grows_2027-01-02`.
- A borrow summary that counts `p[k]` as safe must look at its parent: `return p[k]` as `S?` hands the block itself to the caller.
- `c.q = x` uses the block of the old struct again, but never the lists and dicts inside it (2027-01-02): a loop, an argument or
  a binding of a caller may still read them. Row `native_field_store_nested_container_grows_2027-01-02`.

### Struct slots of builtin-made tuples (2026-12-31)

- A builtin that builds a tuple from list or dict slots (`zip`, `enumerate`, `items`, `entries`) must pass each slot through
  `tuple_slot_struct_copy_v1`; the raw word is the pointer of the source's struct. Fresh extern tuples need no copy.
- `for_tuple_slot_copy_elidable_v1` skips the copy only when the loop takes the tuple apart first and changes no source.
- Tuple lists are never freed, also not those of a literal, so each stored copy stays allocated.
- Row: `native_zip_enumerate_struct_shared_2026-12-31` (a list as element is still shared).

## A declared array length is not used (2026-12-31)

`[T; n]` and `[T]` are one type from HIR on. The parser and the flat pool know n, HIR drops it: kept, it split `T` in a
generic call with one of each (a wrong f64) and refused `push` on a copy. It can come back when values entering the slot
(arguments, assignments, fields, returned values) are length-checked. `native_declared_array_length_spec`.

## Is a by-value struct parameter only read (2026-12-31)

`rsf_param_is_container_read_only_v1` (`_MirLowering/struct_param_read_only_v1.spl`, moved out of
`returned_struct_free_v1.spl`) decides whether the entry copy of its lists and dictionaries is made. Pushed call results,
recursion and method calls still copy: `struct_param_still_copied_in_common_readers_2026-12-31`. A program with advice
always copies (`advice_follows`), because advice is woven in after lowering.

## When `val m = xs[i]` needs no copy (2027-01-02)

Since #22920 `val m = xs[i]` and `d[k]` copy the record, so that the container can refill and free its records in place.
`rsf_reads_end_before_writes_v1` (`_MirLowering/struct_refill_v2.spl`) skips the copy when every mention of `m` reads a
number and all of them run before anything that may write or release a record. What the last read is followed by does not
matter, so no callee has to be judged. It passes only the node kinds it names. Two traps: a call may sit under a field
(`h.give().g`) or be a field name without parentheses, and a call evaluates its arguments in an order of its own.
Spec: `val_record_read_before_write_spec`.
A call between the binding and the last read is allowed when `rsf_call_leaves_layout_alone_v1` proves that it writes no such
record. That walk sees child nodes only. The default of an omitted field is no child node of the constructor, yet it runs
there: `rsf_construction_runs_no_code_v1` refuses every type with a default that is not a plain literal, and every class.
Spec: `val_record_harmless_call_no_copy_prevention_spec`.
The verdict for imported functions is a second analysis, over the parser tree (`module_surface_rsf_harmless_v1.spl`), with
the same trap. Besides field defaults it must refuse two more kinds of code outside the statements of a function: the
default of an omitted parameter, and `x.name` where `name` is a method. Raise `MODULE_SURFACE_RSF_RULES_V1` with every
change of its rules: the verdicts are cached by source text. `native_units_output` runs such a program without the bodies
of the other modules; `native_modules_output` sees them and cannot show the fault.
Spec: `imported_call_harmless_verdict_prevention_spec`.

## Seed: does a call make the loop copy its list (2026-12-31)

A `for` over a list in a field, and `val m = xs[i]`, must keep the values they started with, so they copy when the body can
write a record or the list. `call_writes.rs` (`src/compiler_rust/compiler/src/mir/lower/`) decides for calls:
`call_leaves_alone` is true only when the callee and everything it calls store into no watched type.
- `known_call_body` gives the body only for a name defined once in the program. `hir_functions_by_name` keeps the LAST
  definition, so a harmless `touch` in one module would answer for a writing `touch` in another.
- Trait calls, function values, externs, generics, `any`, `&mut` parameters and loops with invariants are unknown: copy.
- The copy cannot move from loop entry to the element: the loop reads the list as it was at entry, for all later rounds.
- Types are compared by spelling: the type registry gives one type several ids.
- A body that writes an element itself (`ys[0].g = 1`) still copies, because `ys` may be the list that is walked.

## Nested blocks of a returned optional record (2027-01-02)

- `m6_opt_record_parts_v1` lists the blocks a `Some(S(..))` constructor makes: nested records (`"1:rec"`) and lists of scalars (`"1.0:num"`). Only values written in the constructor count, and only parts that every `Some` leaf makes. A name, call or place may be shared and is not listed. There is no depth cap: the written constructor is the limit.
- The drop pass frees a part only if `m6_opt_parts_kept_v1` finds nothing but reads of it. Any other use keeps it and everything inside it.
- A store, a list push and a return copy at once, so a program that stores `x.v` directly does not test that rule. Bind first (`val v = f().unwrap().v`), make other calls, then store or return `v`.
- A record with a listed list goes to the drop pass, not to the let lane (`m6_opt_result_owns_list_v1`).
- Not freed: texts, lists of texts or records, lists of a plain `-> S` result, and any part when the optional is an argument (direct or bound first), a statement, the left side of `??`, or bound and then matched (row `native_returned_record_texts_and_lists_grow_2027-01-02`).
