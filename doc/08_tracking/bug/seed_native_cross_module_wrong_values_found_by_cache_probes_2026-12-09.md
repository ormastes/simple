# Rust seed native-build: cross-module wrong values found by the object-cache probes

- **Date:** 2026-12-09
- **Severity:** high (silently wrong values on a COLD build; not a cache bug)
- **Status:** open (rows 2, 3, 6); rows 1 and 4 fixed and row 5 moved, see below
- **Found by:** the warm-vs-cold probes for the native object-cache slice holes
  (Fable review of #15607; fix branch `work/native-cache-slice-holes-20261209`).
- **Component:** Rust seed HIR lowering / codegen for cross-module calls
  (`src/compiler_rust/compiler/src/hir/lower/`, `codegen/`).

## What these are

Each probe builds a 3-module archive (`prov`, `cons`, `other`) with the
cranelift backend, links it against the core-C runtime, and prints
`cons__consume()`. The values below are from COLD builds in fresh caches, so
the object cache plays no part. Harness: `assert_warm_rebuild_matches_cold`
in `src/compiler_rust/compiler/src/pipeline/native_project/object_cache_slice_tests.rs`.

| # | prov | cons | expected | cold build prints |
|---|------|------|----------|-------------------|
| 1 | `impl Pt: static fn mk(k: f64) -> i64: return (k * 2.0) as i64` | `Pt.mk(3)` | 6 | 0 (the `i64` form prints 6) |
| 2 | `type Num = i64` and `fn provide2(k: Num) -> i64: return (k as i64) * 2` | `provide2(3)` | 6 | 48 (with `type Num = f64`: 0) |
| 3 | `struct Pt: x: i64, y: i64 = 5`, facade `use prov.{Pt as P}; export P` | `P(x: 1).y` | 5 | 3 (the nil tag) |
| 4 | `trait Coder: fn code(self) -> i64: return 7` (default method), `impl Coder for Pt` | `p.code() as i64` | 7 | 3 |
| 5 | `enum Mode: A = 1, B = 2` | `Mode.B as i64` | 2 | a pointer-sized value that differs per build -- NOT cross-module (one module too); moved to `seed_native_enum_as_int_cast_wrong_value_2026-12-09.md` |
| 6 | `fn compute() -> i64: return 11`, `val B = compute()`, `struct Pt: x: i64, y: i64 = B` | `Pt(x: 1).y` | 11 | 0 (same with 16) |

Case 3 is the open half of
`native_struct_field_default_dropped_on_reexport_2026-10-25.md`: a type reached
through an ALIAS gets no `register_struct`, and the global-layout fallback is
keyed by the declared name, so the alias spelling finds no defaults.

## Fixed on the same branch (for reference, not open)

`y: i64 = B` with `val B = 11` in the declaring module, built as `Pt(x: 1)` in
another module, printed 1. The constructing module lowered the default `B` in
its own scope, where it is an untyped global, and the raw word went through a
tagged-value decode (cold sweep: 8 -> 1, 11 -> 1, 16 -> 2, while 0-3, 12, 13
and 100 survived). The same module and a fully local struct printed the right
value. The import loader now resolves a bare literal `val`/`const` field
default of the declaring file to its literal
(`resolve_imported_field_defaults`, the rule imported free-function defaults
already follow). A default naming a NON-literal global still lowers in the
constructing scope and is wrong: row 6.

## Fixed on `work/seed-xmod-values-20261209`

Pinned by `src/compiler_rust/compiler/src/pipeline/native_project/cross_module_value_tests.rs`
(each case built cold, single-module and split):

- **Row 4, inherited trait default called from another module (3 -> 7).**
  The caller's MIR was already right (`MethodCallStatic Pt.code`, typed
  `i64`, identical in both forms); the call bound no definition. The impl's
  module lowers every non-overridden default as `Type.method`, but the
  project import map (`imports.rs`) recorded only the impl's OWN methods, so
  nothing mapped `Pt.code` to `prov__Pt.code`.
  **Rule (by identity, one decision):** `inherit_trait_defaults` resolves
  each impl's target type to its DECLARING module -- the impl's module when
  it declares the type, else the single module its `use` rows import the
  type from (`declaring_module_of_type`) -- and collects that type's own
  methods from its body and from every `impl` block (inherent or trait, in
  any module) that resolves to the same (module, type). A default becomes
  the row `Type.method -> <impl module>__Type.method` only when that type
  has no own method of the name; this covers `impl Trait for Type`, a struct
  trait header (`struct Pt(Coder):`) and `class ... with Trait`. The rows'
  symbols go to every module's lowerer (`ModuleImports.inherited_default_symbols`),
  and the HIR import loader registers a default's signature only for a
  `Type.method` the importing module binds to one of them -- it no longer
  decides "own" itself. Signature rows never overwrite an own method's.
  Without the signature a default returning `f64` was read as raw bits.
  **Fail closed:** an impl target that does not resolve to exactly one
  declaring module (an aliased type import, two candidate modules), a trait
  name declared more than once, a consumer that does not import the type by
  name, or a lane with no binder table (outside a native project) inherits
  nothing -- the pre-fix behaviour.
  Pinned by `inherited_f64_trait_default_called_cross_module_in_all_three_forms`
  (15), `own_method_named_like_a_trait_default_wins_across_modules`
  (5, 5, 14), `same_named_type_in_another_module_keeps_its_own_trait_default`
  (7, 7, 11), `trait_impl_in_a_third_module_keeps_the_declaring_modules_own_method`
  (50 and 5, with and without a second `Pt`) and
  `inherited_trait_default_signature_edit_recompiles_the_caller`. Each
  heuristic before this rule (own names of one impl block; any `Pt.code` in
  the project; the impl's module plus a unique declaring module) failed a
  Fable probe with a new wrong value.
  **Known limit:** a trait name declared more than once in the build's
  source set is skipped (no unique default set), so such a call still binds
  nothing across modules (34 of 307 trait names in `src/` are duplicated).
  `trait RenderBackend` is declared in `src/lib/gc_async_mut/gpu/engine2d/backend.spl`,
  `src/lib/common/ui/backend.spl` and `src/lib/nogc_async_mut/gpu/engine2d/backend.spl`;
  the two concrete hits (`backend_cuda_vulkan.spl:530`, `engine.spl:6610`)
  are fixed only in a build whose source set holds the gc declaration alone.
  No file under `gc_async_mut/gpu/engine2d/` imports the other two directly;
  the transitive closure was not computed.
  **Known limit, duplicate TYPE names:** two same-named types used in one
  consumer (`q.code() * 1000 + p.code()` over an `a.Pt` and a `b.Pt`) give
  100100 or 3 on base and here -- the consumer's bare `Pt.code` key cannot
  tell them apart.
  Likewise an unrelated `a.Pt` with its own `code`, a `b.Pt` whose trait
  impl lives in `c`, and a consumer that imports `b` but not `c`: 100 on
  base and here (the bare key binds a's method).
- **Row 1, int argument to an imported static `f64` parameter (0 -> 6).** A
  cross-module `Pt.mk(3)` lowers to `Call(Global("prov__Pt_dot_mk"))`
  (qualified-import path in `hir/lower/expr/mod.rs`), but the imported
  parameter row is keyed `Pt.mk`, so MIR's argument coercion found no slot
  types and passed the raw int word. The row is now carried to the mangled
  symbol.
- **Field defaults (from the same probe sweep):** `val B = 2` into
  `y: f64 = B` printed 0 in ONE module (the int word stored as f64 bits); it
  now widens. `val B = 1.5` into `y: i64 = B` (raw f64 bits across modules,
  0 locally) and `var B = 11` as a default (1 across modules, 11 locally) are
  now compile errors where the struct is declared -- float -> int is a type
  error (owner decision 2026-11-24) and a `var` is not a call-site constant,
  as for parameter defaults.

## Still open, found while fixing row 1

`val n = 3` then `Pt.mk(n)` into `static fn mk(k: f64)` prints 0 in ONE
module as well as across modules: MIR argument coercion converts only an int
LITERAL into a float slot (`float_slot_from_int_literal`); an int-typed value
is passed as its raw word. Not cross-module; needs an int -> float `Cast` for
a known int-typed argument (owner decision 2026-11-13 allows the widening).

The self-hosted compiler rejects the cross-module literal form instead:
`src/compiler/70.backend/backend/cranelift_codegen_adapter.spl` (~2818)
returns "arg N is i64 but the callee declares f64" for an int literal MIR
coerced into an imported callee's float slot ("no implicit coercion" across
modules), which conflicts with the 2026-11-13 decision. Not changed here
(code reading only; no self-hosted binary was available to verify).

Also open (Fable probes, 2026-12-09; cold build, value printed):

- Row 1, alias form: `use prov.{Pt as Q}` then `Q.mk(3)` gives 0.
- Expression argument: `Pt.mk(1 + 2)` gives 0 (only a literal is converted).
- Untyped `val B = 2.0` as the default of an `f64` field gives 0.
- `y: i64 = B + 1.0` is not rejected (only a bare float literal or a bare
  float global is checked).
- A `var` inside a default expression (`y: i64 = B + 1` with `var B`) is not
  rejected (only a bare `var` name is checked).
- `class Pt with Coder` plus a separate `impl Pt: fn code(self) -> f64`:
  one module gives 14 (the trait default wins over the own method), split
  gives 0.
- `class Pt with Namer, Coder` with an `f64` default from the SECOND trait
  gives 0 across modules; `struct Pt(Namer, Coder)` fails to build.

## Next step

Reduce each row to a single-module vs cross-module pair, then compare the
caller's lowered HIR/MIR between the two.
