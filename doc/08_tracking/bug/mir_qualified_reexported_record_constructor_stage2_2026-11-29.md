# Stage 2 native lowering of a record constructor through a module alias

**Status** Fixed in source 2026-11-30 (`work/p3-selfhost-compiler-bugs-20261130`).
Verified on the Rust seed interpreter only (diagnostic tier): HIR + MIR
lowering shape. Not yet verified on a rebuilt Stage 2 / Phase 3 native
compiler, and seed-interpreter evidence cannot prove native codegen.

The admitted ARM64 Stage 2 compiler fails to lower a qualified constructor
through the Tile module alias. The Tile module imports the record and includes
it in its export list. The same alias resolves the Tile module’s ordinary
exported functions.

```simple
use std.gc_async_mut.gpu.tile as gpu

fn region():
    gpu.ProcessingTileOutputRegion(row: 0, col: 0, rows: 1, cols: 1)
```

The retained LLVM entry-closure run rejected the constructor at MIR lowering
with `undefined variable gpu` and `unresolved method call 'ProcessingTileOutputRegion'`.
Diagnostics are in `/tmp/simple-tile-configured-source-proof.Xa6h2q/build.log`
for the exact source commit `87730514786`. The source imports the nominal
constructor from `std.common.processing.tile_ir` while keeping the module
alias for ordinary GEMM calls.

Compare this form with a module that uses an explicit `export use` for the
nominal. A regression should assert that a supported qualified constructor
resolves to the same nominal as the direct import in interpreted and native
execution.

## Root cause and fix (2026-11-30)

The defect is not specific to records or to constructors. `use pkg.mod as a`
registered only the target's **own** declarations under `a.<name>`
(`module_import_resolution.spl`, the complete-module-alias branch walks
`callable_names`, `composite_names`, ...). A member the target re-exports
(listed in `export`, or `export use`) was never registered, and the
module-qualified lookup `field_module_callable(<alias module>, name)` is keyed
by the **defining** module, so it missed too. Measured on the seed interpreter:
`a.Own(...)` and `a.own_fn()` lowered; `a.Reexported(...)` and
`a.reexported_fn()` both failed with `undefined variable a` /
`unresolved method call`, for the list export and for `export use`.

Fix, in `20.hir`:
- the alias branch also registers the target's named export routes as
  `<alias>.<local>` (same route rule as the glob walk; glob re-exports are not
  expanded, and the bare name is never bound);
- `module_member_callable_v1` (`_Expressions/expression_support.spl`) resolves
  `<alias>.<name>` for a `SymbolKind.Module` receiver when the own-member
  lookup misses. An imported value is never routed through re-exports.

Spec: `test/01_unit/compiler/mir/module_alias_reexported_member_spec.spl`
(Rust seed interpreter, diagnostic): 3 of 6 failed before the fix; 8 of 8 pass
after (two member-read examples were added with the fix). It asserts the aliased constructor binds the same defining module and
lowers to the same MIR shape (one aggregate, no call) as the direct import.
Negative cases: the bare name stays unbound in the importer, and a name the
module imports but does not export is still refused through the alias.

Member reads without a call (`a.CONST`, `val f = a.fn_name`) take the same
route: a re-exported constant lowers exactly as the module's own constant. A
function value read through an alias is not lowered today for the module's own
function either ("undefined variable"); the re-exported one behaves the same.

**Native verification pending.** The re-export route is gated on `SymbolKind.Module`
(`expression_support.spl`, `module_member_callable_v1`), so `Enum.Variant` and
`Type.member` are not rewritten. Older comments beside it record that this
comparison once failed to match on the seed. It matches on today's seed; on a
native compiler it is unverified. If it does not match, the route is a no-op
and the call is refused as before.

Cost: the extra registration runs once per whole-module alias import. `src`
has 456 such imports in 65 of 20,371 files.

Not covered: a member reachable only through a **glob** re-export of the
aliased module, and interpreted or native execution of the result.
