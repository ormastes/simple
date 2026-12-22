# Native: an f64 field read through an unannotated `[struct]` variable of another module is wrong

- Status: OPEN
- Severity: P2 (silent wrong value; no use found in the renderer or window manager)
- Observed: 2026-12-22 on rc.71 `simple.exe native-build` (llvm, x86_64-pc-windows-gnu, entry closure), sha256 3cc67ee38ab1fdf46576b671f47ae6fa429f18d30dd8dc2dacc66ff4490b183f
- Current source (aa74604c293d5): the same gap by reading; not run

## Repro

```
# pts_owner.spl
pub struct Pt:
    x: i32
    y: f64

pub var plain_pts = [Pt(x: 3, y: 1.5), Pt(x: 5, y: 2.5)]

# pts_entry.spl
use pts_owner.{Pt, plain_pts}

fn read(i: i64) -> f64:
    plain_pts[i].y
```

`read(1)` must be 2.5; rc.71 gives 5.0. Nothing is reported.

## Measured on rc.71, element 1 (y = 2.5)

| Read | Result |
|---|---|
| importing module: `plain_pts[i].y` | 5.0, wrong |
| importing module: `plain_pts[i].y + 1.0`, or `val p = plain_pts[i]` and `p.y + 1.0` | 6.0 for 3.5, wrong |
| importing module: sum of `p.y` in `for p in plain_pts` | 8.0 for 4.0, wrong |
| importing module: `plain_pts[i].x + 1`, `plain_pts[i].y > 2.0`, the element as an argument of type `Pt` | right |
| importing module: `val p: Pt = plain_pts[i]`, `val a: [Pt] = plain_pts` | right |
| importing module, variable written `pub var pts: [Pt] = ...` | right in every form |
| owning module: the same reads, sum and local as above | right |
| a local `[Pt(..), ..]` without a type | right |

The comparison may be right by chance: 5.0 and 2.5 are both above 2.0.

Annotated and scalar imported variables were right in 736 rows of a wider probe,
also through `export use`, a facade, and without an import line.

## Cause (by reading, not proven)

`try_lower_global_read` (`src/compiler/50.mir/_MirLoweringExpr/expr_dispatch.spl`) gives the
loaded array its element type and struct name only from the symbol's written type,
`global_symbol.type_`. For an imported variable without one,
`src/compiler/20.hir/hir_lowering/_Items/module_import_registration.spl` stores the type with
`record_imported_const_inferred_type`, and this read never looks there. The element is
then a nameless word, and its f64 field is decoded wrongly.

Fix direction: use the recorded inferred type when the symbol has no written type, or
report the unannotated variable at its `pub` declaration.

## Workaround

Write the type: `pub var pts: [Pt] = [...]`. In the reader, `val p: Pt = pts[i]`.
A text scan on 2026-12-22 found that no unannotated array or struct variable is used from another
module in the 427 files of the renderer closure or the 992 files of the window manager closure.

## Test

`test/01_unit/compiler/codegen/native_unannotated_struct_array_var_spec.spl` with the
fixture `test/fixtures/compiler/unannotated_struct_array_var/`. On rc.71 the fixture program
prints `imp-read=5.0`, `imp-sum=6.0`, `imp-local=6.0` and `imp-loop=8.0`, so the spec must
fail there; the other nine lines are as expected. The spec itself was not run.
