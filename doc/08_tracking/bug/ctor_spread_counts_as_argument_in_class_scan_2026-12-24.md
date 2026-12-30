# The scan of constructors counts a ..base spread as a positional argument

**Status:** VERIFICATION PENDING (P2), repaired in source; a Phase 3 compiler has to confirm it. Found in the review of #20484.

The scan before lowering (`prescan_expr_for_struct_types`, `src/compiler/50.mir/_MirLowering/module_lowering.spl`) records which
class each record field holds. It kept a `..base` spread in its list of positional arguments; the literal lowering takes it out.

| Constructor of `Eng(w, metal, font)` | Recorded for `metal` | Recorded for `font` |
| --- | --- | --- |
| `Eng(..e, 3, Metal(..))` | nothing | `Metal` |
| `Eng(3, ..e, Metal(..))` | nothing | `Metal` |
| `Eng(3, Metal(..), ..e)` | `Metal` | right |

Repair: a `..base` argument takes no field (`constructor_argument_fields_v1`).

## Effect

**No wrong value was found.** The scan stores its names under the bare name of the record, the lowering under the name with the
module. As a test, the scan was changed to record the wrong class `Ink` for every field that holds a record. Programs with spreads
first and last, positional and named arguments behind them, optional fields, two levels of optional records and generic records
(`test/fixtures/compiler/constructor_spread_classes/`) still printed the right values. A record without a module name, where both
names are the same, was not tested.

Tests: `ctor_omitted_field_class_prescan_spec` (red before the repair) and `ctor_spread_class_native_spec` (green before and after:
it guards the values, it does not prove the fault) in `test/01_unit/compiler/mir/`.
