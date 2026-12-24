# The scan of constructors records one instance's class for a field of a bare type parameter

**Status:** VERIFICATION PENDING (P2), repaired in source; a Phase 3 compiler has to confirm it. Found in the review of #20484.

The scan before lowering (`prescan_expr_for_struct_types`, `src/compiler/50.mir/_MirLowering/module_lowering.spl`) recorded `Font`
for `v: T` after `Box(v: Font(..))`, although every instance of `Box` shares the table. The literal lowering leaves the class of a
bare `T` field empty, but its merge keeps an earlier name, so the name from the scan stayed.

Repair: the scan applies the same rule, `hir_type_is_bare_type_param` on the declared type.

## Effect

**No wrong value was found.** The scan stores its names under the bare name of the record, the lowering under the name with the
module. As a test, the scan was changed to record the wrong class `Ink` for every field that holds a record. Programs with spreads
first and last, positional and named arguments behind them, optional fields, two levels of optional records and generic records
(`test/fixtures/compiler/constructor_spread_classes/`) still printed the right values. A record without a module name, where both
names are the same, was not tested.

Tests: `ctor_omitted_field_class_prescan_spec` (red before the repair) and `ctor_spread_class_native_spec` (green before and after:
it guards the values, it does not prove the fault) in `test/01_unit/compiler/mir/`.
