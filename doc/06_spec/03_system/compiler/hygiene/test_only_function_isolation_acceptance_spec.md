# Test-Only Function Isolation Acceptance Specification

> Exercises production-surface hygiene for `test_only_functions_family_census_2026-08-04` (batch 1): confirms the test-only universe fixture lives under `test/helpers` and is absent from `src/compiler` and `src/compiler/source_inventory.lock`, runs the production `generic_subst_model` against the relocated helper, and verifies dead HIR lowering wrappers are absent while live production siblings and spec anchors remain intact.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 4 | 4 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Test-Only Function Isolation Acceptance Specification

Production compiler modules must not ship functions whose only callers are
tests. Census batch 1 removes dead wrappers with zero production callers and
isolates the bounded generic substitution universe fixture out of `src/compiler`
into `test/helpers`, while preserving all production siblings and model checks.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Requirements | `test_only_functions_family_census_2026-08-04` |
| Tracking | `doc/08_tracking/bug/test_only_functions_family_census_2026-08-04.md` |
| Source | `test/03_system/compiler/hygiene/test_only_function_isolation_acceptance_spec.spl` |
| Updated | 2026-12-13 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

Exercises production-surface hygiene for `test_only_functions_family_census_2026-08-04`
(batch 1): confirms the test-only universe fixture lives under `test/helpers`
and is absent from `src/compiler` and `src/compiler/source_inventory.lock`,
runs the production `generic_subst_model` against the relocated helper, and
verifies dead HIR lowering wrappers are absent while live production siblings
and spec anchors remain intact.

## Examples

```simple
val closed = mu_closed_range()
expect(closed.len()).to_equal(8)
```

**Requirements:** `test_only_functions_family_census_2026-08-04`

## Scenarios

### Test-only function isolation in compiler production modules

#### keeps the test-only substitution universe out of the production tree

- Look for the universe module in the compiler source tree
   - Expected: `rt_file_exists("src/compiler/30.types/generic_subst/generic_subst_universe.spl")` is false
- Find it as a test helper instead
   - Expected: `rt_file_exists("test/helpers/generic_subst_universe.spl")` is true
- Confirm the compiler source inventory no longer lists it
   - Expected: `inventory` contains `30.types/generic_subst/generic_subst_model.spl`
   - Expected: `inventory.contains("generic_subst_universe")` is false

<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Look for the universe module in the compiler source tree")
expect(rt_file_exists("src/compiler/30.types/generic_subst/generic_subst_universe.spl")).to_equal(false)
step("Find it as a test helper instead")
expect(rt_file_exists("test/helpers/generic_subst_universe.spl")).to_equal(true)
step("Confirm the compiler source inventory no longer lists it")
val inventory = production_source("src/compiler/source_inventory.lock")
expect(inventory).to_contain("30.types/generic_subst/generic_subst_model.spl")
expect(inventory.contains("generic_subst_universe")).to_equal(false)
```

</details>

#### drives the production substitution model from the moved test helper

- Build the closed range from the helper
   - Expected: `closed.len()` equals `8`
- Ask the production model whether each member is closed
   - Expected: `closed_count` equals `8`
- Confirm the full universe still contains open types
   - Expected: `open_count` equals `218`

<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Build the closed range from the helper")
val closed = mu_closed_range()
expect(closed.len()).to_equal(8)  # oracle: 8 closed types in the universe header
step("Ask the production model whether each member is closed")
var closed_count = 0
for t in closed:
    if mt_is_closed(t):
        closed_count = closed_count + 1
expect(closed_count).to_equal(8)  # oracle: every closed-range member has no type variable
step("Confirm the full universe still contains open types")
var open_count = 0
for t in mu_types():
    if not mt_is_closed(t):
        open_count = open_count + 1
expect(open_count).to_equal(218)  # oracle: 365 universe types - 147 closed types
```

</details>

#### removes dead HIR wrappers without touching their production siblings

- Read the HIR expression support module
   - Expected: `expr.contains("me field_type_for_owner(")` is false
   - Expected: `expr.contains("fn _hir_named_type_symbol(")` is false
   - Expected: `expr` contains `me field_type_for_owner_raw(`
- Read the HIR lowering helpers module
   - Expected: `helpers.contains("fn bootstrap_hir_symbol_known_name(")` is false
   - Expected: `helpers` contains `fn bootstrap_hir_symbol_for_name(`

<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Read the HIR expression support module")
val expr = production_source("src/compiler/20.hir/hir_lowering/_Expressions/expression_support.spl")
expect(expr.contains("me field_type_for_owner(")).to_equal(false)
expect(expr.contains("fn _hir_named_type_symbol(")).to_equal(false)
expect(expr).to_contain("me field_type_for_owner_raw(")
step("Read the HIR lowering helpers module")
val helpers = production_source("src/compiler/20.hir/hir_lowering/_Items/lowering_helpers.spl")
expect(helpers.contains("fn bootstrap_hir_symbol_known_name(")).to_equal(false)
expect(helpers).to_contain("fn bootstrap_hir_symbol_for_name(")
```

</details>

#### re-points downstream specs to the test helper and live production anchors

- Check the generic substitution model specs import the moved test helper
   - Expected: `flow_spec` contains `use test.helpers.generic_subst_universe.*`
   - Expected: `laws_spec` contains `use test.helpers.generic_subst_universe.*`
   - Expected: `lean_spec` contains `use test.helpers.generic_subst_universe.*`
- Check the tuple field element read spec anchors on the live raw helper
   - Expected: `tuple_spec` contains `me field_type_for_owner_raw(`
   - Expected: `tuple_spec.contains("me field_type_for_owner(")` is false

<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Check the generic substitution model specs import the moved test helper")
val flow_spec = production_source("test/01_unit/compiler/30.types/generic_subst/generic_subst_model_flow_spec.spl")
val laws_spec = production_source("test/01_unit/compiler/30.types/generic_subst/generic_subst_model_laws_spec.spl")
val lean_spec = production_source("test/01_unit/compiler/30.types/generic_subst/generic_subst_model_lean_correspondence_spec.spl")
expect(flow_spec).to_contain("use test.helpers.generic_subst_universe.*")
expect(laws_spec).to_contain("use test.helpers.generic_subst_universe.*")
expect(lean_spec).to_contain("use test.helpers.generic_subst_universe.*")
step("Check the tuple field element read spec anchors on the live raw helper")
val tuple_spec = production_source("test/01_unit/compiler/20.hir/tuple_field_element_type_read_spec.spl")
expect(tuple_spec).to_contain("me field_type_for_owner_raw(")
expect(tuple_spec.contains("me field_type_for_owner(")).to_equal(false)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 4 |
| Active scenarios | 4 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |

## Related Documentation

- **Requirements:** `test_only_functions_family_census_2026-08-04`
- **Tracking:** `doc/08_tracking/bug/test_only_functions_family_census_2026-08-04.md`

</details>
