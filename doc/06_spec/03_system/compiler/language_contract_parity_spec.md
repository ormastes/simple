# Executable Language Contract & Cross-Engine Semantic Parity

> Freezes independent expected-result language contract scenarios for Gate 2 of Simple 1.0 production readiness: 1. Struct value assignment, nested aggregates, and list/dict extraction semantics. 2. Dictionary deterministic insertion order across overwrite, removal, reinsert, and growth past resize thresholds. 3. Numbers (signed division), empty ranges, and non-ASCII UTF-8 text operations. 4. Builtin `Option` (`Some`/`None`) vs. user-defined enum matching & generics. 5. Presence of all five non-placeholder MIR type-lowering expansion specs.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 4 | 4 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Executable Language Contract & Cross-Engine Semantic Parity

Freezes independent expected-result language contract scenarios for Gate 2 of Simple 1.0 production readiness: 1. Struct value assignment, nested aggregates, and list/dict extraction semantics. 2. Dictionary deterministic insertion order across overwrite, removal, reinsert, and growth past resize thresholds. 3. Numbers (signed division), empty ranges, and non-ASCII UTF-8 text operations. 4. Builtin `Option` (`Some`/`None`) vs. user-defined enum matching & generics. 5. Presence of all five non-placeholder MIR type-lowering expansion specs.

## At a Glance

| Field | Value |
|-------|-------|
| Feature IDs | #PROD-004 |
| Category | Compiler & Language Semantics |
| Status | Active |
| Requirements | doc/02_requirements/feature/simple_1_0_production_readiness.md |
| Plan | doc/03_plan/release/1.0.0/simple_1_0_production_readiness_2026-12-06.md |
| Design | doc/05_design/simple_1_0_production_readiness_design.md |
| Research | N/A |
| Source | `test/03_system/compiler/language_contract_parity_spec.spl` |
| Updated | 2026-12-06 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview
Freezes independent expected-result language contract scenarios for Gate 2 of
Simple 1.0 production readiness:
1. Struct value assignment, nested aggregates, and list/dict extraction semantics.
2. Dictionary deterministic insertion order across overwrite, removal, reinsert,
   and growth past resize thresholds.
3. Numbers (signed division), empty ranges, and non-ASCII UTF-8 text operations.
4. Builtin `Option` (`Some`/`None`) vs. user-defined enum matching & generics.
5. Presence of all five non-placeholder MIR type-lowering expansion specs.

## Syntax
```simple
struct Point:
    x: i64
    y: i64
```

## Operator workflow
```bash
bin/simple test test/03_system/compiler/language_contract_parity_spec.spl
```

## Compatibility and limitations
Run this same spec across each claimed execution mode (interpreter, JIT, native)
with fallback disabled so any cross-engine divergence fails loudly.

## Scenarios

### Executable Simple 1.0 language contract

#### values, structs, and aggregate extraction

#### preserves independent struct copies on assignment and nested extraction

- Construct a struct, copy it, and mutate the copy
   - Expected: orig.x equals `10`
   - Expected: copy.x equals `99`
   - Expected: _sum_point(orig) equals `30`
- Extract a struct from a list and nested struct without corrupting the original
   - Expected: boxes[0].point.y equals `4`
   - Expected: extracted.y equals `40`


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Construct a struct, copy it, and mutate the copy")
val orig = ContractPoint(x: 10, y: 20)
var copy = orig
copy.x = 99
expect(orig.x).to_equal(10)
expect(copy.x).to_equal(99)
expect(_sum_point(orig)).to_equal(30)

step("Extract a struct from a list and nested struct without corrupting the original")
val boxes = [ContractBox(label: "a", point: ContractPoint(x: 3, y: 4))]
var extracted = boxes[0].point
extracted.y = 40
expect(boxes[0].point.y).to_equal(4)
expect(extracted.y).to_equal(40)
```

</details>

#### dictionary insertion order across overwrite, removal, and resize

#### maintains deterministic insertion order on overwrite, remove, reinsert, and resize

- Insert 24 entries past initial resize threshold
   - Expected: d.len() equals `24`
- Overwrite an existing key in place without changing its position
   - Expected: d["k2"] equals `200`
   - Expected: keys_after_overwrite[2] equals `k2`
- Remove a middle key and reinsert it at the end
   - Expected: keys_after_reinsert[0] equals `k0`
   - Expected: keys_after_reinsert[1] equals `k2`
   - Expected: keys_after_reinsert[keys_after_reinsert.len() - 1] equals `k1`


<details>
<summary>Executable SSpec</summary>

Runnable source: 21 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Insert 24 entries past initial resize threshold")
var d: Dict<text, i64> = {}
var i = 0
while i < 24:
    d["k{i}"] = i
    i = i + 1
expect(d.len()).to_equal(24)

step("Overwrite an existing key in place without changing its position")
d["k2"] = 200
expect(d["k2"]).to_equal(200)
val keys_after_overwrite = d.keys()
expect(keys_after_overwrite[2]).to_equal("k2")

step("Remove a middle key and reinsert it at the end")
d.remove("k1")
d["k1"] = 101
val keys_after_reinsert = d.keys()
expect(keys_after_reinsert[0]).to_equal("k0")
expect(keys_after_reinsert[1]).to_equal("k2")
expect(keys_after_reinsert[keys_after_reinsert.len() - 1]).to_equal("k1")
```

</details>

#### numbers, empty ranges, and non-ASCII UTF-8 text

#### evaluates signed division, empty ranges, and non-ASCII text deterministically

- Check signed integer division and empty range iteration
   - Expected: neg_div equals `-3`
   - Expected: count equals `0`
- Check non-ASCII UTF-8 string concatenation and substring containment


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Check signed integer division and empty range iteration")
val neg_div = -7 / 2
expect(neg_div).to_equal(-3)
var count = 0
for _ in 5..5:
    count = count + 1
expect(count).to_equal(0)

step("Check non-ASCII UTF-8 string concatenation and substring containment")
val greeting = "안녕-" + "Simple-🚀"
expect(greeting).to_start_with("안녕-")
expect(greeting).to_end_with("🚀")
expect(greeting).to_contain("Simple")
```

</details>

#### builtin Option vs user enum matching and MIR lowering specs

#### distinguishes builtin Option from user generic enum and confirms all 5 MIR specs exist

- Match builtin Option<i64> and generic UserChoice<text>
   - Expected: opt_val equals `7`
   - Expected: choice_str equals `ok`
- Verify all five MIR type-lowering specs exist in tree
   - Expected: file_exists("test/01_unit/compiler/50.mir/mir_lowering_types_table_spec.spl") is true
   - Expected: file_exists("test/01_unit/compiler/50.mir/mir_lowering_types_property_spec.spl") is true
   - Expected: file_exists("test/01_unit/compiler/50.mir/mir_lowering_types_stress_spec.spl") is true
   - Expected: file_exists("test/01_unit/compiler/50.mir/mir_lowering_types_regression_spec.spl") is true
   - Expected: file_exists("test/01_unit/compiler/50.mir/mir_lowering_types_negative_spec.spl") is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 19 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Match builtin Option<i64> and generic UserChoice<text>")
val opt: i64? = Some(7)
val opt_val = match opt:
    case Some(v): v
    case None: -1
expect(opt_val).to_equal(7)

val choice = UserChoice.Picked(value: "ok")
val choice_str = match choice:
    case UserChoice.Picked(v): v
    case UserChoice.Empty: "empty"
expect(choice_str).to_equal("ok")

step("Verify all five MIR type-lowering specs exist in tree")
expect(file_exists("test/01_unit/compiler/50.mir/mir_lowering_types_table_spec.spl")).to_equal(true)
expect(file_exists("test/01_unit/compiler/50.mir/mir_lowering_types_property_spec.spl")).to_equal(true)
expect(file_exists("test/01_unit/compiler/50.mir/mir_lowering_types_stress_spec.spl")).to_equal(true)
expect(file_exists("test/01_unit/compiler/50.mir/mir_lowering_types_regression_spec.spl")).to_equal(true)
expect(file_exists("test/01_unit/compiler/50.mir/mir_lowering_types_negative_spec.spl")).to_equal(true)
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

- **Requirements:** `doc/02_requirements/feature/simple_1_0_production_readiness.md`
- **Plan:** `doc/03_plan/release/1.0.0/simple_1_0_production_readiness_2026-12-06.md`
- **Design:** `doc/05_design/simple_1_0_production_readiness_design.md`


</details>
