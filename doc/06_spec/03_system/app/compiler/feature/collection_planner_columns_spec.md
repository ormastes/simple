# collection_planner_columns_spec

> Typed-column acceptance subcases CP-001-A, CP-001-B and CP-001-C of the

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 7 | 7 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# collection_planner_columns_spec

Typed-column acceptance subcases CP-001-A, CP-001-B and CP-001-C of the

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Source | `test/03_system/app/compiler/feature/collection_planner_columns_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Typed-column acceptance subcases CP-001-A, CP-001-B and CP-001-C of the
collection planner system test plan (requirement REQ-001, typed collections and
DataFrame columns), written for the data-frame and collection-planner
maintainers. Seven scenarios use the real synchronous `TypedSeries`, `Series`
and `DataFrame` APIs: masked map callbacks never see a missing payload, signed
wide integers and missingness survive a round trip through a DataFrame, an
all-missing column invokes no predicate and keeps vacuous query results, and
malformed columns, indexes, masks and dtypes are refused. They do not close the
three parent acceptance cases.
## Operator workflow
Run: bin/simple test test/03_system/app/compiler/feature/collection_planner_columns_spec.spl
Each scenario prepares typed collection fixtures, then compares results and
operation counts. The trap callbacks are real functions that panic if invoked,
so an accidental invocation is observable. The scenarios contain no fake
execution receipts, mocked collection implementation or source-text oracle.
## Compatibility and limitations
Callback invocation counts are only established as zero for excluded rows and
rejected malformed columns; the exact once-per-present-row count and callback
order are not instrumented. NaN non-match, signed-zero equality, stable numeric
join duplicate policies and cross-engine behaviour are not exercised. Current
production APIs return `DfError.ShapeMismatch` for dtype, mask and index
failures, so these scenarios require refusal without claiming distinct dtype or
index diagnostics. Numeric joins, five-engine parity, CollectionPlan
extraction and lowering, and performance acceptance are not inferred from them.
## Verification guidance and troubleshooting
The scenarios and fixtures: CP-001-A-map uses values -7, 777 and 12 with the
middle value missing, and the callback panics on 777; CP-001-A-roundtrip checks
9007199254740993 and its negation, which are lossy under f64 conversion, plus a
zero and a missing row; CP-001-B-all-missing masks three rows; CP-001-C-index
uses a two-row column; CP-001-C-constructor uses two values with masks of
length one and three; CP-001-C-read-transform builds a malformed column
directly so shape validation must precede every callback; CP-001-C-dtype
swaps f64 and i64 views and forges the outer dtype. A panic message from a trap
callback means shape validation ran too late or a missing row was not excluded.
A failed value expectation after a round trip means integer storage went
through a lossy conversion.

## Scenarios

### collection planner typed column acceptance subcases

#### CP-001-A-map excludes a poisoned missing payload from map callbacks

- Build a masked column whose missing middle value is a poisoned 777
- Map the column with a callback that panics on 777 and triples every other value
- Check the tripled values, the unchanged missing payload and mask, and the hidden masked row
   - Expected: mapped.len().value equals `3)  # oracle: the column was built from three values`
   - Expected: mapped.name.label() equals `masked_map`
   - Expected: mapped.values[0].value equals `-21)  # oracle: -7 tripled by the map callback`
   - Expected: mapped.values[1].value equals `777)  # oracle: the masked payload is not passed to the callback and stays 777`
   - Expected: mapped.values[2].value equals `36)  # oracle: 12 tripled by the map callback`
   - Expected: mapped.missing[0].value is false
   - Expected: mapped.missing[1].value is true
   - Expected: mapped.missing[2].value is false
   - Expected: hidden.? is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 19 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-001
step("Build a masked column whose missing middle value is a poisoned 777")
val column = TypedSeries<Int64>.from_masked(
    Symbol.from("masked_map"),
    [Int64.new(-7), Int64.new(777), Int64.new(12)],
    [BoolVal.new(false), BoolVal.new(true), BoolVal.new(false)]).unwrap()
step("Map the column with a callback that panics on 777 and triples every other value")
val mapped = column.map_values(collection_column_map_trap).unwrap()
step("Check the tripled values, the unchanged missing payload and mask, and the hidden masked row")
expect(mapped.len().value).to_equal(3)  # oracle: the column was built from three values
expect(mapped.name.label()).to_equal("masked_map")
expect(mapped.values[0].value).to_equal(-21)  # oracle: -7 tripled by the map callback
expect(mapped.values[1].value).to_equal(777)  # oracle: the masked payload is not passed to the callback and stays 777
expect(mapped.values[2].value).to_equal(36)  # oracle: 12 tripled by the map callback
expect(mapped.missing[0].value).to_equal(false)
expect(mapped.missing[1].value).to_equal(true)
expect(mapped.missing[2].value).to_equal(false)
val hidden = mapped.get(Index.new(1)).unwrap()
expect(hidden.?).to_equal(false)
```

</details>

#### CP-001-A-roundtrip keeps signed wide integers and missingness through DataFrame

- Build a masked column of wide signed integers, a masked 777 and a zero
- Convert the column to a dynamic series, store it in a DataFrame and read it back as a typed column
- Check the name, length, exact wide values and the mask survived the round trip
   - Expected: restored.name.label() equals `wide_signed`
   - Expected: restored.len().value equals `4)  # oracle: the column was built from four values`
   - Expected: restored.values[0].value equals `9007199254740993)  # oracle: 2^53 + 1, the smallest integer a lossy f64 conve... (full value in folded executable source)`
   - Expected: restored.values[1].value equals `-9007199254740993)  # oracle: -(2^53 + 1), the signed counterpart of the valu... (full value in folded executable source)`
   - Expected: restored.values[3].value equals `0)  # oracle: the zero stored in the fourth row`
   - Expected: restored.missing[0].value is false
   - Expected: restored.missing[1].value is false
   - Expected: restored.missing[2].value is true
   - Expected: restored.missing[3].value is false
   - Expected: missing_value.? is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 22 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-001
step("Build a masked column of wide signed integers, a masked 777 and a zero")
val name = Symbol.from("wide_signed")
val column = TypedSeries<Int64>.from_masked(name,
    [Int64.new(9007199254740993), Int64.new(-9007199254740993), Int64.new(777), Int64.new(0)],
    [BoolVal.new(false), BoolVal.new(false), BoolVal.new(true), BoolVal.new(false)]).unwrap()
step("Convert the column to a dynamic series, store it in a DataFrame and read it back as a typed column")
val dynamic = i64_typed_series_into_dynamic(column).unwrap()
val frame = DataFrame.from_columns([SeriesErased.I64Series(dynamic)]).unwrap()
val restored = i64_typed_series_from_dynamic(frame.col(name).unwrap()).unwrap()
step("Check the name, length, exact wide values and the mask survived the round trip")
expect(restored.name.label()).to_equal("wide_signed")
expect(restored.len().value).to_equal(4)  # oracle: the column was built from four values
expect(restored.values[0].value).to_equal(9007199254740993)  # oracle: 2^53 + 1, the smallest integer a lossy f64 conversion cannot hold
expect(restored.values[1].value).to_equal(-9007199254740993)  # oracle: -(2^53 + 1), the signed counterpart of the value above
expect(restored.values[3].value).to_equal(0)  # oracle: the zero stored in the fourth row
expect(restored.missing[0].value).to_equal(false)
expect(restored.missing[1].value).to_equal(false)
expect(restored.missing[2].value).to_equal(true)
expect(restored.missing[3].value).to_equal(false)
val missing_value = restored.get(Index.new(2)).unwrap()
expect(missing_value.?).to_equal(false)
```

</details>

#### CP-001-B-all-missing invokes no predicates and retains vacuous query results

- Build a column whose three rows are all masked
- Run any, all and filter over the present rows with a predicate that panics when invoked
- Check any is false, all is vacuously true and the filtered column is empty
   - Expected: any_result is false
   - Expected: all_result is true
   - Expected: filtered.len().value equals `0)  # oracle: no row is present, so the filter keeps nothing`
   - Expected: filtered.missing.len() equals `0)  # oracle: no row is kept, so the mask is empty too`


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-001
step("Build a column whose three rows are all masked")
val column = TypedSeries<Int64>.from_masked(Symbol.from("all_missing"),
    [Int64.new(4), Int64.new(-8), Int64.new(0)],
    [BoolVal.new(true), BoolVal.new(true), BoolVal.new(true)]).unwrap()
step("Run any, all and filter over the present rows with a predicate that panics when invoked")
val any_result = column.any_present(collection_column_predicate_trap).unwrap()
val all_result = column.all_present(collection_column_predicate_trap).unwrap()
val filtered = column.filter_present(collection_column_predicate_trap).unwrap()
step("Check any is false, all is vacuously true and the filtered column is empty")
expect(any_result).to_equal(false)
expect(all_result).to_equal(true)
expect(filtered.len().value).to_equal(0)  # oracle: no row is present, so the filter keeps nothing
expect(filtered.missing.len()).to_equal(0)  # oracle: no row is kept, so the mask is empty too
```

</details>

#### CP-001-C-index rejects both sides of the valid range while keeping endpoints

- Build a two-row column
- Read one index below and one above the valid range and expect errors
   - Expected: column.get(Index.new(-1)).is_err() is true
   - Expected: column.get(Index.new(2)).is_err() is true
- Read both endpoints and check their values
   - Expected: first.unwrap().value equals `-5)  # oracle: the first value the column was built from`
   - Expected: last.unwrap().value equals `8)  # oracle: the last value the column was built from`


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-001
step("Build a two-row column")
val column = TypedSeries<Int64>.from_values(Symbol.from("bounds"),
    [Int64.new(-5), Int64.new(8)])
step("Read one index below and one above the valid range and expect errors")
expect(column.get(Index.new(-1)).is_err()).to_equal(true)
expect(column.get(Index.new(2)).is_err()).to_equal(true)
step("Read both endpoints and check their values")
val first = column.get(Index.new(0)).unwrap()
val last = column.get(Index.new(1)).unwrap()
expect(first.unwrap().value).to_equal(-5)  # oracle: the first value the column was built from
expect(last.unwrap().value).to_equal(8)  # oracle: the last value the column was built from
```

</details>

#### CP-001-C-constructor rejects masks both shorter and longer than values

- Build one mask shorter and one mask longer than the two values
- Check both constructions fail
   - Expected: short_mask.is_err() is true
   - Expected: long_mask.is_err() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-001
step("Build one mask shorter and one mask longer than the two values")
val name = Symbol.from("mask_shape")
val values = [Int64.new(777), Int64.new(777)]
val short_mask = TypedSeries<Int64>.from_masked(name, values, [BoolVal.new(false)])
val long_mask = TypedSeries<Int64>.from_masked(name, values,
    [BoolVal.new(false), BoolVal.new(false), BoolVal.new(false)])
step("Check both constructions fail")
expect(short_mask.is_err()).to_equal(true)
expect(long_mask.is_err()).to_equal(true)
```

</details>

#### CP-001-C-read-transform revalidates direct malformed construction before callbacks

- Construct a column directly with two values and one mask bit, bypassing the constructor check
- Read, map, filter, query and convert it and check each operation reports an error before any callback runs
   - Expected: column.get(Index.new(0)).is_err() is true
   - Expected: column.map_values(collection_column_map_trap).is_err() is true
   - Expected: column.filter([BoolVal.new(true), BoolVal.new(true)]).is_err() is true
   - Expected: column.filter_present(collection_column_predicate_trap).is_err() is true
   - Expected: column.any_present(collection_column_predicate_trap).is_err() is true
   - Expected: column.all_present(collection_column_predicate_trap).is_err() is true
   - Expected: i64_typed_series_into_dynamic(column).is_err() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-001
step("Construct a column directly with two values and one mask bit, bypassing the constructor check")
val column = TypedSeries<Int64>(name: Symbol.from("malformed"),
    values: [Int64.new(777), Int64.new(777)], missing: [BoolVal.new(false)])
step("Read, map, filter, query and convert it and check each operation reports an error before any callback runs")
expect(column.get(Index.new(0)).is_err()).to_equal(true)
expect(column.map_values(collection_column_map_trap).is_err()).to_equal(true)
expect(column.filter([BoolVal.new(true), BoolVal.new(true)]).is_err()).to_equal(true)
expect(column.filter_present(collection_column_predicate_trap).is_err()).to_equal(true)
expect(column.any_present(collection_column_predicate_trap).is_err()).to_equal(true)
expect(column.all_present(collection_column_predicate_trap).is_err()).to_equal(true)
expect(i64_typed_series_into_dynamic(column).is_err()).to_equal(true)
```

</details>

#### CP-001-C-dtype rejects both incompatible views and forged outer dtype metadata

- Build one f64 series and one i64 series
- View each series as the other element type and expect errors
   - Expected: i64_typed_series_from_dynamic(floating).is_err() is true
   - Expected: f64_typed_series_from_dynamic(integer).is_err() is true
- Forge the outer dtype of each series to the requested type and expect the backing storage to still refuse the view
   - Expected: i64_typed_series_from_dynamic(floating).is_err() is true
   - Expected: f64_typed_series_from_dynamic(integer).is_err() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-001
step("Build one f64 series and one i64 series")
var floating = Series.from_f64_values(Symbol.from("float"), [Float64.new(1.25)])
var integer = Series.from_i64_values(Symbol.from("integer"), [Int64.new(9007199254740993)])
step("View each series as the other element type and expect errors")
expect(i64_typed_series_from_dynamic(floating).is_err()).to_equal(true)
expect(f64_typed_series_from_dynamic(integer).is_err()).to_equal(true)
step("Forge the outer dtype of each series to the requested type and expect the backing storage to still refuse the view")
floating.dtype = DType.I64
integer.dtype = DType.F64
expect(i64_typed_series_from_dynamic(floating).is_err()).to_equal(true)
expect(f64_typed_series_from_dynamic(integer).is_err()).to_equal(true)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 7 |
| Active scenarios | 7 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-001`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `da5a1296f64aa70ddd31eff39b0732d0fbdc07152f7030b1e34aa0953d61808b`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `da5a1296f64aa70ddd31eff39b0732d0fbdc07152f7030b1e34aa0953d61808b`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `da5a1296f64aa70ddd31eff39b0732d0fbdc07152f7030b1e34aa0953d61808b`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **93/100**; effective score: **93/100**; blockers: **0**.

SSpec documentization score: 93/100
source: 03_system/app/compiler/feature/collection_planner_columns_spec.spl
mirror: doc/06_spec/03_system/app/compiler/feature/collection_planner_columns_spec.md (current)
findings: 4 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=70 coverage=100 maintainability=80
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
03_system/app/compiler/feature/collection_planner_columns_spec.spl:63:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'CP-001-A-map excludes a poisoned missing payload from map callbacks' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
03_system/app/compiler/feature/collection_planner_columns_spec.spl:84:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'CP-001-A-roundtrip keeps signed wide integers and missingness through DataFrame' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
03_system/app/compiler/feature/collection_planner_columns_spec.spl:108:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'CP-001-B-all-missing invokes no predicates and retains vacuous query results' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
doc/06_spec/03_system/app/compiler/feature/collection_planner_columns_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions, evidence
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
