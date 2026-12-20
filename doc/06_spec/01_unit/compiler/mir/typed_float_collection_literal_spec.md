# typed_float_collection_literal_spec

> Executable spec of typed float collection literals for the MIR lowering

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 8 | 8 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# typed_float_collection_literal_spec

Executable spec of typed float collection literals for the MIR lowering

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/mir/typed_float_collection_literal_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Executable spec of typed float collection literals for the MIR lowering
maintainers who own `src/compiler/50.mir/_MirLowering/` and the owners of the
native and seed JIT backends. Integer literals inside a collection literal
whose DECLARED element type is f32 or f64 are float values (int to f64 is
allowed on all backends).

`val fs: [f64] = [1, 2]` used to box each element as a tagged INT
(`rt_value_int_wide`), and `fs[0] + fs[1]` read them back as floats: native
and the seed JIT printed `fsint 0.000...0012` instead of 3. A typed replay of
script top-level bindings routes the same shape through this path, so the rows
cover both a function and a script top level.

## Operator workflow
Run: `simple test test/01_unit/compiler/mir/typed_float_collection_literal_spec.spl`
from the repository root. Each scenario parses a small program with
`parse_and_build_module`, lowers it to HIR and MIR under the bootstrap
environment (`SIMPLE_BOOTSTRAP` and `SIMPLE_NATIVE_BUILD_ENTRY_CLOSURE`, as the
native compiler does), serializes each MIR function and counts calls to the
integer and float box helpers.

## Compatibility and limitations
Bootstrap HIR is used, so the spec pins the native-build lowering path, not the
interpreter path. It counts box helper names in serialized MIR; it does not
execute the program or print the sum. Only declared f32, f64, nested, dict
value and optional cases are covered; inferred element types are not.

## Verification guidance and troubleshooting
A nonzero `rt_value_int_wide` count in a float collection means the typed
literal rewrite was lost and the elements were boxed as tagged ints again. A
wrong `rt_value_float` count means an element was dropped or boxed twice. A
nonzero float box count for `[i64]` means the rewrite leaked into int
collections. Any text in the error field means HIR or MIR lowering itself failed
before the counts were taken.

## Scenarios

### int literals in a declared float collection are floats

#### [f64] in a function

- Lower a function that sums two integer literals of a declared [f64] and count the box helpers


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-COMPILER
step("Lower a function that sums two integer literals of a declared [f64] and count the box helpers")
floats_only("fn fa() -> f64:\n    val fs: [f64] = [1, 2]\n    fs[0] + fs[1]\n", "fa", 2)
```

</details>

#### [f64] at a script top level

- Lower a script top-level [f64] binding replayed as main and count the box helpers


<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Lower a script top-level [f64] binding replayed as main and count the box helpers")
floats_only("val fs: [f64] = [1, 2]\nprint \"fsint {{fs[0] + fs[1]}}\"\n", "main", 2)
```

</details>

#### mixed [1, 2.5]

- Lower a [f64] literal that mixes an int and a float literal and count the box helpers


<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Lower a [f64] literal that mixes an int and a float literal and count the box helpers")
floats_only("fn fm() -> f64:\n    val m: [f64] = [1, 2.5]\n    m[0] + m[1]\n", "fm", 2)
```

</details>

#### nested [[f64]]

- Lower a nested [[f64]] literal and count integer boxes in the function
   - Expected: l.errors equals ``
   - Expected: count(mir_of(l, "fn_n"), INT_BOX) equals `0)  # oracle: nested float elements are boxed as floats, never as ints`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Lower a nested [[f64]] literal and count integer boxes in the function")
val l = lower_bootstrap("fn fn_n() -> f64:\n    val n: [[f64]] = [[1, 2]]\n    n[0][0]\n")
expect(l.errors).to_equal("")
expect(count(mir_of(l, "fn_n"), INT_BOX)).to_equal(0)  # oracle: nested float elements are boxed as floats, never as ints
```

</details>

#### [f32]

- Lower an [f32] literal and count integer boxes in the function
   - Expected: l.errors equals ``
   - Expected: count(mir_of(l, "fn_g"), INT_BOX) equals `0)  # oracle: f32 elements are boxed as floats, never as ints`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Lower an [f32] literal and count integer boxes in the function")
val l = lower_bootstrap("fn fn_g() -> f32:\n    val g: [f32] = [1, 2]\n    g[0]\n")
expect(l.errors).to_equal("")
expect(count(mir_of(l, "fn_g"), INT_BOX)).to_equal(0)  # oracle: f32 elements are boxed as floats, never as ints
```

</details>

#### a {text: f64} dict value

- Lower a dict literal with an integer value under a declared f64 value type
   - Expected: l.errors equals ``
   - Expected: count(mir_of(l, "fn_d"), INT_BOX) equals `0)  # oracle: the dict value 1 for a {text: f64} dict is boxed as a float`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Lower a dict literal with an integer value under a declared f64 value type")
val l = lower_bootstrap("fn fn_d() -> f64:\n    val d: {{text: f64}} = {{\"a\": 1}}\n    d[\"a\"]\n")
expect(l.errors).to_equal("")
expect(count(mir_of(l, "fn_d"), INT_BOX)).to_equal(0)  # oracle: the dict value 1 for a {text: f64} dict is boxed as a float
```

</details>

#### keeps `val o: f64? = 3` a float payload

- Lower an optional f64 initialised from an integer literal and count box helpers and F64 constants
   - Expected: l.errors equals ``
   - Expected: count(m, INT_BOX) equals `0)  # oracle: an f64? payload initialised from 3 is a float, never a tagged int`
   - Expected: count(m, "\"type\":\"F64\"}") equals `2)  # oracle: the literal 3 and the fallback 0.0 are the two F64 constants`


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Lower an optional f64 initialised from an integer literal and count box helpers and F64 constants")
val l = lower_bootstrap("fn fn_o() -> f64:\n    val o: f64? = 3\n    o ?? 0.0\n")
expect(l.errors).to_equal("")
val m = mir_of(l, "fn_o")
expect(count(m, INT_BOX)).to_equal(0)  # oracle: an f64? payload initialised from 3 is a float, never a tagged int
expect(count(m, "\"type\":\"F64\"}")).to_equal(2)  # oracle: the literal 3 and the fallback 0.0 are the two F64 constants
```

</details>

#### leaves [i64] elements as ints

- Lower an [i64] literal and confirm no float box appears
   - Expected: l.errors equals ``
   - Expected: count(mir_of(l, "fi"), FLOAT_BOX) equals `0)  # oracle: an [i64] collection must never gain a float box`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Lower an [i64] literal and confirm no float box appears")
val l = lower_bootstrap("fn fi() -> i64:\n    val xs: [i64] = [1, 2]\n    xs[0] + xs[1]\n")
expect(l.errors).to_equal("")
expect(count(mir_of(l, "fi"), FLOAT_BOX)).to_equal(0)  # oracle: an [i64] collection must never gain a float box
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 8 |
| Active scenarios | 8 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-SSPEC-COMPILER`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `9537a1eb80790b8d426d243849e224ef91e3d4a31a61d32f3fd12622a00acf92`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `9537a1eb80790b8d426d243849e224ef91e3d4a31a61d32f3fd12622a00acf92`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `9537a1eb80790b8d426d243849e224ef91e3d4a31a61d32f3fd12622a00acf92`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **93/100**; effective score: **93/100**; blockers: **0**.

SSpec documentization score: 93/100
source: 01_unit/compiler/mir/typed_float_collection_literal_spec.spl
mirror: doc/06_spec/01_unit/compiler/mir/typed_float_collection_literal_spec.md (current)
findings: 4 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=70 coverage=100 maintainability=80
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
01_unit/compiler/mir/typed_float_collection_literal_spec.spl:99:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario '[f64] in a function' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/compiler/mir/typed_float_collection_literal_spec.spl:104:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario '[f64] at a script top level' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/compiler/mir/typed_float_collection_literal_spec.spl:108:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'mixed [1, 2.5]' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
doc/06_spec/01_unit/compiler/mir/typed_float_collection_literal_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions, evidence
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
