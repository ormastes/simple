# ast_attr_apply_spec

> Applies node attributes to the REAL compiler AST pool behind an off-by-default

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 8 | 8 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# ast_attr_apply_spec

Applies node attributes to the REAL compiler AST pool behind an off-by-default

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/02_integration/compiler/data/ast_attr_apply_spec.spl` |
| Updated | 2026-11-28 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Applies node attributes to the REAL compiler AST pool behind an off-by-default
switch. `expr_extra` (0.4% populated, so a hash candidate) may live in the owner
array (off), a dense column store or a sparse hash store, selected by the config
text `extra=<direct|column|sparse_hash>` (env SIMPLE_NODE_ATTR, read once per
`expr_reset`). Readers are compiler authors and storage owners.
Category: Infrastructure.
## Operator workflow
bin/simple test test/02_integration/compiler/data/ast_attr_apply_spec.spl
Companion spec (s_val and SDN rules): ast_attr_apply_sdn_spec.spl. The two
were split so each fits the runner budget under SIMPLE_STRICT_ANY=1.
## Compatibility and limitations
Interpreter lane. Default off builds no store.
## Verification guidance and troubleshooting
A raw parse fingerprint mismatch between off and on means the store changed a
parse result. A shape fingerprint mismatch against the pinned baseline means an
expression itself changed; see test/helpers/ast_attr_parse_fixture.spl.
## Lifecycle links
Research: doc/01_research/local/node_attributes.md
Plan: doc/03_plan/compiler/data/data_attributes_layout_containers_xray_2026-11-06.md
Architecture: doc/04_architecture/compiler/node_attributes.md
Design: doc/05_design/compiler/node_attributes.md
Requirements: doc/02_requirements/feature/node_attributes.md (REQ-006, REQ-011, REQ-012)

## Scenarios

### node attributes applied to the real AST

#### keeps the parse at the pinned shape when the switch is off

- Parse the fixed input with no attribute config
   - Expected: parse_shape_fingerprint() equals `AST_ATTR_BASELINE_SHAPE_FINGERPRINT`
   - Expected: expr_attr_extra_placement() equals `direct`
   - Expected: expr_attr_extra_present() equals `-1)  # oracle: -1 means no store was built (switch off`
- Parse again with extra explicitly direct and compare raw fingerprints
   - Expected: parse_fixed_with("extra=direct") equals `off_fp`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NODEATTR-APPLY-01 REQ-011 REQ-012
step("Parse the fixed input with no attribute config")
val off_fp = parse_fixed_with("")
expect(parse_shape_fingerprint()).to_equal(AST_ATTR_BASELINE_SHAPE_FINGERPRINT)
expect(expr_attr_extra_placement()).to_equal("direct")
expect(expr_attr_extra_present()).to_equal(-1)  # oracle: -1 means no store was built (switch off)
step("Parse again with extra explicitly direct and compare raw fingerprints")
expect(parse_fixed_with("extra=direct")).to_equal(off_fp)
```

</details>

#### answers identical values and presence for extra on the sparse hash

- Parse with extra on the sparse hash and compare with the off parse
   - Expected: parse_fixed_with("extra=sparse_hash") equals `off_fp`
   - Expected: expr_attr_extra_placement() equals `sparse_hash`
   - Expected: extras() equals `off_extras`
   - Expected: expr_attr_extra_present() equals `nondefault(off_extras)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NODEATTR-APPLY-02 REQ-006
step("Parse with extra on the sparse hash and compare with the off parse")
val off_fp = parse_fixed_with("")
val off_extras = extras()
expect(parse_fixed_with("extra=sparse_hash")).to_equal(off_fp)
expect(expr_attr_extra_placement()).to_equal("sparse_hash")
expect(extras()).to_equal(off_extras)
expect(expr_attr_extra_present()).to_equal(nondefault(off_extras))
```

</details>

#### answers identical values and presence for extra on the column

- Parse with extra on the column and compare with the off parse
   - Expected: parse_fixed_with("extra=column") equals `off_fp`
   - Expected: expr_attr_extra_placement() equals `column`
   - Expected: extras() equals `off_extras`
   - Expected: expr_attr_extra_present() equals `nondefault(off_extras)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-006
step("Parse with extra on the column and compare with the off parse")
val off_fp = parse_fixed_with("")
val off_extras = extras()
expect(parse_fixed_with("extra=column")).to_equal(off_fp)
expect(expr_attr_extra_placement()).to_equal("column")
expect(extras()).to_equal(off_extras)
expect(expr_attr_extra_present()).to_equal(nondefault(off_extras))
```

</details>

#### switches extra between array, hash and column by config alone with parity both ways

- Parse four times, changing only the extra placement
   - Expected: a equals `b`
   - Expected: b equals `c`
   - Expected: c equals `d`
   - Expected: ea equals `eb`
   - Expected: eb equals `ec`


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NODEATTR-APPLY-03 REQ-006
step("Parse four times, changing only the extra placement")
val a = parse_fixed_with("extra=column")
val ea = extras()
val b = parse_fixed_with("extra=sparse_hash")
val eb = extras()
val c = parse_fixed_with("extra=direct")
val ec = extras()
val d = parse_fixed_with("extra=column")
expect(a).to_equal(b)
expect(b).to_equal(c)
expect(c).to_equal(d)
expect(ea).to_equal(eb)
expect(eb).to_equal(ec)
```

</details>

#### rejects an unknown placement token and keeps the switch off

- Apply an unknown placement token
   - Expected: expr_attr_apply_config("extra=bogus").is_err() is true
   - Expected: expr_attr_extra_placement() equals `direct`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-006
step("Apply an unknown placement token")
expect(expr_attr_apply_config("extra=bogus").is_err()).to_equal(true)
expect(expr_attr_extra_placement()).to_equal("direct")
```

</details>

#### answers identical values and presence for extra and s_val on array_index

- Parse with extra and s_val on array_index and compare with the off parse
   - Expected: parse_fixed_with("extra=array_index,s_val=array_index") equals `off_fp`
   - Expected: expr_attr_extra_placement() equals `array_index`
   - Expected: expr_attr_s_val_placement() equals `array_index`
   - Expected: extras() equals `off_extras`
   - Expected: expr_attr_extra_present() equals `nondefault(off_extras)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NODEATTR-LAYOUT-02 REQ-006
step("Parse with extra and s_val on array_index and compare with the off parse")
val off_fp = parse_fixed_with("")
val off_extras = extras()
expect(parse_fixed_with("extra=array_index,s_val=array_index")).to_equal(off_fp)
expect(expr_attr_extra_placement()).to_equal("array_index")
expect(expr_attr_s_val_placement()).to_equal("array_index")
expect(extras()).to_equal(off_extras)
expect(expr_attr_extra_present()).to_equal(nondefault(off_extras))
```

</details>

#### fails fast on a pointer layout and keeps the switch off

- Ask for the array_ptr and hash_ptr layouts
   - Expected: expr_attr_apply_config("extra=array_ptr").is_err() is true
   - Expected: expr_attr_extra_placement() equals `direct`
   - Expected: expr_attr_apply_config("s_val=hash_ptr").is_err() is true
   - Expected: expr_attr_s_val_placement() equals `direct`


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NODEATTR-LAYOUT-04 REQ-006
step("Ask for the array_ptr and hash_ptr layouts")
expect(expr_attr_apply_config("extra=array_ptr").is_err()).to_equal(true)
expect(expr_attr_extra_placement()).to_equal("direct")
expect(expr_attr_apply_config("s_val=hash_ptr").is_err()).to_equal(true)
expect(expr_attr_s_val_placement()).to_equal("direct")
```

</details>

#### selects the side-array data layout by config, SoA by default

- Read the default side-array layout, then select AoS and an unknown layout
   - Expected: expr_attr_apply_config("").is_ok() is true
   - Expected: expr_attr_side_layout() equals `soa`
   - Expected: parse_fixed_with("extra=column,layout=aos") equals `off_fp`
   - Expected: expr_attr_side_layout() equals `aos`
   - Expected: expr_attr_apply_config("layout=rows").is_err() is true
   - Expected: expr_attr_side_layout() equals `soa`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NODEATTR-LAYOUT-05 REQ-006
step("Read the default side-array layout, then select AoS and an unknown layout")
expect(expr_attr_apply_config("").is_ok()).to_equal(true)
expect(expr_attr_side_layout()).to_equal("soa")
val off_fp = parse_fixed_with("")
expect(parse_fixed_with("extra=column,layout=aos")).to_equal(off_fp)
expect(expr_attr_side_layout()).to_equal("aos")
expect(expr_attr_apply_config("layout=rows").is_err()).to_equal(true)
expect(expr_attr_side_layout()).to_equal("soa")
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

- `REQ-011`
- `REQ-012)`
- `REQ-006`
- `REQ-012`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `14c61531c9df425ea2c59b5d0aba123d24613bd826cd63a67a08f7138b7e5eaf`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `14c61531c9df425ea2c59b5d0aba123d24613bd826cd63a67a08f7138b7e5eaf`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `14c61531c9df425ea2c59b5d0aba123d24613bd826cd63a67a08f7138b7e5eaf`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **93/100**; effective score: **93/100**; blockers: **0**.

SSpec documentization score: 93/100
source: 02_integration/compiler/data/ast_attr_apply_spec.spl
mirror: doc/06_spec/02_integration/compiler/data/ast_attr_apply_spec.md (current)
findings: 4 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=70 coverage=100 maintainability=80
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
02_integration/compiler/data/ast_attr_apply_spec.spl:49:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'keeps the parse at the pinned shape when the switch is off' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
02_integration/compiler/data/ast_attr_apply_spec.spl:59:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'answers identical values and presence for extra on the sparse hash' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
02_integration/compiler/data/ast_attr_apply_spec.spl:69:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'answers identical values and presence for extra on the column' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
doc/06_spec/02_integration/compiler/data/ast_attr_apply_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions, evidence
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
