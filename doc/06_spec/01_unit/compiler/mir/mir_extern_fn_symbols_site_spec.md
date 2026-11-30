# mir_extern_fn_symbols_site_spec

> MIR lowering remembers which symbols are `extern fn` declarations in

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 3 | 3 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# mir_extern_fn_symbols_site_spec

MIR lowering remembers which symbols are `extern fn` declarations in

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/mir/mir_extern_fn_symbols_site_spec.spl` |
| Updated | 2026-11-30 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
MIR lowering remembers which symbols are `extern fn` declarations in
`extern_fn_symbols`, so that the result of an extern call is never treated as a
provably non-nil scalar. That table is a config-selected collection site. This
spec shows that lowering produces the same MIR whether the table is its builtin
Dict (the default) or a selected alternative map, on both lowering entry
points, and that a selected table is emptied and reused between modules.
Readers are MIR authors who convert another lowering table.
Category: Infrastructure.
## Operator workflow
bin/simple test test/01_unit/compiler/mir/mir_extern_fn_symbols_site_spec.spl
Select the table with a rule for
`ast://compiler/50.mir/mir_lowering_types.spl/label/extern_fn_symbols` in the
file named by SIMPLE_COLLECTION_POLICY_SDN; unset keeps the builtin Dict.
## Compatibility and limitations
Interpreter lane. The fixture is two extern declarations, one caller of both
and one ordinary function it also calls (so the table answers yes and no). The
JIT never writes the table, so a JIT lowering context keeps its own handle.
## Verification guidance and troubleshooting
MIR text that differs between "off" and a selected algorithm means one use site
of the table reads the Dict while another writes the alternative map: every
site must test `extern_fn_symbols_alt` the same way.

## Scenarios

### MIR extern-function table as a selected collection site

#### lowers to the same MIR from the builtin Dict and from a linear, hash or ordered table

- Nothing selected: the Dict is the store
   - Expected: off[1] equals `dict`
   - Expected: off[2] equals `0`
   - Expected: off[0].len() > 0 is true
- Selected as {algorithm}: the same MIR text
   - Expected: on[1] equals `algorithm`
   - Expected: on[2] equals `0`
   - Expected: on[0] == off[0] is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-COLLMIR-01
step("Nothing selected: the Dict is the store")
val off = lowered("off", false)
expect(off[1]).to_equal("dict")
expect(off[2]).to_equal("0")
expect(off[0].len() > 0).to_equal(true)
for algorithm in ["linear", "hash", "ordered"]:
    step("Selected as {algorithm}: the same MIR text")
    val on = lowered(algorithm, false)
    expect(on[1]).to_equal(algorithm)
    expect(on[2]).to_equal("0")
    expect(on[0] == off[0]).to_equal(true)
```

</details>

#### lowers to the same MIR through the arena-reclaiming entry point

- The scoped entry point resets the table before it lowers, Dict or selected
   - Expected: off[0].starts_with("ERR:") is false
   - Expected: off[1] equals `dict`
   - Expected: on[1] equals `hash`
   - Expected: on[0] == off[0] is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-COLLMIR-02
step("The scoped entry point resets the table before it lowers, Dict or selected")
val off = lowered("off", true)
val on = lowered("hash", true)
expect(off[0].starts_with("ERR:")).to_equal(false)
expect(off[1]).to_equal("dict")
expect(on[1]).to_equal("hash")
expect(on[0] == off[0]).to_equal(true)
```

</details>

#### empties a selected table between modules and keeps its handle

- One lowering records the two extern declarations in the selected table
   - Expected: site_alt_i64_bool_len_v1(handle) equals `2)  # oracle: rt_site_a and rt_site_b`
   - Expected: lowering.extern_fn_symbols.len() equals `0)  # oracle: the unused Dict stays empty`
- A second lowering of the same module starts from an empty table on the same handle
   - Expected: lowering.extern_fn_symbols_alt equals `handle`
   - Expected: site_alt_i64_bool_len_v1(handle) equals `2)  # oracle: two again, not four: the table was cleared first`
   - Expected: mir_text(second) == mir_text(first) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 17 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-COLLMIR-02
select("linear")
val module = parse_full_frontend(FIXTURE, "site_fixture.spl", "site_fixture.spl", Logger(level: 0))
var hir_lowering = HirLowering.with_filename("site_fixture.spl")
val hir = hir_lowering.lower_module(module)
var lowering = MirLowering.new(hir.symbols)
val handle = lowering.extern_fn_symbols_alt
step("One lowering records the two extern declarations in the selected table")
val first = lowering.lower_module(hir)
expect(site_alt_i64_bool_len_v1(handle)).to_equal(2)  # oracle: rt_site_a and rt_site_b
expect(lowering.extern_fn_symbols.len()).to_equal(0)  # oracle: the unused Dict stays empty
step("A second lowering of the same module starts from an empty table on the same handle")
val second = lowering.lower_module(hir)
expect(lowering.extern_fn_symbols_alt).to_equal(handle)
expect(site_alt_i64_bool_len_v1(handle)).to_equal(2)  # oracle: two again, not four: the table was cleared first
expect(mir_text(second) == mir_text(first)).to_equal(true)
collection_site_select_clear_v1()
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 3 |
| Active scenarios | 3 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-COLLMIR-01`
- `REQ-COLLMIR-02`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `d1939d6462a944b4fe148263cb10a7670bf4eb98e659e956bbc463fda36fea23`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `d1939d6462a944b4fe148263cb10a7670bf4eb98e659e956bbc463fda36fea23`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `d1939d6462a944b4fe148263cb10a7670bf4eb98e659e956bbc463fda36fea23`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **92/100**; effective score: **92/100**; blockers: **0**.

SSpec documentization score: 92/100
source: 01_unit/compiler/mir/mir_extern_fn_symbols_site_spec.spl
mirror: doc/06_spec/01_unit/compiler/mir/mir_extern_fn_symbols_site_spec.md (current)
findings: 5 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=70 coverage=100 maintainability=70
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
01_unit/compiler/mir/mir_extern_fn_symbols_site_spec.spl:1:1: advice SSDOC-MNT-007 [maintainability] (-10): research, plan, architecture, or design metadata links are incomplete
  why: Reviewers need selected lifecycle evidence, not inferred project state.
  improve: Link the selected lifecycle artifacts or configure a reasoned scope suppression.
01_unit/compiler/mir/mir_extern_fn_symbols_site_spec.spl:78:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'lowers to the same MIR from the builtin Dict and from a linear, hash or ordered table' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/compiler/mir/mir_extern_fn_symbols_site_spec.spl:92:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'lowers to the same MIR through the arena-reclaiming entry point' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/compiler/mir/mir_extern_fn_symbols_site_spec.spl:102:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'empties a selected table between modules and keeps its handle' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
doc/06_spec/01_unit/compiler/mir/mir_extern_fn_symbols_site_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: assumptions/preconditions, evidence
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
