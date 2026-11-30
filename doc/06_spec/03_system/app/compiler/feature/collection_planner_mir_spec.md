# collection_planner_mir_spec

> Reuse legality of collection queries at the production MIR block-pass boundary

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 6 | 6 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# collection_planner_mir_spec

Reuse legality of collection queries at the production MIR block-pass boundary

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Source | `test/03_system/app/compiler/feature/collection_planner_mir_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Reuse legality of collection queries at the production MIR block-pass boundary
(requirement REQ-008, fusion and lowering), written for the MIR optimizer and
collection-planner maintainers. Five scenarios, CP-MIR-01 to CP-MIR-05, call the
production block canonicalizer `canonicalize_collection_pure_queries_block` on
hand-built MIR: runtime-looking calls without an ownership proof stay, a generic
method name such as `get` cannot be admitted, an explicitly admitted stable read
is reused as one call plus a copy, and a reassigned index or an overwritten
cached result keeps both calls.
## Operator workflow
Run: bin/simple test test/03_system/app/compiler/feature/collection_planner_mir_spec.spl
Each scenario prepares MIR query fixtures, then applies the production MIR
query pass and reads the surviving call count and the reuse counter.
## Compatibility and limitations
The MIR is hand built, so these scenarios exercise real transformations but not
compiled program execution, compiler-driver wiring, backend parity or optimizer
performance. Admission in the positive scenario is an explicit test-owned proof
assumption; it does not prove runtime ownership for production string-shaped MIR
callees.
## Verification guidance and troubleshooting
A call count of one in a retained-read scenario means the pass reused a read it
had no proof for, or kept a cached result after its inputs or result local were
overwritten. A call count of two in the admitted scenario means admission or
reuse regressed. A nonzero reuse counter in any retained-read scenario means the
pass counted a reuse it did not perform.

## Scenarios

### collection planner MIR query legality

#### CP-MIR-01 retains runtime-looking calls without ownership proof

- prepare MIR query fixtures
- apply the production MIR query pass
   - Expected: planner_mir_call_count(result) equals `2)  # oracle: both reads survive, so two calls remain`
   - Expected: optimizer.pure_queries_reused equals `0)  # oracle: no read was reused`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-008
step("prepare MIR query fixtures")
var optimizer = create_collection_opt_pass()
val block = planner_mir_block([planner_mir_read("rt_array_get", 10), planner_mir_read("rt_array_get", 11)])
step("apply the production MIR query pass")
val result = optimizer.canonicalize_collection_pure_queries_block(block)
expect(planner_mir_call_count(result)).to_equal(2)  # oracle: both reads survive, so two calls remain
expect(optimizer.pure_queries_reused).to_equal(0)  # oracle: no read was reused
```

</details>

#### CP-MIR-02 refuses generic method names even when submitted for admission

- prepare MIR query fixtures
- apply the production MIR query pass
   - Expected: planner_mir_call_count(result) equals `2)  # oracle: both reads survive, so two calls remain`
   - Expected: optimizer.pure_queries_reused equals `0)  # oracle: no read was reused`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-008
step("prepare MIR query fixtures")
var optimizer = create_collection_opt_pass()
optimizer.admit_collection_runtime_reads(["get"])
val block = planner_mir_block([planner_mir_read("get", 10), planner_mir_read("get", 11)])
step("apply the production MIR query pass")
val result = optimizer.canonicalize_collection_pure_queries_block(block)
expect(planner_mir_call_count(result)).to_equal(2)  # oracle: both reads survive, so two calls remain
expect(optimizer.pure_queries_reused).to_equal(0)  # oracle: no read was reused
```

</details>

#### CP-MIR-03 reuses an admitted read with stable inputs and result

- prepare MIR query fixtures
- apply the production MIR query pass
   - Expected: planner_mir_call_count(result) equals `1)  # oracle: the duplicate read was replaced by a copy, so one call remains`
   - Expected: result.instructions.len() equals `2)  # oracle: one call plus one copy replace the two original calls`
   - Expected: optimizer.pure_queries_reused equals `1)  # oracle: exactly one duplicate read was reused`
   - Expected: dest.id equals `11)  # oracle: the duplicate read wrote local 11`
   - Expected: source.id equals `10)  # oracle: the first read cached its result in local 10`


<details>
<summary>Executable SSpec</summary>

Runnable source: 16 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-008
step("prepare MIR query fixtures")
var optimizer = create_collection_opt_pass()
optimizer.admit_collection_runtime_reads(["rt_array_get"])
val block = planner_mir_block([planner_mir_read("rt_array_get", 10), planner_mir_read("rt_array_get", 11)])
step("apply the production MIR query pass")
val result = optimizer.canonicalize_collection_pure_queries_block(block)
expect(planner_mir_call_count(result)).to_equal(1)  # oracle: the duplicate read was replaced by a copy, so one call remains
expect(result.instructions.len()).to_equal(2)  # oracle: one call plus one copy replace the two original calls
expect(optimizer.pure_queries_reused).to_equal(1)  # oracle: exactly one duplicate read was reused
match result.instructions[1].kind:
    case Copy(dest, source):
        expect(dest.id).to_equal(11)  # oracle: the duplicate read wrote local 11
        expect(source.id).to_equal(10)  # oracle: the first read cached its result in local 10
    case _:
        fail("duplicate admitted read must copy its valid cached result")
```

</details>

#### CP-MIR-04 retains the read after its index changes

- prepare MIR query fixtures
- apply the production MIR query pass
   - Expected: planner_mir_call_count(result) equals `2)  # oracle: both reads survive, so two calls remain`
   - Expected: optimizer.pure_queries_reused equals `0)  # oracle: no read was reused`


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-008
step("prepare MIR query fixtures")
var optimizer = create_collection_opt_pass()
optimizer.admit_collection_runtime_reads(["rt_array_get"])
val overwrite = MirInst(kind: MirInstKind.Copy(LocalId(id: 2), LocalId(id: 3)), span: nil)
val block = planner_mir_block([planner_mir_read("rt_array_get", 10), overwrite, planner_mir_read("rt_array_get", 11)])
step("apply the production MIR query pass")
val result = optimizer.canonicalize_collection_pure_queries_block(block)
expect(planner_mir_call_count(result)).to_equal(2)  # oracle: both reads survive, so two calls remain
expect(optimizer.pure_queries_reused).to_equal(0)  # oracle: no read was reused
```

</details>

#### CP-MIR-05 retains the read after its cached result is overwritten

- prepare MIR query fixtures
- apply the production MIR query pass
   - Expected: planner_mir_call_count(result) equals `2)  # oracle: both reads survive, so two calls remain`
   - Expected: optimizer.pure_queries_reused equals `0)  # oracle: no read was reused`


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-008
step("prepare MIR query fixtures")
var optimizer = create_collection_opt_pass()
optimizer.admit_collection_runtime_reads(["rt_array_get"])
val overwrite = MirInst(kind: MirInstKind.Copy(LocalId(id: 10), LocalId(id: 3)), span: nil)
val block = planner_mir_block([planner_mir_read("rt_array_get", 10), overwrite, planner_mir_read("rt_array_get", 11)])
step("apply the production MIR query pass")
val result = optimizer.canonicalize_collection_pure_queries_block(block)
expect(planner_mir_call_count(result)).to_equal(2)  # oracle: both reads survive, so two calls remain
expect(optimizer.pure_queries_reused).to_equal(0)  # oracle: no read was reused
```

</details>

#### CP-MIR-06 refuses non-runtime call origin even when runtime read is admitted

- prepare MIR query fixtures with unknown call origin
- apply the production MIR query pass
   - Expected: planner_mir_call_count(result) equals `2)  # oracle: both reads survive, so two calls remain`
   - Expected: optimizer.pure_queries_reused equals `0)  # oracle: no read was reused`


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-008
step("prepare MIR query fixtures with unknown call origin")
var optimizer = create_collection_opt_pass()
optimizer.admit_collection_runtime_reads(["rt_array_get"])
val block = planner_mir_block([
    planner_mir_read_with_origin("rt_array_get", 10, MirCallOrigin.Unknown),
    planner_mir_read_with_origin("rt_array_get", 11, MirCallOrigin.Unknown)
])
step("apply the production MIR query pass")
val result = optimizer.canonicalize_collection_pure_queries_block(block)
expect(planner_mir_call_count(result)).to_equal(2)  # oracle: both reads survive, so two calls remain
expect(optimizer.pure_queries_reused).to_equal(0)  # oracle: no read was reused
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 6 |
| Active scenarios | 6 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-008`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `82a8a7c25c2b4b333f2c8563764cbba54daee674d554d2fbd72a981e52c562c3`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `82a8a7c25c2b4b333f2c8563764cbba54daee674d554d2fbd72a981e52c562c3`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `82a8a7c25c2b4b333f2c8563764cbba54daee674d554d2fbd72a981e52c562c3`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **93/100**; effective score: **93/100**; blockers: **0**.

SSpec documentization score: 93/100
source: 03_system/app/compiler/feature/collection_planner_mir_spec.spl
mirror: doc/06_spec/03_system/app/compiler/feature/collection_planner_mir_spec.md (current)
findings: 4 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=70 coverage=100 maintainability=80
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
03_system/app/compiler/feature/collection_planner_mir_spec.spl:68:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'CP-MIR-01 retains runtime-looking calls without ownership proof' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
03_system/app/compiler/feature/collection_planner_mir_spec.spl:78:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'CP-MIR-02 refuses generic method names even when submitted for admission' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
03_system/app/compiler/feature/collection_planner_mir_spec.spl:89:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'CP-MIR-03 reuses an admitted read with stable inputs and result' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
doc/06_spec/03_system/app/compiler/feature/collection_planner_mir_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, evidence
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
