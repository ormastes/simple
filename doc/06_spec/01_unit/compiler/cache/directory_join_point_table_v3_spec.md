# Inline directory join-point table (PackageInit schema3): budget, write, read

> Purpose: document and pin the inline structural table in

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 14 | 14 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Inline directory join-point table (PackageInit schema3): budget, write, read

Purpose: document and pin the inline structural table in

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/cache/directory_join_point_table_v3_spec.spl` |
| Updated | 2026-12-01 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience

Purpose: document and pin the inline structural table in
`src/compiler/00.common/cache_contract/directory_join_point_table_v3.spl`.
A PackageInit schema3 artifact can carry its directory's join-point facts
inline. Before anything is encoded, `directory_join_point_table_budget_v3`
charges the table against the SAME budget as the containing PackageInit and
refuses any table that is incomplete, non-canonical (unsorted or duplicate
member files, point ids, attributes or child roots), names a point whose owner
is not a member file, uses a non-forward kind, carries a root that is not a
SHA-256 digest, or whose facts key does not recompute.
`directory_join_point_table_put_v3` streams an accepted table and
`directory_join_point_table_read_v3` reads it back through the enclosing
reader, never resetting that reader's counters.

Audience: compiler engineers working on the directory aspect cache
(`aspect_tldr_async_trace_plan.md`, AW-0 coverage gate) and reviewers who
need to know which malformed table is refused and where.

## Operator workflow

1. Run `bin/simple test test/01_unit/compiler/cache/directory_join_point_table_v3_spec.spl`.
2. Measure decision/condition coverage with
   `SIMPLE_EXECUTION_MODE=interpreter SIMPLE_COVERAGE=1 SIMPLE_COVERAGE_OUTPUT=<f> <seed> run <this spec>`
   (doc/07_guide/infra/testing/coverage.md).

## Lifecycle

Research: doc/01_research/local/dir_tldr_aspect.md
Plan: doc/03_plan/compiler/aspect_cache/aspect_tldr_async_trace_plan.md (AW-0)
Architecture: doc/04_architecture/compiler/aspect_dynload/typed_facet_pipeline_2026-08-22.md
Design: doc/05_design/compiler/cache/aspect_tldr_async_trace.md

## Assumptions and preconditions

The caller has already built the facts with `directory_join_point_facts_v1`
(sorted members, points and child roots, sealed facts key) and owns the
PackageInit budget and reader; this table never creates its own, so bytes and
items it charges count against the whole artifact.

## Verification guidance and troubleshooting

A `false` verdict is deliberately unexplained: re-check the facts in the
order the budget walks them (completeness, member order, each point's kind,
owner, id order, attributes, child roots, the three roots, the facts key).
A reader failure carries its reason in `reader.error`; `inline_facts_incomplete`
means the completeness byte was not 1. Recovery is to rebuild the facts from
source, never to patch a stored table.

## Compatibility and limitations

The facts are constructible structural data: this table proves no source
freshness and executes no guard. The final `budget.ok` term of the facts-key
check cannot be false there, because every budget failure before it returns
early; only its key-mismatch outcome is reachable.

Requirement ids: REQ-AOP-JPT3-001 (a canonical complete table is accepted and
round-trips), REQ-AOP-JPT3-002 (a non-canonical or incomplete table is
refused before encoding), REQ-AOP-JPT3-003 (the table shares the enclosing
budget and reader).

## Scenarios

### directory join-point table: an accepted table round-trips

#### accepts a complete canonical table and charges the shared budget

- Charge the canonical two-member, two-point table against a fresh PackageInit budget
- Observe that the table is accepted and that bytes were charged
   - Exec capture: after_step
   - Evidence: execution result verified by 3 expected checks
   - Expected: directory_join_point_table_budget_v3(table(), budget) is true
   - Expected: budget.ok is true
   - Expected: budget.used_bytes > 0 is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-AOP-JPT3-001
step("Charge the canonical two-member, two-point table against a fresh PackageInit budget")
val budget = three_payload_contract_budget_v1()
step("Observe that the table is accepted and that bytes were charged")
expect(directory_join_point_table_budget_v3(table(), budget)).to_equal(true)
expect(budget.ok).to_equal(true)
expect(budget.used_bytes > 0).to_equal(true)
```

</details>

#### writes an accepted table and reads every field back through the enclosing reader

- Stream the accepted table into an empty byte buffer
- Read it back with a reader positioned at the start of the buffer
- Compare every decoded field with the original and check the reader consumed the whole buffer
   - Exec capture: after_step
   - Evidence: execution result verified by 11 expected checks
   - Expected: reader.ok is true
   - Expected: reader.offset equals `bytes.len()`
   - Expected: decoded.scope_id equals `original.scope_id`
   - Expected: decoded.sorted_member_files equals `original.sorted_member_files`
   - Expected: point_ids(decoded) equals `point_ids(original)`
   - Expected: decoded.sorted_join_points[0].attrs equals `original.sorted_join_points[0].attrs`
   - Expected: decoded.sorted_child_roots equals `original.sorted_child_roots`
   - Expected: decoded.complete is true
   - Expected: decoded.negative_root equals `original.negative_root`
   - Expected: decoded.active_guard_root equals `original.active_guard_root`
   - Expected: decoded.facts_key equals `original.facts_key`


<details>
<summary>Executable SSpec</summary>

Runnable source: 19 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-AOP-JPT3-001
val original = table()
step("Stream the accepted table into an empty byte buffer")
val bytes = directory_join_point_table_put_v3([], original)
step("Read it back with a reader positioned at the start of the buffer")
val reader = reader_over(bytes)
val decoded = directory_join_point_table_read_v3(reader)
step("Compare every decoded field with the original and check the reader consumed the whole buffer")
expect(reader.ok).to_equal(true)
expect(reader.offset).to_equal(bytes.len())
expect(decoded.scope_id).to_equal(original.scope_id)
expect(decoded.sorted_member_files).to_equal(original.sorted_member_files)
expect(point_ids(decoded)).to_equal(point_ids(original))
expect(decoded.sorted_join_points[0].attrs).to_equal(original.sorted_join_points[0].attrs)
expect(decoded.sorted_child_roots).to_equal(original.sorted_child_roots)
expect(decoded.complete).to_equal(true)
expect(decoded.negative_root).to_equal(original.negative_root)
expect(decoded.active_guard_root).to_equal(original.active_guard_root)
expect(decoded.facts_key).to_equal(original.facts_key)
```

</details>

#### round-trips an explicitly complete empty table

- Check, write and read back a complete table with no members, points or children
   - Expected: accepts(empty) is true
- Observe the empty table survives as an empty, complete table
   - Exec capture: after_step
   - Evidence: execution result verified by 4 expected checks
   - Expected: reader.ok is true
   - Expected: decoded.sorted_join_points.len() equals `0)  # oracle: the table was written with no points`
   - Expected: decoded.complete is true
   - Expected: decoded.facts_key equals `empty.facts_key`


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-AOP-JPT3-001
val empty = directory_join_point_facts_v1("pkg", [], [], [], true)
step("Check, write and read back a complete table with no members, points or children")
expect(accepts(empty)).to_equal(true)
val reader = reader_over(directory_join_point_table_put_v3([], empty))
val decoded = directory_join_point_table_read_v3(reader)
step("Observe the empty table survives as an empty, complete table")
expect(reader.ok).to_equal(true)
expect(decoded.sorted_join_points.len()).to_equal(0)  # oracle: the table was written with no points
expect(decoded.complete).to_equal(true)
expect(decoded.facts_key).to_equal(empty.facts_key)
```

</details>

### directory join-point table: malformed tables are rejected before encoding

#### rejects an incomplete inventory

- Build the same facts with an incomplete inventory and charge them
- Observe the refusal
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: accepts(incomplete) is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-AOP-JPT3-002
step("Build the same facts with an incomplete inventory and charge them")
val incomplete = directory_join_point_facts_v1("pkg", ["pkg/a.spl"], [point("pkg.a.f", "pkg/a.spl", [])], [], false)
step("Observe the refusal")
expect(accepts(incomplete)).to_equal(false)
```

</details>

#### rejects unsorted, duplicate and empty member file names

- Swap the member order, repeat a member, and use an empty member name
- Observe all three are refused even though each facts key was recomputed
   - Exec capture: after_step
   - Evidence: execution result verified by 3 expected checks
   - Expected: accepts(unsorted) is false
   - Expected: accepts(duplicate) is false
   - Expected: accepts(empty_name) is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-AOP-JPT3-002
val f = table()
step("Swap the member order, repeat a member, and use an empty member name")
val unsorted = resealed(DirectoryJoinPointFactsV1(..f, sorted_member_files: ["pkg/b.spl", "pkg/a.spl"]))
val duplicate = resealed(DirectoryJoinPointFactsV1(..f, sorted_member_files: ["pkg/a.spl", "pkg/a.spl"]))
val empty_name = resealed(DirectoryJoinPointFactsV1(..f, sorted_member_files: [""]))
step("Observe all three are refused even though each facts key was recomputed")
expect(accepts(unsorted)).to_equal(false)
expect(accepts(duplicate)).to_equal(false)
expect(accepts(empty_name)).to_equal(false)
```

</details>

#### rejects a non-forward kind, a foreign owner and an unsorted point list

- Replace the points with an around-kind point, a point owned by a non-member, and a repeated point
- Observe each is refused
   - Exec capture: after_step
   - Evidence: execution result verified by 3 expected checks
   - Expected: accepts(wrong_kind) is false
   - Expected: accepts(foreign) is false
   - Expected: accepts(repeated) is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-AOP-JPT3-002
val f = table()
step("Replace the points with an around-kind point, a point owned by a non-member, and a repeated point")
val around = JoinPointFactV1(..point("pkg.a.f", "pkg/a.spl", []), kind: "around")
val wrong_kind = resealed(DirectoryJoinPointFactsV1(..f, sorted_join_points: [around]))
val foreign = resealed(DirectoryJoinPointFactsV1(..f, sorted_join_points: [point("pkg.z.f", "pkg/z.spl", [])]))
val p = point("pkg.a.f", "pkg/a.spl", [])
val repeated = resealed(DirectoryJoinPointFactsV1(..f, sorted_join_points: [p, p]))
step("Observe each is refused")
expect(accepts(wrong_kind)).to_equal(false)
expect(accepts(foreign)).to_equal(false)
expect(accepts(repeated)).to_equal(false)
```

</details>

#### rejects unsorted attributes and an empty symbol inside a point

- Give one point unsorted attributes and another an empty symbol
- Observe both are refused
   - Exec capture: after_step
   - Evidence: execution result verified by 2 expected checks
   - Expected: accepts(bad_attrs) is false
   - Expected: accepts(empty_symbol) is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-AOP-JPT3-002
val f = table()
step("Give one point unsorted attributes and another an empty symbol")
val bad_attrs = resealed(DirectoryJoinPointFactsV1(..f, sorted_join_points: [point("pkg.a.f", "pkg/a.spl", ["z", "a"])]))
val no_symbol = JoinPointFactV1(..point("pkg.a.f", "pkg/a.spl", []), symbol: "")
val empty_symbol = resealed(DirectoryJoinPointFactsV1(..f, sorted_join_points: [no_symbol]))
step("Observe both are refused")
expect(accepts(bad_attrs)).to_equal(false)
expect(accepts(empty_symbol)).to_equal(false)
```

</details>

#### rejects unsorted child roots and child roots that are not SHA-256 digests

- Reverse two valid child roots, then use a BLAKE3 digest and a bare word as the only child
- Observe the three bad lists are refused and the sorted SHA-256 pair is accepted
   - Exec capture: after_step
   - Evidence: execution result verified by 4 expected checks
   - Expected: accepts(unsorted) is false
   - Expected: accepts(blake) is false
   - Expected: accepts(bare) is false
   - Expected: accepts(sorted) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 16 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-AOP-JPT3-002
val f = table()
val a = child_root("a")
val b = child_root("b")
val low = if a < b: a else: b
val high = if a < b: b else: a
step("Reverse two valid child roots, then use a BLAKE3 digest and a bare word as the only child")
val unsorted = resealed(DirectoryJoinPointFactsV1(..f, sorted_child_roots: [high, low]))
val blake = resealed(DirectoryJoinPointFactsV1(..f, sorted_child_roots: ["blake3:" + sha256_text("c")]))
val bare = resealed(DirectoryJoinPointFactsV1(..f, sorted_child_roots: ["plain"]))
val sorted = resealed(DirectoryJoinPointFactsV1(..f, sorted_child_roots: [low, high]))
step("Observe the three bad lists are refused and the sorted SHA-256 pair is accepted")
expect(accepts(unsorted)).to_equal(false)
expect(accepts(blake)).to_equal(false)
expect(accepts(bare)).to_equal(false)
expect(accepts(sorted)).to_equal(true)
```

</details>

#### rejects an empty or non-SHA-256 root and a facts key that does not recompute

- Blank the negative root, replace the guard root with a BLAKE3 digest, and swap in another table's key
- Observe all three are refused
   - Exec capture: after_step
   - Evidence: execution result verified by 3 expected checks
   - Expected: accepts(no_negative) is false
   - Expected: accepts(blake_guard) is false
   - Expected: accepts(stale_key) is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-AOP-JPT3-002
val f = table()
step("Blank the negative root, replace the guard root with a BLAKE3 digest, and swap in another table's key")
val no_negative = resealed(DirectoryJoinPointFactsV1(..f, negative_root: ""))
val blake_guard = resealed(DirectoryJoinPointFactsV1(..f, active_guard_root: "blake3:" + sha256_text("g")))
val other = directory_join_point_facts_v1("other", [], [], [], true)
val stale_key = DirectoryJoinPointFactsV1(..f, facts_key: other.facts_key)
step("Observe all three are refused")
expect(accepts(no_negative)).to_equal(false)
expect(accepts(blake_guard)).to_equal(false)
expect(accepts(stale_key)).to_equal(false)
```

</details>

### directory join-point table: the enclosing budget and reader are shared

#### fails when the enclosing budget has no items left for the member files

- Charge the table against a budget whose item allowance is already used up
- Observe the refusal and that the shared budget is now failed
   - Exec capture: after_step
   - Evidence: execution result verified by 2 expected checks
   - Expected: directory_join_point_table_budget_v3(table(), budget) is false
   - Expected: budget.ok is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-AOP-JPT3-003
step("Charge the table against a budget whose item allowance is already used up")
val budget = budget_with_items(0)
step("Observe the refusal and that the shared budget is now failed")
expect(directory_join_point_table_budget_v3(table(), budget)).to_equal(false)
expect(budget.ok).to_equal(false)
```

</details>

#### fails when the members fit but the join points exceed the remaining items

- Leave exactly enough items for the two member files and none for the two points
- Observe the refusal at the point count
   - Exec capture: after_step
   - Evidence: execution result verified by 2 expected checks
   - Expected: directory_join_point_table_budget_v3(table(), budget) is false
   - Expected: budget.ok is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-AOP-JPT3-003
step("Leave exactly enough items for the two member files and none for the two points")
val budget = budget_with_items(2)
step("Observe the refusal at the point count")
expect(directory_join_point_table_budget_v3(table(), budget)).to_equal(false)
expect(budget.ok).to_equal(false)
```

</details>

#### fails when the byte allowance runs out at a point's owner file

- Leave bytes for everything up to the point's attribute list plus two, so the owner name cannot fit
- Observe the refusal after the attributes were charged
   - Exec capture: after_step
   - Evidence: execution result verified by 3 expected checks
   - Expected: directory_join_point_table_budget_v3(one, budget) is false
   - Expected: budget.ok is false
   - Expected: budget.used_bytes equals `59)  # oracle: the byte sum above, charged before the owner name`


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-AOP-JPT3-003
val one = directory_join_point_facts_v1("pkg", ["pkg/a.spl"], [point("pkg.a.f", "pkg/a.spl", [])], [], true)
step("Leave bytes for everything up to the point's attribute list plus two, so the owner name cannot fit")
val full = three_payload_contract_budget_v1()
# oracle: scope (4+3) + member list (4 + 4+9) + point count 4 + id (4+7) + kind (4+7) + symbol (4+1) + attrs 4 = 59
val budget = ThreePayloadContractBudgetV1(remaining_bytes: 61, remaining_items: full.remaining_items, used_bytes: 0, ok: true)
step("Observe the refusal after the attributes were charged")
expect(directory_join_point_table_budget_v3(one, budget)).to_equal(false)
expect(budget.ok).to_equal(false)
expect(budget.used_bytes).to_equal(59)  # oracle: the byte sum above, charged before the owner name
```

</details>

#### stops reading points when the buffer ends inside a point

- Cut the buffer three bytes into the first join point
- Observe the reader is failed and no partial point was kept
   - Exec capture: after_step
   - Evidence: execution result verified by 2 expected checks
   - Expected: reader.ok is false
   - Expected: decoded.sorted_join_points.len() equals `0)  # oracle: the only point started was truncated`


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-AOP-JPT3-003
val f = table()
val full = directory_join_point_table_put_v3([], f)
step("Cut the buffer three bytes into the first join point")
var prefix = three_payload_contract_put_text_v1([], f.scope_id)
prefix = three_payload_contract_put_texts_v1(prefix, f.sorted_member_files)
prefix = wire_put_u32(prefix, f.sorted_join_points.len())
val cut = full[0..prefix.len() + 3]
val reader = reader_over(cut)
val decoded = directory_join_point_table_read_v3(reader)
step("Observe the reader is failed and no partial point was kept")
expect(reader.ok).to_equal(false)
expect(decoded.sorted_join_points.len()).to_equal(0)  # oracle: the only point started was truncated
```

</details>

#### rejects a table whose completeness byte is not 1

- Write an empty table by hand with completeness byte 0
- Observe the reader rejects it as incomplete
   - Exec capture: after_step
   - Evidence: execution result verified by 3 expected checks
   - Expected: reader.ok is false
   - Expected: reader.error equals `inline_facts_incomplete`
   - Expected: decoded.complete is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 17 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-AOP-JPT3-003
val f = directory_join_point_facts_v1("pkg", [], [], [], true)
step("Write an empty table by hand with completeness byte 0")
var bytes = three_payload_contract_put_text_v1([], f.scope_id)
bytes = three_payload_contract_put_texts_v1(bytes, f.sorted_member_files)
bytes = wire_put_u32(bytes, 0)
bytes = three_payload_contract_put_texts_v1(bytes, f.sorted_child_roots)
bytes = wire_put_u8(bytes, 0)
bytes = three_payload_contract_put_text_v1(bytes, f.negative_root)
bytes = three_payload_contract_put_text_v1(bytes, f.active_guard_root)
bytes = three_payload_contract_put_text_v1(bytes, f.facts_key)
val reader = reader_over(bytes)
val decoded = directory_join_point_table_read_v3(reader)
step("Observe the reader rejects it as incomplete")
expect(reader.ok).to_equal(false)
expect(reader.error).to_equal("inline_facts_incomplete")
expect(decoded.complete).to_equal(false)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 14 |
| Active scenarios | 14 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-AOP-JPT3-001`
- `REQ-AOP-JPT3-002`
- `REQ-AOP-JPT3-003`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `099d7be2e67e9c65c095da0d13580ad20e3afb601549ca6f2023602b5c1a5f5b`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `099d7be2e67e9c65c095da0d13580ad20e3afb601549ca6f2023602b5c1a5f5b`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `099d7be2e67e9c65c095da0d13580ad20e3afb601549ca6f2023602b5c1a5f5b`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **100/100**; effective score: **100/100**; blockers: **0**.

SSpec documentization score: 100/100
source: 01_unit/compiler/cache/directory_join_point_table_v3_spec.spl
mirror: doc/06_spec/01_unit/compiler/cache/directory_join_point_table_v3_spec.md (current)
findings: 0 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=100 coverage=100 maintainability=100
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
<!-- sspec-maintain:scorecard:end -->
