# Incremental rebuild plan: what to recompile and whether to relink

> Purpose: document and pin `src/compiler/80.driver/cache/incremental_rebuild_plan_v1.spl`.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 13 | 13 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Incremental rebuild plan: what to recompile and whether to relink

Purpose: document and pin `src/compiler/80.driver/cache/incremental_rebuild_plan_v1.spl`.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/cache/incremental_rebuild_plan_v1_spec.spl` |
| Updated | 2026-12-01 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience

Purpose: document and pin `src/compiler/80.driver/cache/incremental_rebuild_plan_v1.spl`.
A module is recompiled when its source changed, when an import's TLDR
interface digest changed (or is unknown), or when a pointcut change alters
the woven code of a file it owns. The link step relinks only when an object
digest changed; when every object is byte-identical and the cached output
exists, the cached output is placed as-is.

Scope: `incremental_rebuild_plan_v1`, `pointcut_affected_files_v1` and
`incremental_link_decision_v1`. Pointcut matching itself is pinned by
`aspect_match_shard_v1_spec.spl`.

Audience: compiler engineers working on incremental builds and the aspect
cache, and reviewers checking that an edit never under-invalidates.

## Assumptions and preconditions

Digests are opaque; the empty string means "unknown" and always widens the
plan. Pointcut changes carry both directory inventories, both match shards
(computed from those inventories) and both apply-key maps.

## Operator workflow

1. Run `bin/simple test test/01_unit/compiler/cache/incremental_rebuild_plan_v1_spec.spl`.
2. Measure decision/condition coverage with
   `SIMPLE_EXECUTION_MODE=interpreter SIMPLE_COVERAGE=1 SIMPLE_COVERAGE_OUTPUT=<f> <seed> run <this spec>`
   (doc/07_guide/infra/testing/coverage.md).

## Lifecycle

Research: doc/01_research/local/dir_tldr_aspect.md
Plan: doc/03_plan/compiler/aspect_cache/aspect_tldr_async_trace_plan.md (AW-0)
Architecture: doc/04_architecture/compiler/aspect_dynload/typed_facet_pipeline_2026-08-22.md
Design: doc/05_design/compiler/cache/aspect_tldr_async_trace.md

## Compatibility and limitations

Unsupported: partial knowledge. An incomplete inventory, an incomplete
shard or a changed guard root makes a pointcut change inexact, and then
every member file of both inventories is recompiled.

## Verification guidance and troubleshooting

`plan.reasons` records `<path>\0<reason>` for every recompiled module
(`changed-source`, `unknown-import:<dep>`, `iface:<dep>`, `pointcut`). If a
module is rebuilt unexpectedly, read its reason first; recovery from an
over-wide plan is to supply the missing digest, never to drop the module.

Requirement ids: REQ-INC-PLAN-001 (source and interface cascade),
REQ-INC-PLAN-002 (pointcut-affected owners), REQ-INC-PLAN-003 (link decision).

## Scenarios

### incremental rebuild plan: source and interface cascade

#### recompiles only changed sources and importers of a changed TLDR interface

- Plan a build where a.spl changed its source and interface, b imports a, c imports b, d is independent
- Observe only a and its direct importer b are recompiled
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: plan.recompile equals `["a.spl", "b.spl"]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-INC-PLAN-001
step("Plan a build where a.spl changed its source and interface, b imports a, c imports b, d is independent")
val mods = [m("a.spl", "s1", "s2", [], "i1", "i2"),
    m("b.spl", "s1", "s1", ["a.spl"], "j", "j"),
    m("c.spl", "s1", "s1", ["b.spl"], "k", "k"),
    m("d.spl", "s1", "s1", [], "l", "l")]
val plan = incremental_rebuild_plan_v1(mods, [])
step("Observe only a and its direct importer b are recompiled")
expect(plan.recompile).to_equal(["a.spl", "b.spl"])
```

</details>

#### stops the cascade when a changed source keeps its interface digest

- Plan a build where a.spl changed its source but kept its interface
- Observe the importer is not recompiled
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: incremental_rebuild_plan_v1(mods, []).recompile equals `["a.spl"]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-INC-PLAN-001
step("Plan a build where a.spl changed its source but kept its interface")
val mods = [m("a.spl", "s1", "s2", [], "i1", "i1"), m("b.spl", "s1", "s1", ["a.spl"], "j", "j")]
step("Observe the importer is not recompiled")
expect(incremental_rebuild_plan_v1(mods, []).recompile).to_equal(["a.spl"])
```

</details>

#### widens on an unknown import or unknown interface digest

- Plan a build with an import of a missing module and an import whose interface digest is unknown
- Observe both importers are recompiled
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: incremental_rebuild_plan_v1(mods, []).recompile equals `["b.spl", "c.spl"]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-INC-PLAN-001
step("Plan a build with an import of a missing module and an import whose interface digest is unknown")
val mods = [m("b.spl", "s1", "s1", ["gone.spl"], "j", "j"),
    m("c.spl", "s1", "s1", ["e.spl"], "k", "k"), m("e.spl", "s1", "s1", [], "", "")]
step("Observe both importers are recompiled")
expect(incremental_rebuild_plan_v1(mods, []).recompile).to_equal(["b.spl", "c.spl"])
```

</details>

#### treats an unknown source digest as changed and records a reason per module

- Plan a build where one module has no old source digest and one has no new source digest
- Observe both unknown-source modules and the importer of an unknown new interface are rebuilt with their reasons
   - Exec capture: after_step
   - Evidence: execution result verified by 2 expected checks
   - Expected: plan.recompile equals `["p.spl", "q.spl", "s.spl"]`
   - Expected: plan.reasons.len() equals `3)  # oracle: one reason per recompiled module`


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-INC-PLAN-001
step("Plan a build where one module has no old source digest and one has no new source digest")
val mods = [m("p.spl", "", "s1", [], "i", "i"), m("q.spl", "s1", "", [], "j", "j"),
    m("r.spl", "s1", "s1", ["q.spl"], "k", "k"), m("s.spl", "s1", "s1", ["t.spl"], "l", "l"),
    m("t.spl", "s1", "s1", [], "x", "")]
val plan = incremental_rebuild_plan_v1(mods, [])
step("Observe both unknown-source modules and the importer of an unknown new interface are rebuilt with their reasons")
expect(plan.recompile).to_equal(["p.spl", "q.spl", "s.spl"])
expect(plan.reasons).to_contain("p.spl\u0000changed-source")
expect(plan.reasons).to_contain("s.spl\u0000iface:t.spl")
expect(plan.reasons.len()).to_equal(3)  # oracle: one reason per recompiled module
```

</details>

### incremental rebuild plan: pointcut-affected owners

#### adds the owner files of newly matched pointcut join points

- Give foo the logged attribute so attr(logged) newly matches it, then plan
- Observe only foo's owner file is affected and recompiled
   - Exec capture: after_step
   - Evidence: execution result verified by 2 expected checks
   - Expected: plan.pointcut_affected equals `["a/x.spl"]`
   - Expected: plan.recompile equals `["a/x.spl"]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-INC-PLAN-002
step("Give foo the logged attribute so attr(logged) newly matches it, then plan")
val old_pts = [jp("a/x.spl", "foo", []), jp("a/y.spl", "bar", [])]
val new_pts = [jp("a/x.spl", "foo", ["logged"]), jp("a/y.spl", "bar", [])]
val mods = [m("a/x.spl", "s1", "s1", [], "i", "i"), m("a/y.spl", "s1", "s1", [], "j", "j")]
val plan = incremental_rebuild_plan_v1(mods, [change(old_pts, new_pts, true, true)])
step("Observe only foo's owner file is affected and recompiled")
expect(plan.pointcut_affected).to_equal(["a/x.spl"])
expect(plan.recompile).to_equal(["a/x.spl"])
```

</details>

#### an unchanged directory contributes nothing

- Compare a directory with itself
- Observe no file is affected
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: pointcut_affected_files_v1([change(pts, pts, true, true)]) equals `[]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-INC-PLAN-002
step("Compare a directory with itself")
val pts = [jp("a/x.spl", "foo", ["logged"])]
step("Observe no file is affected")
expect(pointcut_affected_files_v1([change(pts, pts, true, true)])).to_equal([])
```

</details>

#### a GuardIdV1 guard flip invalidates every member file of the directory

- Flip the active guard between the two inventories
- Observe every member file is affected
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: pointcut_affected_files_v1([change(pts, pts, true, false)]) equals `["a/x.spl", "a/y.spl"]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-INC-PLAN-002
step("Flip the active guard between the two inventories")
val pts = [jp("a/x.spl", "foo", ["logged"])]
step("Observe every member file is affected")
expect(pointcut_affected_files_v1([change(pts, pts, true, false)])).to_equal(["a/x.spl", "a/y.spl"])
```

</details>

#### an incomplete inventory invalidates every member file of the directory

- Mark the new inventory incomplete and compare
- Observe every member file is affected
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: pointcut_affected_files_v1([c]) equals `["a/x.spl", "a/y.spl"]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-INC-PLAN-002
step("Mark the new inventory incomplete and compare")
val pts = [jp("a/x.spl", "foo", ["logged"])]
val sel = pointcut_selector_parse_v1("attr(logged)")
val of = facts(pts, true)
val nf = facts_of(pts, true, false)
val c = PointcutDirChangeV1(old_facts: of, new_facts: nf, old_shard: pointcut_match_shard_compute_v1(sel, of),
    new_shard: pointcut_match_shard_compute_v1(sel, nf), old_apply: {}, new_apply: {})
step("Observe every member file is affected")
expect(pointcut_affected_files_v1([c])).to_equal(["a/x.spl", "a/y.spl"])
```

</details>

#### reweaves the owner when an apply key changes, is added, or names another point

- Compare the same match with a changed apply key, a newly present key, and a key for a different point
- Observe each edit affects foo's owner and identical apply keys affect nothing
   - Exec capture: after_step
   - Evidence: execution result verified by 4 expected checks
   - Expected: pointcut_affected_files_v1([changed]) equals `["a/x.spl"]`
   - Expected: pointcut_affected_files_v1([added]) equals `["a/x.spl"]`
   - Expected: pointcut_affected_files_v1([other]) equals `["a/x.spl"]`
   - Expected: pointcut_affected_files_v1([same]) equals `[]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-INC-PLAN-002
val pts = [jp("a/x.spl", "foo", ["logged"])]
val id = "a/x.spl::foo"
step("Compare the same match with a changed apply key, a newly present key, and a key for a different point")
val changed = applied(pts, pts, {id: "k1"}, {id: "k2"})
val added = applied(pts, pts, {}, {id: "k1"})
val other = applied(pts, pts, {id: "k1"}, {"a/y.spl::bar": "k1"})
val same = applied(pts, pts, {id: "k1"}, {id: "k1"})
step("Observe each edit affects foo's owner and identical apply keys affect nothing")
expect(pointcut_affected_files_v1([changed])).to_equal(["a/x.spl"])
expect(pointcut_affected_files_v1([added])).to_equal(["a/x.spl"])
expect(pointcut_affected_files_v1([other])).to_equal(["a/x.spl"])
expect(pointcut_affected_files_v1([same])).to_equal([])
```

</details>

#### drops a removed match whose id no inventory owns and de-duplicates owners

- Pair a shard that matched a ghost point with an inventory that never listed it, plus a duplicate change
- Observe the unowned id contributes no file and a repeated owner is listed once
   - Exec capture: after_step
   - Evidence: execution result verified by 2 expected checks
   - Expected: pointcut_affected_files_v1([c]) equals `[]`
   - Expected: pointcut_affected_files_v1([twice, twice]) equals `["a/x.spl"]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-INC-PLAN-002
step("Pair a shard that matched a ghost point with an inventory that never listed it, plus a duplicate change")
val sel = pointcut_selector_parse_v1("attr(logged)")
val ghost = facts([jp("a/x.spl", "ghost", ["logged"])], true)
val plain = facts([jp("a/x.spl", "foo", [])], true)
val c = PointcutDirChangeV1(old_facts: plain, new_facts: plain,
    old_shard: pointcut_match_shard_compute_v1(sel, ghost),
    new_shard: pointcut_match_shard_compute_v1(sel, plain), old_apply: {}, new_apply: {})
val pts = [jp("a/x.spl", "foo", ["logged"])]
val twice = applied(pts, pts, {"a/x.spl::foo": "k1"}, {"a/x.spl::foo": "k2"})
step("Observe the unowned id contributes no file and a repeated owner is listed once")
expect(pointcut_affected_files_v1([c])).to_equal([])
expect(pointcut_affected_files_v1([twice, twice])).to_equal(["a/x.spl"])
```

</details>

### incremental link decision

#### places the cached output when every object hash is unchanged

- Decide the link for one unchanged object with the cached output present
- Observe no relink and the cached output is placed
   - Exec capture: after_step
   - Evidence: execution result verified by 2 expected checks
   - Expected: d.relink is false
   - Expected: d.place_cached is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-INC-PLAN-003
step("Decide the link for one unchanged object with the cached output present")
val d = incremental_link_decision_v1([obj("a.o", "h1", "h1")], true)
step("Observe no relink and the cached output is placed")
expect(d.relink).to_equal(false)
expect(d.place_cached).to_equal(true)
```

</details>

#### relinks when an object changed, appeared, or the cached output is missing

- Decide the link with the cached output missing, then with a changed and a new object
- Observe both relink and the changed objects are listed sorted
   - Exec capture: after_step
   - Evidence: execution result verified by 3 expected checks
   - Expected: missing.relink is true
   - Expected: d.relink is true
   - Expected: d.changed_objects equals `["a.o", "b.o"]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-INC-PLAN-003
step("Decide the link with the cached output missing, then with a changed and a new object")
val missing = incremental_link_decision_v1([obj("a.o", "h1", "h1")], false)
val d = incremental_link_decision_v1([obj("b.o", "", "h3"), obj("a.o", "h1", "h2")], true)
step("Observe both relink and the changed objects are listed sorted")
expect(missing.relink).to_equal(true)
expect(d.relink).to_equal(true)
expect(d.changed_objects).to_equal(["a.o", "b.o"])
```

</details>

#### relinks an empty object set and a removed object

- Decide the link for no objects, and for one object whose new digest is gone
- Observe nothing is placed from cache in either case
   - Exec capture: after_step
   - Evidence: execution result verified by 3 expected checks
   - Expected: empty.relink is true
   - Expected: empty.place_cached is false
   - Expected: removed.changed_objects equals `["a.o"]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-INC-PLAN-003
step("Decide the link for no objects, and for one object whose new digest is gone")
val empty = incremental_link_decision_v1([], true)
val removed = incremental_link_decision_v1([obj("a.o", "h1", "")], true)
step("Observe nothing is placed from cache in either case")
expect(empty.relink).to_equal(true)
expect(empty.place_cached).to_equal(false)
expect(removed.changed_objects).to_equal(["a.o"])
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 13 |
| Active scenarios | 13 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-INC-PLAN-001`
- `REQ-INC-PLAN-002`
- `REQ-INC-PLAN-003`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `9aec5c241ece4647641d09267b374180e60f210d7385558374a81a4a67597293`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `9aec5c241ece4647641d09267b374180e60f210d7385558374a81a4a67597293`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `9aec5c241ece4647641d09267b374180e60f210d7385558374a81a4a67597293`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **100/100**; effective score: **100/100**; blockers: **0**.

SSpec documentization score: 100/100
source: 01_unit/compiler/cache/incremental_rebuild_plan_v1_spec.spl
mirror: doc/06_spec/01_unit/compiler/cache/incremental_rebuild_plan_v1_spec.md (current)
findings: 0 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=100 coverage=100 maintainability=100
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
<!-- sspec-maintain:scorecard:end -->
