# AOP match-cache driver: forward weave over per-directory pointcut shards

> Purpose: document and pin `src/compiler/80.driver/cache/aop_match_cache_driver_v1.spl`

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 17 | 17 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# AOP match-cache driver: forward weave over per-directory pointcut shards

Purpose: document and pin `src/compiler/80.driver/cache/aop_match_cache_driver_v1.spl`

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/driver/aop_match_cache_driver_v1_spec.spl` |
| Updated | 2026-12-01 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience

Purpose: document and pin `src/compiler/80.driver/cache/aop_match_cache_driver_v1.spl`
(P4/P6 of the generic AOP semantic cache plan). The real forward weave groups
HIR modules into per-directory join-point inventories, acquires one pointcut
match shard per (selector, directory) from a persistent cache with
single-flight production, and visits only the modules that own a matched
join point. Anything it cannot prove complete falls back to visiting every
module, which is the legacy result.

Scope: directory facts from HIR, the weave loop (live facts and captured
snapshots), the bounded selector-plan table, the snapshot structural check,
and the plugin / builtin-provider match acquisition.

Audience: compiler engineers working on the aspect cache and reviewers
checking that a cached weave never weaves less than the legacy path.

## Assumptions and preconditions

Fixtures are lowered from real source. Guard evaluation reads module
sources; `state.sources` supplies them in memory, and a module missing from
that map is read from its path. Snapshot digests must be 64-hex sha256
values.

## Operator workflow

1. Run `bin/simple test test/01_unit/compiler/driver/aop_match_cache_driver_v1_spec.spl`.
2. Measure decision/condition coverage with
   `SIMPLE_EXECUTION_MODE=interpreter SIMPLE_COVERAGE=1 SIMPLE_COVERAGE_OUTPUT=<f> <seed> run <this spec>`
   (doc/07_guide/infra/testing/coverage.md).

## Lifecycle

Research: doc/01_research/local/dir_tldr_aspect.md
Plan: doc/03_plan/compiler/cache/generic_aop_macro_semantic_cache_plan_2026-10-24.md (section 5)
Architecture: doc/04_architecture/compiler/aspect_dynload/typed_facet_pipeline_2026-08-22.md
Design: doc/05_design/compiler/cache/aspect_tldr_async_trace.md

## Compatibility and limitations

Unsupported: partial knowledge. An unevaluable guard, an incomplete
inventory, a snapshot set that does not cover every module exactly once, or
a snapshot without executing-image identity makes the weave fall back to
every module. An unsupported selector is refused by the plugin path.

## Verification guidance and troubleshooting

`state.shard_hits`, `state.shard_misses` and `state.fallbacks` are the
evidence. If a weave count differs from the legacy `weave_forward_advice`
result, check `fallbacks` first: zero fallbacks with a lower count means a
shard dropped a match. Recovery is to clear the state (a fresh
`AopMatchDriverStateV1.create()`), which rebuilds every shard.

Requirement ids: REQ-AOP-MATCHDRV-001 (directory facts), REQ-AOP-MATCHDRV-002
(cached weave and fallback), REQ-AOP-MATCHDRV-003 (selector plans),
REQ-AOP-MATCHDRV-004 (snapshot and plugin acquisition).

## Scenarios

### AOP match-cache driver: directory facts

#### builds one complete facts shard per directory

- Build directory facts for two modules in two directories
- Observe two complete directories
   - Exec capture: after_step
   - Evidence: execution result verified by 2 expected checks
   - Expected: dirs.len() equals `2)  # oracle: a/ and b/`
   - Expected: complete equals `2)  # oracle: no guard directive is unevaluable`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-AOP-MATCHDRV-001
step("Build directory facts for two modules in two directories")
val dirs = aop_directory_facts_from_hir_v1(modules_with(ADVICE_V1, OTHER), no_guards())
var complete = 0
for d in dirs:
    if d.complete: complete = complete + 1
step("Observe two complete directories")
expect(dirs.len()).to_equal(2)  # oracle: a/ and b/
expect(complete).to_equal(2)  # oracle: no guard directive is unevaluable
```

</details>

#### carries function attributes into facts so attr(...) selectors match

- Build facts for a module with two @logged functions, one of them a forwarder
- Observe only the @logged forwarder matches
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: r.sorted_matching_ids equals `["am_c::sv_view"]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-AOP-MATCHDRV-001
step("Build facts for a module with two @logged functions, one of them a forwarder")
val src = "@logged\nfn sv_impl(n: i64) -> i64:\n    n\n\n@logged\nfn sv_view(n: i64) -> i64:\n    sv_impl(n)\n\nfn plain_view(n: i64) -> i64:\n    sv_impl(n)\n"
val m: Dict<text, HirModule> = {"am_c": lower(src, "c/am_c.spl", "am_c")}
val dirs = aop_directory_facts_from_hir_v1(m, no_guards())
val r = pointcut_match_shard_compute_v1(pointcut_selector_parse_v1("attr(logged)"), dirs[0])
step("Observe only the @logged forwarder matches")
expect(r.sorted_matching_ids).to_equal(["am_c::sv_view"])
```

</details>

#### a real @when flip changes only that directory's guard root

- Build facts with b/'s guard on, then off
- Observe every directory stays complete and exactly one facts key changes
   - Exec capture: after_step
   - Evidence: execution result verified by 2 expected checks
   - Expected: complete equals `2)  # oracle: both guards are evaluable`
   - Expected: changed equals `1)  # oracle: only b/ holds the flipped guard`


<details>
<summary>Executable SSpec</summary>

Runnable source: 16 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-AOP-MATCHDRV-001
step("Build facts with b/'s guard on, then off")
val m = modules_with(ADVICE_V1, OTHER)
val on_src = "@when(true):\nfn g():\n    pass\n@end\n"
val off_src = "@when(false):\nfn g():\n    pass\n@end\n"
val on = aop_directory_facts_from_hir_v1(m, {"a/am_a.spl": "", "b/am_b.spl": on_src})
val off = aop_directory_facts_from_hir_v1(m, {"a/am_a.spl": "", "b/am_b.spl": off_src})
var changed = 0
var complete = 0
for i in 0..on.len():
    if on[i].complete: complete = complete + 1
    if on[i].facts_key != off[i].facts_key:
        changed = changed + 1
step("Observe every directory stays complete and exactly one facts key changes")
expect(complete).to_equal(2)  # oracle: both guards are evaluable
expect(changed).to_equal(1)  # oracle: only b/ holds the flipped guard
```

</details>

#### an unevaluable or unreadable guard source makes its directory incomplete

- Build facts with an unknown @when atom in a/, then with no in-memory sources at all
- Observe one incomplete directory for the bad atom and two for the unreadable fixture paths
   - Exec capture: after_step
   - Evidence: execution result verified by 2 expected checks
   - Expected: bad_incomplete equals `1)  # oracle: only a/ has the unknown atom`
   - Expected: unread_incomplete equals `2)  # oracle: neither fixture path exists on disk`


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-AOP-MATCHDRV-001
step("Build facts with an unknown @when atom in a/, then with no in-memory sources at all")
val bad = aop_directory_facts_from_hir_v1(modules_with(ADVICE_V1, OTHER),
    {"a/am_a.spl": "@when(no_such_atom_xyz):\nfn g():\n    pass\n@end\n", "b/am_b.spl": ""})
val unread = aop_directory_facts_from_hir_v1(modules_with(ADVICE_V1, OTHER), {})
var bad_incomplete = 0
for d in bad:
    if not d.complete: bad_incomplete = bad_incomplete + 1
var unread_incomplete = 0
for d in unread:
    if not d.complete: unread_incomplete = unread_incomplete + 1
step("Observe one incomplete directory for the bad atom and two for the unreadable fixture paths")
expect(bad_incomplete).to_equal(1)  # oracle: only a/ has the unknown atom
expect(unread_incomplete).to_equal(2)  # oracle: neither fixture path exists on disk
```

</details>

#### groups modules whose paths have no directory under one empty scope

- Build facts for two modules lowered from bare file names
- Observe one directory with the empty scope id holding both files
   - Exec capture: after_step
   - Evidence: execution result verified by 3 expected checks
   - Expected: dirs.len() equals `1)  # oracle: both modules share the empty directory`
   - Expected: dirs[0].scope_id equals ``
   - Expected: dirs[0].sorted_member_files.len() equals `2)  # oracle: am_flat.spl and am_flat2.spl`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-AOP-MATCHDRV-001
step("Build facts for two modules lowered from bare file names")
val m: Dict<text, HirModule> = {"am_flat": lower(FORWARDER, "am_flat.spl", "am_flat"),
    "am_flat2": lower(OTHER, "am_flat2.spl", "am_flat2")}
val dirs = aop_directory_facts_from_hir_v1(m, {"am_flat.spl": "", "am_flat2.spl": ""})
step("Observe one directory with the empty scope id holding both files")
expect(dirs.len()).to_equal(1)  # oracle: both modules share the empty directory
expect(dirs[0].scope_id).to_equal("")
expect(dirs[0].sorted_member_files.len()).to_equal(2)  # oracle: am_flat.spl and am_flat2.spl
```

</details>

### AOP match-cache driver: cached weave and fallback

#### weaves like the legacy path and reuses shards on an advice-body edit

- Weave once, then weave again after editing only the advice body
- Observe the second weave hits every shard
   - Exec capture: after_step
   - Evidence: execution result verified by 8 expected checks
   - Expected: diagnostics.len() equals `0)  # oracle: all obligations are declared`
   - Expected: first equals `1)  # oracle: one forwarder named submit_view`
   - Expected: misses_after_first equals `2)  # oracle: one shard per directory, all cold`
   - Expected: hits_after_first equals `0)  # oracle: the cache started empty`
   - Expected: second equals `1)  # oracle: same forwarder, same claim`
   - Expected: state.shard_misses equals `2)  # oracle: directory facts and selector are unchanged`
   - Expected: state.shard_hits equals `2)  # oracle: both shards reused`
   - Expected: state.fallbacks equals `0)  # oracle: every directory is complete`


<details>
<summary>Executable SSpec</summary>

Runnable source: 18 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-AOP-MATCHDRV-002
step("Weave once, then weave again after editing only the advice body")
val state = ready_state()
val m1 = modules_with(ADVICE_V1, OTHER)
val diagnostics = validate_aspect_contracts(m1)
val first = aop_weave_with_match_cache_v1(state, m1)
val misses_after_first = state.shard_misses
val hits_after_first = state.shard_hits
val second = aop_weave_with_match_cache_v1(state, modules_with(ADVICE_V2, OTHER))
step("Observe the second weave hits every shard")
expect(diagnostics.len()).to_equal(0)  # oracle: all obligations are declared
expect(first).to_equal(1)  # oracle: one forwarder named submit_view
expect(misses_after_first).to_equal(2)  # oracle: one shard per directory, all cold
expect(hits_after_first).to_equal(0)  # oracle: the cache started empty
expect(second).to_equal(1)  # oracle: same forwarder, same claim
expect(state.shard_misses).to_equal(2)  # oracle: directory facts and selector are unchanged
expect(state.shard_hits).to_equal(2)  # oracle: both shards reused
expect(state.fallbacks).to_equal(0)  # oracle: every directory is complete
```

</details>

#### a new matching forwarder in one directory misses only that shard

- Weave, then add a second submit_view forwarder in b/ and weave again
- Observe a/ hits, b/ misses, and both forwarders are woven
   - Exec capture: after_step
   - Evidence: execution result verified by 4 expected checks
   - Expected: first equals `1)  # oracle: one forwarder before the edit`
   - Expected: grown equals `2)  # oracle: a/ and b/ each own one submit_view`
   - Expected: state.shard_hits equals `1)  # oracle: a/ is unchanged`
   - Expected: state.shard_misses equals `3)  # oracle: two cold shards plus b/'s new facts`


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-AOP-MATCHDRV-002
step("Weave, then add a second submit_view forwarder in b/ and weave again")
val state = ready_state()
val first = aop_weave_with_match_cache_v1(state, modules_with(ADVICE_V1, OTHER))
val grown = aop_weave_with_match_cache_v1(state, modules_with(ADVICE_V1, OTHER + "\n" + FORWARDER))
step("Observe a/ hits, b/ misses, and both forwarders are woven")
expect(first).to_equal(1)  # oracle: one forwarder before the edit
expect(grown).to_equal(2)  # oracle: a/ and b/ each own one submit_view
expect(state.shard_hits).to_equal(1)  # oracle: a/ is unchanged
expect(state.shard_misses).to_equal(3)  # oracle: two cold shards plus b/'s new facts
```

</details>

#### an unevaluable @when makes the directory incomplete so the weave falls back

- Weave with an unknown @when atom in a/
- Observe the weave still fires and records one fallback
   - Exec capture: after_step
   - Evidence: execution result verified by 2 expected checks
   - Expected: woven equals `1)  # oracle: fallback visits every module, legacy result`
   - Expected: state.fallbacks equals `1)  # oracle: a/'s shard is not cacheable`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-AOP-MATCHDRV-002
step("Weave with an unknown @when atom in a/")
val state = AopMatchDriverStateV1.create()
state.sources = {"a/am_a.spl": "@when(no_such_atom_xyz):\nfn g():\n    pass\n@end\n", "b/am_b.spl": ""}
val woven = aop_weave_with_match_cache_v1(state, modules_with(ADVICE_V1, OTHER))
step("Observe the weave still fires and records one fallback")
expect(woven).to_equal(1)  # oracle: fallback visits every module, legacy result
expect(state.fallbacks).to_equal(1)  # oracle: a/'s shard is not cacheable
```

</details>

#### does nothing when no forward advice is registered

- Weave modules that declare no advice
- Observe no weave and no shard acquisition
   - Exec capture: after_step
   - Evidence: execution result verified by 2 expected checks
   - Expected: woven equals `0)  # oracle: no claims`
   - Expected: state.shard_misses equals `0)  # oracle: the loop returns before building facts`


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-AOP-MATCHDRV-002
step("Weave modules that declare no advice")
val state = ready_state()
val woven = aop_weave_with_match_cache_v1(state, {"am_b": lower(OTHER, "b/am_b.spl", "am_b")})
step("Observe no weave and no shard acquisition")
expect(woven).to_equal(0)  # oracle: no claims
expect(state.shard_misses).to_equal(0)  # oracle: the loop returns before building facts
```

</details>

### AOP match-cache driver: selector plans

#### rejects a non-positive plan capacity

- Create driver state with capacity 0 and with capacity 1
- Observe 0 is refused and 1 is accepted
   - Exec capture: after_step
   - Evidence: execution result verified by 3 expected checks
   - Expected: zero.is_err() is true
   - Expected: zero.unwrap_err() equals `selector-plan-capacity-invalid`
   - Expected: one.is_ok() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-AOP-MATCHDRV-003
step("Create driver state with capacity 0 and with capacity 1")
val zero = AopMatchDriverStateV1.create_with_selector_capacity(0)
val one = AopMatchDriverStateV1.create_with_selector_capacity(1)
step("Observe 0 is refused and 1 is accepted")
expect(zero.is_err()).to_equal(true)
expect(zero.unwrap_err()).to_equal("selector-plan-capacity-invalid")
expect(one.is_ok()).to_equal(true)
```

</details>

#### reuses an exact plan, keeps the first spelling of an alias, and evicts the oldest at capacity

- Acquire a selector twice, then a whitespace alias of it
- With capacity 1, acquire two different selectors
- Observe one exact hit, a canonical alias, and one eviction
   - Exec capture: after_step
   - Evidence: execution result verified by 6 expected checks
   - Expected: again.selector_digest equals `first.selector_digest`
   - Expected: state.selector_plan_hits equals `1)  # oracle: the second exact spelling`
   - Expected: state.selector_parse_count equals `2)  # oracle: the alias is a new key and is parsed`
   - Expected: alias.source equals `submit_view`
   - Expected: small.selector_plan_evictions equals `1)  # oracle: the second insert exceeds capacity 1`
   - Expected: small.selector_plan_keys.len() equals `1)  # oracle: the capacity`


<details>
<summary>Executable SSpec</summary>

Runnable source: 17 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-AOP-MATCHDRV-003
step("Acquire a selector twice, then a whitespace alias of it")
val state = AopMatchDriverStateV1.create()
val first = aop_selector_plan_acquire_v1(state, "submit_view")
val again = aop_selector_plan_acquire_v1(state, "submit_view")
val alias = aop_selector_plan_acquire_v1(state, "  submit_view  ")
step("With capacity 1, acquire two different selectors")
val small = AopMatchDriverStateV1.create_with_selector_capacity(1).unwrap()
val _a = aop_selector_plan_acquire_v1(small, "submit_view")
val _b = aop_selector_plan_acquire_v1(small, "other_view")
step("Observe one exact hit, a canonical alias, and one eviction")
expect(again.selector_digest).to_equal(first.selector_digest)
expect(state.selector_plan_hits).to_equal(1)  # oracle: the second exact spelling
expect(state.selector_parse_count).to_equal(2)  # oracle: the alias is a new key and is parsed
expect(alias.source).to_equal("submit_view")
expect(small.selector_plan_evictions).to_equal(1)  # oracle: the second insert exceeds capacity 1
expect(small.selector_plan_keys.len()).to_equal(1)  # oracle: the capacity
```

</details>

### AOP match-cache driver: snapshots and plugin acquisition

#### visits the full existing weave when production capture is unavailable

- Weave with an empty snapshot list
- Observe the legacy weave and no shard acquisition
   - Exec capture: after_step
   - Evidence: execution result verified by 3 expected checks
   - Expected: woven equals `1)  # oracle: fallback visits every module`
   - Expected: state.shard_misses equals `0)  # oracle: no snapshot, no directory to acquire`
   - Expected: state.shard_hits equals `0)  # oracle: no snapshot, no directory to acquire`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-AOP-MATCHDRV-004
step("Weave with an empty snapshot list")
val state = ready_state()
val woven = aop_weave_with_match_cache_v1(state, modules_with(ADVICE_V1, OTHER), Some([]))
step("Observe the legacy weave and no shard acquisition")
expect(woven).to_equal(1)  # oracle: fallback visits every module
expect(state.shard_misses).to_equal(0)  # oracle: no snapshot, no directory to acquire
expect(state.shard_hits).to_equal(0)  # oracle: no snapshot, no directory to acquire
```

</details>

#### consumes captured facts without rereading a changed guard source

- Capture snapshots, then poison the mutable source map and weave from the snapshots
- Observe the weave uses the frozen facts without falling back
   - Exec capture: after_step
   - Evidence: execution result verified by 2 expected checks
   - Expected: woven equals `1)  # oracle: one forwarder named submit_view`
   - Expected: state.fallbacks equals `0)  # oracle: the snapshots cover every module`


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-AOP-MATCHDRV-004
step("Capture snapshots, then poison the mutable source map and weave from the snapshots")
val state = AopMatchDriverStateV1.create()
val modules = modules_with(ADVICE_V1, OTHER)
val snapshots = snapshots_of(aop_directory_facts_from_hir_v1(modules, no_guards()), "e".repeat(64))
state.sources = {"a/am_a.spl": "@when(unknown_atom):\nfn g():\n    pass\n@end\n"}
val woven = aop_weave_with_match_cache_v1(state, modules, Some(snapshots))
step("Observe the weave uses the frozen facts without falling back")
expect(woven).to_equal(1)  # oracle: one forwarder named submit_view
expect(state.fallbacks).to_equal(0)  # oracle: the snapshots cover every module
```

</details>

#### does not treat a directory subset or a duplicate scope as complete snapshot coverage

- Weave from one directory's snapshot only, then from a set listing one scope twice
- Observe both still weave through the fallback
   - Exec capture: after_step
   - Evidence: execution result verified by 4 expected checks
   - Expected: partial equals `1)  # oracle: fallback visits every module`
   - Expected: partial_state.fallbacks > 0 is true
   - Expected: dup equals `1)  # oracle: fallback visits every module`
   - Expected: dup_state.fallbacks > 0 is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-AOP-MATCHDRV-004
step("Weave from one directory's snapshot only, then from a set listing one scope twice")
val modules = modules_with(ADVICE_V1, OTHER)
val facts = aop_directory_facts_from_hir_v1(modules, no_guards())
val partial_state = AopMatchDriverStateV1.create()
val partial = aop_weave_with_match_cache_v1(partial_state, modules, Some([snapshot_of(facts[0], "e".repeat(64))]))
val dup_state = AopMatchDriverStateV1.create()
val twice = snapshots_of(facts, "e".repeat(64)) + [snapshot_of(facts[0], "e".repeat(64))]
val dup = aop_weave_with_match_cache_v1(dup_state, modules_with(ADVICE_V1, OTHER), Some(twice))
step("Observe both still weave through the fallback")
expect(partial).to_equal(1)  # oracle: fallback visits every module
expect(partial_state.fallbacks > 0).to_equal(true)
expect(dup).to_equal(1)  # oracle: fallback visits every module
expect(dup_state.fallbacks > 0).to_equal(true)
```

</details>

#### falls back when a snapshot lacks executing-image identity

- Weave from snapshots whose executing image digest is empty
- Observe no shard is acquired and the weave falls back
   - Exec capture: after_step
   - Evidence: execution result verified by 3 expected checks
   - Expected: woven equals `1)  # oracle: fallback visits every module`
   - Expected: state.shard_misses equals `0)  # oracle: no snapshot passes the structural check`
   - Expected: state.fallbacks > 0 is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-AOP-MATCHDRV-004
step("Weave from snapshots whose executing image digest is empty")
val state = AopMatchDriverStateV1.create()
val modules = modules_with(ADVICE_V1, OTHER)
val snapshots = snapshots_of(aop_directory_facts_from_hir_v1(modules, no_guards()), "")
val woven = aop_weave_with_match_cache_v1(state, modules, Some(snapshots))
step("Observe no shard is acquired and the weave falls back")
expect(woven).to_equal(1)  # oracle: fallback visits every module
expect(state.shard_misses).to_equal(0)  # oracle: no snapshot passes the structural check
expect(state.fallbacks > 0).to_equal(true)
```

</details>

#### checks a snapshot structurally against the live directory facts

- Build a/'s live facts plus variants with a guard flip, an extra member file and an unevaluable guard
- Compare the good snapshot and one snapshot broken in each field against the live facts
- Observe only the matching, well-formed snapshot passes
   - Exec capture: after_step
   - Evidence: execution result verified by 10 expected checks
   - Expected: aop_directory_snapshot_matches_v2(good, live) is true
   - Expected: aop_directory_snapshot_matches_v2(good, b_dir) is false
   - Expected: aop_directory_snapshot_matches_v2(good, flipped) is false
   - Expected: aop_directory_snapshot_matches_v2(good, grown) is false
   - Expected: aop_directory_snapshot_matches_v2(good, partial) is false
   - Expected: aop_directory_snapshot_matches_v2(snapshot_of(partial, img), partial) is false
   - Expected: aop_directory_snapshot_matches_v2(snapshot_of(live, "not-a-digest"), live) is false
   - Expected: aop_directory_snapshot_matches_v2(bad_inventory, live) is false
   - Expected: aop_directory_snapshot_matches_v2(bad_producer, live) is false
   - Expected: aop_directory_snapshot_matches_v2(bad_root, live) is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 31 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-AOP-MATCHDRV-004
step("Build a/'s live facts plus variants with a guard flip, an extra member file and an unevaluable guard")
val g_on = "@when(true):\nfn g():\n    pass\n@end\n"
val live = a_facts(modules_with(ADVICE_V1, OTHER), {"a/am_a.spl": g_on, "b/am_b.spl": ""})
val flipped = a_facts(modules_with(ADVICE_V1, OTHER), {"a/am_a.spl": "@when(false):\nfn g():\n    pass\n@end\n", "b/am_b.spl": ""})
var grown_modules = modules_with(ADVICE_V1, OTHER)
grown_modules["am_a2"] = lower(OTHER, "a/am_a2.spl", "am_a2")
val grown = a_facts(grown_modules, {"a/am_a.spl": g_on, "a/am_a2.spl": "", "b/am_b.spl": ""})
val partial = a_facts(modules_with(ADVICE_V1, OTHER), {"a/am_a.spl": "@when(no_such_atom_xyz):\nfn g():\n    pass\n@end\n", "b/am_b.spl": ""})
val good = snapshot_of(live, "e".repeat(64))
val img = "e".repeat(64)
step("Compare the good snapshot and one snapshot broken in each field against the live facts")
val other_scope = aop_directory_facts_from_hir_v1(modules_with(ADVICE_V1, OTHER), no_guards())
val b_dir = if other_scope[0].scope_id == "b": other_scope[0] else: other_scope[1]
val bad_inventory = DirectoryTldrSourceSnapshotV2(scope_id: "a", inventory_digest: "x", declared_producer_digest: HEX_A,
    executing_image_digest: img, file_tldr_root_digest: HEX_A, facts: live)
val bad_producer = DirectoryTldrSourceSnapshotV2(scope_id: "a", inventory_digest: HEX_A, declared_producer_digest: "x",
    executing_image_digest: img, file_tldr_root_digest: HEX_A, facts: live)
val bad_root = DirectoryTldrSourceSnapshotV2(scope_id: "a", inventory_digest: HEX_A, declared_producer_digest: HEX_A,
    executing_image_digest: img, file_tldr_root_digest: "x", facts: live)
step("Observe only the matching, well-formed snapshot passes")
expect(aop_directory_snapshot_matches_v2(good, live)).to_equal(true)
expect(aop_directory_snapshot_matches_v2(good, b_dir)).to_equal(false)
expect(aop_directory_snapshot_matches_v2(good, flipped)).to_equal(false)
expect(aop_directory_snapshot_matches_v2(good, grown)).to_equal(false)
expect(aop_directory_snapshot_matches_v2(good, partial)).to_equal(false)
expect(aop_directory_snapshot_matches_v2(snapshot_of(partial, img), partial)).to_equal(false)
expect(aop_directory_snapshot_matches_v2(snapshot_of(live, "not-a-digest"), live)).to_equal(false)
expect(aop_directory_snapshot_matches_v2(bad_inventory, live)).to_equal(false)
expect(aop_directory_snapshot_matches_v2(bad_producer, live)).to_equal(false)
expect(aop_directory_snapshot_matches_v2(bad_root, live)).to_equal(false)
```

</details>

#### acquires a builtin-provider match, reuses its instance, and refuses an unsupported selector

- Acquire the builtin forward match twice for the same directory, then with a malformed selector and provider
- Observe a cold then warm instance with the matched id, and two refusals
   - Exec capture: after_step
   - Evidence: execution result verified by 6 expected checks
   - Expected: first.is_ok() is true
   - Expected: first.unwrap().instance_hit is false
   - Expected: first.unwrap().shard.sorted_matching_ids equals `["am_a::submit_view"]`
   - Expected: again.unwrap().instance_hit is true
   - Expected: unsupported.unwrap_err() equals `plugin-match-incomplete`
   - Expected: bad_provider.is_err() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 16 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-AOP-MATCHDRV-004
step("Acquire the builtin forward match twice for the same directory, then with a malformed selector and provider")
val state = AopMatchDriverStateV1.create()
val facts = aop_directory_facts_from_hir_v1(modules_with(ADVICE_V1, OTHER), no_guards())
val a_dir = if facts[0].scope_id == "a": facts[0] else: facts[1]
val first = aop_builtin_forward_match_acquire_v1(state, HEX_A, "submit_view", a_dir, "r1")
val again = aop_builtin_forward_match_acquire_v1(state, HEX_A, "submit_view", a_dir, "r2")
val unsupported = aop_builtin_forward_match_acquire_v1(state, HEX_A, "attr(", a_dir, "r3")
val bad_provider = aop_builtin_forward_match_acquire_v1(state, "xyz", "submit_view", a_dir, "r4")
step("Observe a cold then warm instance with the matched id, and two refusals")
expect(first.is_ok()).to_equal(true)
expect(first.unwrap().instance_hit).to_equal(false)
expect(first.unwrap().shard.sorted_matching_ids).to_equal(["am_a::submit_view"])
expect(again.unwrap().instance_hit).to_equal(true)
expect(unsupported.unwrap_err()).to_equal("plugin-match-incomplete")
expect(bad_provider.is_err()).to_equal(true)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 17 |
| Active scenarios | 17 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-AOP-MATCHDRV-001`
- `REQ-AOP-MATCHDRV-002`
- `REQ-AOP-MATCHDRV-003`
- `REQ-AOP-MATCHDRV-004`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `ee3a792e92de719ec05b2b32418d122edaccc1dfac183d5405da3a74fde25bd9`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `ee3a792e92de719ec05b2b32418d122edaccc1dfac183d5405da3a74fde25bd9`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `ee3a792e92de719ec05b2b32418d122edaccc1dfac183d5405da3a74fde25bd9`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **100/100**; effective score: **100/100**; blockers: **0**.

SSpec documentization score: 100/100
source: 01_unit/compiler/driver/aop_match_cache_driver_v1_spec.spl
mirror: doc/06_spec/01_unit/compiler/driver/aop_match_cache_driver_v1_spec.md (current)
findings: 0 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=100 coverage=100 maintainability=100
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
<!-- sspec-maintain:scorecard:end -->
