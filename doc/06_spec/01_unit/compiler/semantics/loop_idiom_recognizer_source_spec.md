# loop_idiom_recognizer_source_spec

> Executable specification of the source-anchored half of the loop-idiom

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 8 | 8 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# loop_idiom_recognizer_source_spec

Executable specification of the source-anchored half of the loop-idiom

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/semantics/loop_idiom_recognizer_source_spec.spl` |
| Updated | 2026-11-28 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Executable specification of the source-anchored half of the loop-idiom
recognizer in `src/compiler/35.semantics/perf/loop_idiom_recognizer_v1.spl`.
A source loop region tree describes loops the editor can rewrite; the recognizer
walks it once and offers a `PERF-STYLE-001` candidate for each loop that matches
one of the six conservative families (map, filter, filter-map, ordered fold,
any/all search, find) and refuses everything else with a stated reason.
Audience: owners of `src/compiler/35.semantics/perf/` and of the lint and LSP
code actions that present these candidates.

## Operator workflow
Run `<seed> test test/01_unit/compiler/semantics/loop_idiom_recognizer_source_spec.spl`.
Scenarios build `SourceLoopRegionNodeV1` trees by hand, so no parser, type
checker or HIR is needed. Each scenario varies one field of one node and reads
the report's `candidates`, `raw_idioms` and `rejected_reasons`.

## Compatibility and limitations
The collection registry is a unit fixture that admits one `Array.append`
operation. Spelling alone never admits a method: the resolved symbol id must be
in the registry (S13). The typed-HIR half is specified in
`loop_idiom_recognizer_hir_spec.spl`.

## Verification guidance and troubleshooting
A candidate where a rejection is expected means a registry guard stopped
checking the symbol identity. A rejection where a candidate is expected usually
means an empty iterator source or induction variable reached the recognizer.

## Scenarios

### source loop recognizer: the six families

#### recognizes a map and offers an eager collect with the neutral tradeoff note

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Recognize a builder loop that appends a transformed item
   - Expected: report.candidates.len() equals `1)  # oracle: one admitted loop region yields exactly one candidate`
   - Expected: idiom.family equals `LoopIdiomFamily.Map)  # oracle: an append of a non-identity transform is a map`
   - Expected: idiom.replacement_preview equals `"out = items.iter().map(x -> x * 2).collect()")  # oracle: the preview is the... (full value in folded executable source)`
   - Expected: idiom.requires_eager_collect is true
   - Expected: idiom.resolved_operation_symbol_id equals `Some(SRC_APPEND_ID))  # oracle: the admitted append symbol is carried for lat... (full value in folded executable source)`
   - Expected: idiom.has_terminal_consumer is true
   - Expected: idiom.body_references_target_binding is false
   - Expected: idiom.source_aliases_target_binding is false
   - Expected: cand.rule_id equals `"PERF-STYLE-001")  # oracle: recognition always reports the style rule`
   - Expected: cand.action_id equals `"perf.loop_idiom.map:f1:r1")  # oracle: action id is perf.loop_idiom.<family>... (full value in folded executable source)`
   - Expected: cand.applicability equals `PerfFixApplicability.ReviewRequired)  # oracle: recognition alone never prove... (full value in folded executable source)`
   - Expected: cand.fix_kind equals `PerfFixKind.Refactor)  # oracle: a loop-to-iterator rewrite is a refactor`
   - Expected: cand.resource_tradeoff_note equals `eager_equivalent_tradeoff_note_v1())  # oracle: the note is the single neutra... (full value in folded executable source)`
   - Expected: cand.disabled_reason.? is false
   - Expected: cand.obligations.len() equals `13)  # oracle: one pending status per safety obligation kind`
   - Expected: any_discharged is false
   - Expected: report.findings[0].stable_occurrence_id equals `"PERF-STYLE-001:f1:r1")  # oracle: occurrence id is rule:function:region`
   - Expected: report.findings[0].message equals `eager_equivalent_tradeoff_note_v1())  # oracle: the finding repeats the neutr... (full value in folded executable source)`
   - Expected: perf_style_default_severity_v1() equals `"hint")  # oracle: the plan assigns style findings the hint severity`


<details>
<summary>Executable SSpec</summary>

Runnable source: 29 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-017
step("Recognize a builder loop that appends a transformed item")
val node = sr_append_node(SourceLoopBodyShapeV1.BuilderAppend(builder_var: "out", transform_expr: "x * 2", is_identity_item: false))
val report = recognize_source_loop_tree_v1(node, sr_registry())
expect(report.candidates.len()).to_equal(1)  # oracle: one admitted loop region yields exactly one candidate
val idiom = report.raw_idioms[0]
expect(idiom.family).to_equal(LoopIdiomFamily.Map)  # oracle: an append of a non-identity transform is a map
expect(idiom.replacement_preview).to_equal("out = items.iter().map(x -> x * 2).collect()")  # oracle: the preview is the target = source.iter().map(var -> transform).collect() template
expect(idiom.requires_eager_collect).to_equal(true)  # oracle: a builder loop runs eagerly, so the replacement must end in collect
expect(idiom.resolved_operation_symbol_id).to_equal(Some(SRC_APPEND_ID))  # oracle: the admitted append symbol is carried for later verification
expect(idiom.has_terminal_consumer).to_equal(true)  # oracle: every recognized idiom is built with a terminal consumer
expect(idiom.body_references_target_binding).to_equal(false)  # oracle: the transform x * 2 does not mention the builder out
expect(idiom.source_aliases_target_binding).to_equal(false)  # oracle: the builder out is not the iterated source items
val cand = report.candidates[0]
expect(cand.rule_id).to_equal("PERF-STYLE-001")  # oracle: recognition always reports the style rule
expect(cand.action_id).to_equal("perf.loop_idiom.map:f1:r1")  # oracle: action id is perf.loop_idiom.<family>:<function>:<region>
expect(cand.applicability).to_equal(PerfFixApplicability.ReviewRequired)  # oracle: recognition alone never proves safety, so a human must review
expect(cand.fix_kind).to_equal(PerfFixKind.Refactor)  # oracle: a loop-to-iterator rewrite is a refactor
expect(cand.resource_tradeoff_note).to_equal(eager_equivalent_tradeoff_note_v1())  # oracle: the note is the single neutral tradeoff sentence
expect(cand.disabled_reason.?).to_equal(false)  # oracle: a review-required candidate is not disabled
expect(cand.obligations.len()).to_equal(13)  # oracle: one pending status per safety obligation kind
var any_discharged = false
for ob in cand.obligations:
    if ob.discharged:
        any_discharged = true
expect(any_discharged).to_equal(false)  # oracle: recognition discharges nothing; every obligation awaits evaluation
expect(report.findings[0].stable_occurrence_id).to_equal("PERF-STYLE-001:f1:r1")  # oracle: occurrence id is rule:function:region
expect(report.findings[0].message).to_equal(eager_equivalent_tradeoff_note_v1())  # oracle: the finding repeats the neutral note
expect(perf_style_default_severity_v1()).to_equal("hint")  # oracle: the plan assigns style findings the hint severity
```

</details>

#### marks a body that reads its own builder and a builder that is the iterated source

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Append a transform that mentions the builder, and iterate the builder itself
   - Expected: recognize_source_loop_tree_v1(node, sr_registry()).raw_idioms[0].body_references_target_binding is true
   - Expected: recognize_source_loop_tree_v1(aliased, sr_registry()).raw_idioms[0].source_aliases_target_binding is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-017
step("Append a transform that mentions the builder, and iterate the builder itself")
val node = sr_append_node(SourceLoopBodyShapeV1.BuilderAppend(builder_var: "out", transform_expr: "out.len() + x", is_identity_item: false))
expect(recognize_source_loop_tree_v1(node, sr_registry()).raw_idioms[0].body_references_target_binding).to_equal(true)  # oracle: the transform text contains the builder name
val aliased = sr_node(SourceLoopBodyShapeV1.BuilderAppend(builder_var: "items", transform_expr: "x", is_identity_item: true), "items", "x", "append", Some(SRC_APPEND_ID), HirPerfReceiverKind.Array)
expect(recognize_source_loop_tree_v1(aliased, sr_registry()).raw_idioms[0].source_aliases_target_binding).to_equal(true)  # oracle: builder and iterated source are the same name
```

</details>

#### tells a filter from a filter-map by the identity flag or by the transform text

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Append the item itself under a predicate, flagged identity
   - Expected: flagged.family equals `LoopIdiomFamily.Filter)  # oracle: the identity flag selects the filter family`
   - Expected: flagged.replacement_preview equals `"out = items.iter().filter(x -> x > 0).collect()")  # oracle: a filter has no... (full value in folded executable source)`
   - Expected: flagged.transform_preview.? is false
- Append the item itself without the flag, so only the transform text says it is the induction variable
   - Expected: by_text.family equals `LoopIdiomFamily.Filter)  # oracle: a transform equal to the trimmed induction... (full value in folded executable source)`
- Append a different value under a predicate that mentions the builder
   - Expected: mapped.family equals `LoopIdiomFamily.FilterMap)  # oracle: a real transform makes it a filter-map`
   - Expected: mapped.replacement_preview equals `"out = items.iter().filter(x -> x > out.len()).map(x -> x + 1).collect()")  #... (full value in folded executable source)`
   - Expected: mapped.body_references_target_binding is true
   - Expected: transform_ref.body_references_target_binding is true
   - Expected: plain.body_references_target_binding is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 19 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-017
step("Append the item itself under a predicate, flagged identity")
val reg = sr_registry()
val flagged = recognize_source_loop_tree_v1(sr_append_node(SourceLoopBodyShapeV1.ConditionalBuilderAppend(builder_var: "out", predicate_expr: "x > 0", transform_expr: "x", is_identity_item: true)), reg).raw_idioms[0]
expect(flagged.family).to_equal(LoopIdiomFamily.Filter)  # oracle: the identity flag selects the filter family
expect(flagged.replacement_preview).to_equal("out = items.iter().filter(x -> x > 0).collect()")  # oracle: a filter has no map stage
expect(flagged.transform_preview.?).to_equal(false)  # oracle: a filter carries no transform
step("Append the item itself without the flag, so only the transform text says it is the induction variable")
val by_text = recognize_source_loop_tree_v1(sr_append_node(SourceLoopBodyShapeV1.ConditionalBuilderAppend(builder_var: "out", predicate_expr: "x > 0", transform_expr: " x ", is_identity_item: false)), reg).raw_idioms[0]
expect(by_text.family).to_equal(LoopIdiomFamily.Filter)  # oracle: a transform equal to the trimmed induction variable is the identity
step("Append a different value under a predicate that mentions the builder")
val mapped = recognize_source_loop_tree_v1(sr_append_node(SourceLoopBodyShapeV1.ConditionalBuilderAppend(builder_var: "out", predicate_expr: "x > out.len()", transform_expr: "x + 1", is_identity_item: false)), reg).raw_idioms[0]
expect(mapped.family).to_equal(LoopIdiomFamily.FilterMap)  # oracle: a real transform makes it a filter-map
expect(mapped.replacement_preview).to_equal("out = items.iter().filter(x -> x > out.len()).map(x -> x + 1).collect()")  # oracle: filter then map, in that order
expect(mapped.body_references_target_binding).to_equal(true)  # oracle: the predicate mentions the builder
val transform_ref = recognize_source_loop_tree_v1(sr_append_node(SourceLoopBodyShapeV1.ConditionalBuilderAppend(builder_var: "out", predicate_expr: "x > 0", transform_expr: "out.len()", is_identity_item: false)), reg).raw_idioms[0]
expect(transform_ref.body_references_target_binding).to_equal(true)  # oracle: the transform mentions the builder
val plain = recognize_source_loop_tree_v1(sr_append_node(SourceLoopBodyShapeV1.ConditionalBuilderAppend(builder_var: "out", predicate_expr: "x > 0", transform_expr: "x + 1", is_identity_item: false)), reg).raw_idioms[0]
expect(plain.body_references_target_binding).to_equal(false)  # oracle: neither predicate nor transform mentions the builder
```

</details>

#### recognizes ordered folds, with and without a named accumulator method, and conditional counts

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Recognize a plain accumulator step with no method name
   - Expected: plain.raw_idioms[0].family equals `LoopIdiomFamily.OrderedFold)  # oracle: a seeded accumulator update is an ord... (full value in folded executable source)`
   - Expected: plain.raw_idioms[0].replacement_preview equals `"acc = items.iter().fold(0, (acc, x) -> acc + x)")  # oracle: fold(seed, (acc... (full value in folded executable source)`
   - Expected: plain.raw_idioms[0].requires_eager_collect is false
   - Expected: plain.raw_idioms[0].body_references_target_binding is true
- Recognize a step that names an admitted method
   - Expected: admitted.candidates.len() equals `1)  # oracle: a method whose resolved symbol is registered is accepted`
   - Expected: admitted.raw_idioms[0].resolved_operation_symbol_id equals `Some(SRC_APPEND_ID))  # oracle: the resolved symbol is carried through`
- Recognize a step whose method has no symbol or an unregistered symbol
   - Expected: unresolved.candidates.len() equals `0)  # oracle: a method with no resolved symbol is never admitted (S13`
   - Expected: unregistered.candidates.len() equals `0)  # oracle: a user method that merely shares the spelling is refused`
- Recognize a conditional count
   - Expected: counted.family equals `LoopIdiomFamily.OrderedFold)  # oracle: a conditional count is a fold with an... (full value in folded executable source)`
   - Expected: counted.replacement_preview equals `"n = items.iter().fold(0, (n, x) -> if x > 0: n + 1 else: n)")  # oracle: the... (full value in folded executable source)`
   - Expected: counted.predicate_preview equals `Some("x > 0"))  # oracle: the predicate is surfaced separately from the step`
   - Expected: aliased_fold.source_aliases_target_binding is true
   - Expected: aliased_count.source_aliases_target_binding is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 28 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-017
step("Recognize a plain accumulator step with no method name")
val reg = sr_registry()
val plain = recognize_source_loop_tree_v1(sr_plain_node(SourceLoopBodyShapeV1.AccumulatorStep(acc_var: "acc", seed_expr: "0", step_expr: "acc + x")), reg)
expect(plain.raw_idioms[0].family).to_equal(LoopIdiomFamily.OrderedFold)  # oracle: a seeded accumulator update is an ordered fold
expect(plain.raw_idioms[0].replacement_preview).to_equal("acc = items.iter().fold(0, (acc, x) -> acc + x)")  # oracle: fold(seed, (acc, var) -> step)
expect(plain.raw_idioms[0].requires_eager_collect).to_equal(false)  # oracle: a fold produces a value, not a collection
expect(plain.raw_idioms[0].body_references_target_binding).to_equal(true)  # oracle: a fold reads its accumulator by definition
step("Recognize a step that names an admitted method")
val admitted = recognize_source_loop_tree_v1(sr_append_node(SourceLoopBodyShapeV1.AccumulatorStep(acc_var: "acc", seed_expr: "0", step_expr: "acc + x")), reg)
expect(admitted.candidates.len()).to_equal(1)  # oracle: a method whose resolved symbol is registered is accepted
expect(admitted.raw_idioms[0].resolved_operation_symbol_id).to_equal(Some(SRC_APPEND_ID))  # oracle: the resolved symbol is carried through
step("Recognize a step whose method has no symbol or an unregistered symbol")
val unresolved = recognize_source_loop_tree_v1(sr_node(SourceLoopBodyShapeV1.AccumulatorStep(acc_var: "acc", seed_expr: "0", step_expr: "acc.sum(x)"), "items", "x", "sum", None, HirPerfReceiverKind.Array), reg)
expect(unresolved.candidates.len()).to_equal(0)  # oracle: a method with no resolved symbol is never admitted (S13)
expect(sr_reasons(unresolved)).to_contain("lacks resolved SymbolId")  # oracle: the reason names the missing symbol
val unregistered = recognize_source_loop_tree_v1(sr_node(SourceLoopBodyShapeV1.AccumulatorStep(acc_var: "acc", seed_expr: "0", step_expr: "acc.sum(x)"), "items", "x", "sum", Some(998), HirPerfReceiverKind.Array), reg)
expect(unregistered.candidates.len()).to_equal(0)  # oracle: a user method that merely shares the spelling is refused
expect(sr_reasons(unregistered)).to_contain("SymbolId 998 is not admitted")  # oracle: the reason names the unregistered symbol id
step("Recognize a conditional count")
val counted = recognize_source_loop_tree_v1(sr_plain_node(SourceLoopBodyShapeV1.ConditionalCountStep(acc_var: "n", seed_expr: "0", predicate_expr: "x > 0", increment_expr: "1")), reg).raw_idioms[0]
expect(counted.family).to_equal(LoopIdiomFamily.OrderedFold)  # oracle: a conditional count is a fold with an if step
expect(counted.replacement_preview).to_equal("n = items.iter().fold(0, (n, x) -> if x > 0: n + 1 else: n)")  # oracle: the step keeps the accumulator on a miss
expect(counted.predicate_preview).to_equal(Some("x > 0"))  # oracle: the predicate is surfaced separately from the step
val aliased_fold = recognize_source_loop_tree_v1(sr_node(SourceLoopBodyShapeV1.AccumulatorStep(acc_var: "items", seed_expr: "0", step_expr: "items + x"), "items", "x", "", None, HirPerfReceiverKind.Array), reg).raw_idioms[0]
expect(aliased_fold.source_aliases_target_binding).to_equal(true)  # oracle: the accumulator is the iterated source
val aliased_count = recognize_source_loop_tree_v1(sr_node(SourceLoopBodyShapeV1.ConditionalCountStep(acc_var: "items", seed_expr: "0", predicate_expr: "x > 0", increment_expr: "1"), "items", "x", "", None, HirPerfReceiverKind.Array), reg).raw_idioms[0]
expect(aliased_count.source_aliases_target_binding).to_equal(true)  # oracle: the same aliasing rule applies to counts
```

</details>

#### recognizes any, all and find searches and refuses non-complementary returns

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Return true on a hit with a false fallback, plain and negated
   - Expected: any_plain.family equals `LoopIdiomFamily.AnySearch)  # oracle: early true with fallback false is any(`
   - Expected: any_plain.replacement_preview equals `"return items.iter().any(x -> x < 0)")  # oracle: the predicate is used as wr... (full value in folded executable source)`
   - Expected: any_plain.fallback_preview equals `Some("false"))  # oracle: the miss value is false`
   - Expected: any_plain.has_inner_return is true
   - Expected: any_negated.replacement_preview equals `"return items.iter().any(x -> not (x > 0))")  # oracle: a negated source pred... (full value in folded executable source)`
- Return false on a hit with a true fallback, plain and negated
   - Expected: all_plain.family equals `LoopIdiomFamily.AllSearch)  # oracle: early false with fallback true is all(`
   - Expected: all_plain.replacement_preview equals `"return items.iter().all(x -> not (x > 0))")  # oracle: all() needs the compl... (full value in folded executable source)`
   - Expected: all_plain.fallback_preview equals `Some("true"))  # oracle: the miss value is true`
   - Expected: all_negated.replacement_preview equals `"return items.iter().all(x -> x > 0)")  # oracle: a negated exit condition is... (full value in folded executable source)`
- Return the same boolean on both paths
   - Expected: same_true.candidates.len() equals `0)  # oracle: returning true both ways is not a search`
   - Expected: same_false.candidates.len() equals `0)  # oracle: returning false both ways is not a search either`
- Return an element with a fallback
   - Expected: found.family equals `LoopIdiomFamily.FindSearch)  # oracle: an early return of the element with a ... (full value in folded executable source)`
   - Expected: found.replacement_preview equals `"match items.iter().find(x -> x > 100): case Some(x): x case None: -1")  # or... (full value in folded executable source)`
   - Expected: found.transform_preview equals `Some("x"))  # oracle: the hit expression is surfaced as the transform`


<details>
<summary>Executable SSpec</summary>

Runnable source: 28 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-017
step("Return true on a hit with a false fallback, plain and negated")
val reg = sr_registry()
val any_plain = recognize_source_loop_tree_v1(sr_plain_node(SourceLoopBodyShapeV1.EarlyReturnBool(predicate_expr: "x < 0", early_return_value: true, fallback_value: false, predicate_is_negated: false)), reg).raw_idioms[0]
expect(any_plain.family).to_equal(LoopIdiomFamily.AnySearch)  # oracle: early true with fallback false is any()
expect(any_plain.replacement_preview).to_equal("return items.iter().any(x -> x < 0)")  # oracle: the predicate is used as written
expect(any_plain.fallback_preview).to_equal(Some("false"))  # oracle: the miss value is false
expect(any_plain.has_inner_return).to_equal(true)  # oracle: a search loop returns from inside the loop
val any_negated = recognize_source_loop_tree_v1(sr_plain_node(SourceLoopBodyShapeV1.EarlyReturnBool(predicate_expr: "x > 0", early_return_value: true, fallback_value: false, predicate_is_negated: true)), reg).raw_idioms[0]
expect(any_negated.replacement_preview).to_equal("return items.iter().any(x -> not (x > 0))")  # oracle: a negated source predicate is re-negated for any()
step("Return false on a hit with a true fallback, plain and negated")
val all_plain = recognize_source_loop_tree_v1(sr_plain_node(SourceLoopBodyShapeV1.EarlyReturnBool(predicate_expr: "x > 0", early_return_value: false, fallback_value: true, predicate_is_negated: false)), reg).raw_idioms[0]
expect(all_plain.family).to_equal(LoopIdiomFamily.AllSearch)  # oracle: early false with fallback true is all()
expect(all_plain.replacement_preview).to_equal("return items.iter().all(x -> not (x > 0))")  # oracle: all() needs the complement of the exit condition
expect(all_plain.fallback_preview).to_equal(Some("true"))  # oracle: the miss value is true
val all_negated = recognize_source_loop_tree_v1(sr_plain_node(SourceLoopBodyShapeV1.EarlyReturnBool(predicate_expr: "x > 0", early_return_value: false, fallback_value: true, predicate_is_negated: true)), reg).raw_idioms[0]
expect(all_negated.replacement_preview).to_equal("return items.iter().all(x -> x > 0)")  # oracle: a negated exit condition is already the all() predicate
step("Return the same boolean on both paths")
val same_true = recognize_source_loop_tree_v1(sr_plain_node(SourceLoopBodyShapeV1.EarlyReturnBool(predicate_expr: "x > 0", early_return_value: true, fallback_value: true, predicate_is_negated: false)), reg)
expect(same_true.candidates.len()).to_equal(0)  # oracle: returning true both ways is not a search
expect(sr_reasons(same_true)).to_contain("non-complementary")  # oracle: the reason names the problem
val same_false = recognize_source_loop_tree_v1(sr_plain_node(SourceLoopBodyShapeV1.EarlyReturnBool(predicate_expr: "x > 0", early_return_value: false, fallback_value: false, predicate_is_negated: false)), reg)
expect(same_false.candidates.len()).to_equal(0)  # oracle: returning false both ways is not a search either
step("Return an element with a fallback")
val found = recognize_source_loop_tree_v1(sr_plain_node(SourceLoopBodyShapeV1.EarlyReturnFind(predicate_expr: "x > 100", hit_expr: "x", fallback_expr: "-1")), reg).raw_idioms[0]
expect(found.family).to_equal(LoopIdiomFamily.FindSearch)  # oracle: an early return of the element with a fallback is find()
expect(found.replacement_preview).to_equal("match items.iter().find(x -> x > 100): case Some(x): x case None: -1")  # oracle: the match keeps the miss fallback
expect(found.transform_preview).to_equal(Some("x"))  # oracle: the hit expression is surfaced as the transform
```

</details>

### source loop recognizer: admission and refusal

#### admits an append only through a resolved, registered, well-formed append summary

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Try an append with no resolved symbol, an unregistered symbol, and a symbol that is not an append
- Try a receiver of another kind, and a contract with two arguments, no ordering, or an empty receipt
- Use a registry that recorded an admission error
   - Expected: invalid.is_structurally_valid() is false
   - Expected: recognize_source_loop_tree_v1(sr_append_node(shape), invalid).candidates.len() equals `0)  # oracle: no candidate comes out of an invalid registry`
- Refuse a conditional append the same way


<details>
<summary>Executable SSpec</summary>

Runnable source: 31 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-017
step("Try an append with no resolved symbol, an unregistered symbol, and a symbol that is not an append")
val shape = SourceLoopBodyShapeV1.BuilderAppend(builder_var: "out", transform_expr: "x", is_identity_item: true)
val reg = sr_registry()
val none_sym = recognize_source_loop_tree_v1(sr_node(shape, "items", "x", "append", None, HirPerfReceiverKind.Array), reg)
expect(sr_reasons(none_sym)).to_contain("operation 'append' lacks a resolved SymbolId (S13)")  # oracle: spelling alone is never enough
val unknown_sym = recognize_source_loop_tree_v1(sr_node(shape, "items", "x", "append", Some(999), HirPerfReceiverKind.Array), reg)
expect(sr_reasons(unknown_sym)).to_contain("resolved SymbolId 999 for 'append' is not admitted")  # oracle: a user-defined append has a different symbol id
var wrong_op = CollectionOperationRegistry.new("stdlib-perf-v1")
wrong_op.register(sr_summary(SRC_APPEND_ID, HirPerfOperationKind.Map, HirPerfReceiverKind.Array, 1, true, "receipt-map-v1"))
expect(sr_reasons(recognize_source_loop_tree_v1(sr_append_node(shape), wrong_op))).to_contain("is not HirPerfOperationKind.Append")  # oracle: a registered map is not an append
step("Try a receiver of another kind, and a contract with two arguments, no ordering, or an empty receipt")
expect(sr_reasons(recognize_source_loop_tree_v1(sr_node(shape, "items", "x", "append", Some(SRC_APPEND_ID), HirPerfReceiverKind.Dict), reg))).to_contain("receiver kind mismatch")  # oracle: a dict is not the registered array receiver
var two_args = CollectionOperationRegistry.new("stdlib-perf-v1")
two_args.register(sr_summary(SRC_APPEND_ID, HirPerfOperationKind.Append, HirPerfReceiverKind.Array, 2, true, "receipt-append-v1"))
expect(sr_reasons(recognize_source_loop_tree_v1(sr_append_node(shape), two_args))).to_contain("contract incomplete")  # oracle: append takes exactly one explicit argument
var unordered = CollectionOperationRegistry.new("stdlib-perf-v1")
unordered.register(sr_summary(SRC_APPEND_ID, HirPerfOperationKind.Append, HirPerfReceiverKind.Array, 1, false, "receipt-append-v1"))
expect(sr_reasons(recognize_source_loop_tree_v1(sr_append_node(shape), unordered))).to_contain("contract incomplete")  # oracle: a rewrite must preserve element order
var no_receipt = CollectionOperationRegistry.new("stdlib-perf-v1")
no_receipt.summaries[SRC_APPEND_ID] = sr_summary(SRC_APPEND_ID, HirPerfOperationKind.Append, HirPerfReceiverKind.Array, 1, true, "")
expect(sr_reasons(recognize_source_loop_tree_v1(sr_append_node(shape), no_receipt))).to_contain("contract incomplete")  # oracle: a summary with no evidence receipt cannot be trusted even if inserted past admission
step("Use a registry that recorded an admission error")
var invalid = sr_registry()
invalid.register(sr_summary(-1, HirPerfOperationKind.Append, HirPerfReceiverKind.Array, 1, true, "receipt-append-v1"))
expect(invalid.is_structurally_valid()).to_equal(false)  # oracle: a negative symbol id is an admission error
expect(sr_reasons(recognize_source_loop_tree_v1(sr_append_node(shape), invalid))).to_contain("registry is invalid")  # oracle: an invalid registry refuses every spelling match
expect(recognize_source_loop_tree_v1(sr_append_node(shape), invalid).candidates.len()).to_equal(0)  # oracle: no candidate comes out of an invalid registry
step("Refuse a conditional append the same way")
val cond_shape = SourceLoopBodyShapeV1.ConditionalBuilderAppend(builder_var: "out", predicate_expr: "x > 0", transform_expr: "x", is_identity_item: true)
expect(sr_reasons(recognize_source_loop_tree_v1(sr_node(cond_shape, "items", "x", "append", None, HirPerfReceiverKind.Array), reg))).to_contain("lacks a resolved SymbolId")  # oracle: the filter shape uses the same admission check
```

</details>

#### refuses regions with no iterator source or induction variable and reports unsupported shapes

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Blank the iterator source, then the induction variable, using whitespace only
   - Expected: sr_reasons(recognize_source_loop_tree_v1(sr_node(shape, "  ", "x", "append", Some(SRC_APPEND_ID), HirPerfReceiverKind.Array), reg)) equals `"loop region missing iterator source or induction variable")  # oracle: a bla... (full value in folded executable source)`
   - Expected: sr_reasons(recognize_source_loop_tree_v1(sr_node(shape, "items", " ", "append", Some(SRC_APPEND_ID), HirPerfReceiverKind.Array), reg)) equals `"loop region missing iterator source or induction variable")  # oracle: a bla... (full value in folded executable source)`
- Report an unsupported body shape with its own reason
   - Expected: sr_reasons(recognize_source_loop_tree_v1(sr_plain_node(SourceLoopBodyShapeV1.Unsupported("body has two statements")), reg)) equals `"body has two statements")  # oracle: the recognizer repeats the reason the e... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-017
step("Blank the iterator source, then the induction variable, using whitespace only")
val reg = sr_registry()
val shape = SourceLoopBodyShapeV1.BuilderAppend(builder_var: "out", transform_expr: "x", is_identity_item: true)
expect(sr_reasons(recognize_source_loop_tree_v1(sr_node(shape, "  ", "x", "append", Some(SRC_APPEND_ID), HirPerfReceiverKind.Array), reg))).to_equal("loop region missing iterator source or induction variable")  # oracle: a blank source cannot be iterated
expect(sr_reasons(recognize_source_loop_tree_v1(sr_node(shape, "items", " ", "append", Some(SRC_APPEND_ID), HirPerfReceiverKind.Array), reg))).to_equal("loop region missing iterator source or induction variable")  # oracle: a blank induction variable cannot be bound
step("Report an unsupported body shape with its own reason")
expect(sr_reasons(recognize_source_loop_tree_v1(sr_plain_node(SourceLoopBodyShapeV1.Unsupported("body has two statements")), reg))).to_equal("body has two statements")  # oracle: the recognizer repeats the reason the extractor gave
```

</details>

<details>
<summary>Advanced: walks a region tree once, summarizes loops only, and stops at the node budget</summary>

#### walks a region tree once, summarizes loops only, and stops at the node budget

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Walk a tree whose root and one child are not loops
   - Expected: report.nodes_visited equals `4)  # oracle: root, wrapper and two leaves are each visited once`
   - Expected: report.loop_regions_summarized equals `3)  # oracle: the wrapper is not a loop region, the other three are`
   - Expected: report.candidates.len() equals `2)  # oracle: both leaves match and the unsupported outer driver does not`
   - Expected: report.candidates[0].action_id equals `"perf.loop_idiom.map:f1:leaf-a")  # oracle: an unconditional append is always... (full value in folded executable source)`
   - Expected: report.candidates[1].action_id equals `"perf.loop_idiom.map:f1:leaf-b")  # oracle: the second child follows the first`
   - Expected: sr_reasons(report) equals `"outer driver")  # oracle: only the unsupported root is rejected, after both ... (full value in folded executable source)`
- Walk a tree with 16385 nodes
   - Expected: big.nodes_visited equals `16384)  # oracle: the budget stops the walk once 16384 nodes were visited`
   - Expected: sr_reasons(big) equals `"recognition traversal node budget exceeded")  # oracle: the truncation is re... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 33 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-017
step("Walk a tree whose root and one child are not loops")
val reg = sr_registry()
var leaf_a = sr_append_node(SourceLoopBodyShapeV1.BuilderAppend(builder_var: "a", transform_expr: "x", is_identity_item: true))
leaf_a.region_id = "leaf-a"
var leaf_b = sr_append_node(SourceLoopBodyShapeV1.BuilderAppend(builder_var: "b", transform_expr: "x + 1", is_identity_item: false))
leaf_b.region_id = "leaf-b"
var wrapper = sr_plain_node(SourceLoopBodyShapeV1.Unsupported("wrapper"))
wrapper.is_loop_region = false
wrapper.children = [leaf_a]
var root = sr_plain_node(SourceLoopBodyShapeV1.Unsupported("outer driver"))
root.children = [wrapper, leaf_b]
val report = recognize_source_loop_tree_v1(root, reg)
expect(report.nodes_visited).to_equal(4)  # oracle: root, wrapper and two leaves are each visited once
expect(report.loop_regions_summarized).to_equal(3)  # oracle: the wrapper is not a loop region, the other three are
expect(report.candidates.len()).to_equal(2)  # oracle: both leaves match and the unsupported outer driver does not
expect(report.candidates[0].action_id).to_equal("perf.loop_idiom.map:f1:leaf-a")  # oracle: an unconditional append is always a map; post-order visits the first child's subtree before its sibling
expect(report.candidates[1].action_id).to_equal("perf.loop_idiom.map:f1:leaf-b")  # oracle: the second child follows the first
expect(sr_reasons(report)).to_equal("outer driver")  # oracle: only the unsupported root is rejected, after both children (post-order)
step("Walk a tree with 16385 nodes")
var wide: [SourceLoopRegionNodeV1] = []
var made = 0
while made < 16384:
    var leaf = sr_plain_node(SourceLoopBodyShapeV1.Unsupported("leaf"))
    leaf.is_loop_region = false
    wide.push(leaf)
    made = made + 1
var big_root = sr_plain_node(SourceLoopBodyShapeV1.Unsupported("big root"))
big_root.is_loop_region = false
big_root.children = wide
val big = recognize_source_loop_tree_v1(big_root, reg)
expect(big.nodes_visited).to_equal(16384)  # oracle: the budget stops the walk once 16384 nodes were visited
expect(sr_reasons(big)).to_equal("recognition traversal node budget exceeded")  # oracle: the truncation is reported, not silent
```

</details>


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

- `REQ-017`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `16f2655f6a31168decbc1479beceadc68d88b721dace993c618b44ab90b310b7`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `16f2655f6a31168decbc1479beceadc68d88b721dace993c618b44ab90b310b7`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `16f2655f6a31168decbc1479beceadc68d88b721dace993c618b44ab90b310b7`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **98/100**; effective score: **98/100**; blockers: **0**.

SSpec documentization score: 98/100
source: 01_unit/compiler/semantics/loop_idiom_recognizer_source_spec.spl
mirror: doc/06_spec/01_unit/compiler/semantics/loop_idiom_recognizer_source_spec.md (current)
findings: 1 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=100 coverage=100 maintainability=80
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
doc/06_spec/01_unit/compiler/semantics/loop_idiom_recognizer_source_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
