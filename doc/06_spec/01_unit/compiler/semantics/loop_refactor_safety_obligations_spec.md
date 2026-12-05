# loop_refactor_safety_obligations_spec

> Executable specification of the 13-point loop-refactoring safety verifier in

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 17 | 17 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# loop_refactor_safety_obligations_spec

Executable specification of the 13-point loop-refactoring safety verifier in

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/semantics/loop_refactor_safety_obligations_spec.spl` |
| Updated | 2026-11-28 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Executable specification of the 13-point loop-refactoring safety verifier in
`src/compiler/35.semantics/perf/loop_refactor_safety_v1.spl`. A recognized loop
idiom may only be offered as a mechanical `VerifiedSafe` rewrite when every one
of the 13 `SafetyObligationKind` obligations is discharged from explicit facts;
anything unknown or violated fails closed to `Unavailable` (rule PERF-FIX-001)
or, for a pure nogc allocation policy question, to `ReviewRequired`.
Audience: owners of `src/compiler/35.semantics/perf/` and of the lint and LSP
presentation that surfaces these verdicts.

## Operator workflow
Run `<seed> test test/01_unit/compiler/semantics/loop_refactor_safety_obligations_spec.spl`.
Every scenario starts from `loop_safety_facts_verified_local_v1` (all 13
obligations discharged), breaks exactly one fact, and observes which obligation
fails, so a failure names the obligation whose guard stopped working.

## Compatibility and limitations
Idioms are built directly as `RecognizedLoopIdiomV1` values so the verifier is
specified independently of the recognizer. No HIR is involved. The verifier
never rewrites source; it only classifies a candidate.

## Verification guidance and troubleshooting
A scenario that expects `failed_obligations` to be exactly one kind and sees two
means two guards now overlap. A `VerifiedSafe` verdict where the scenario
expects `Unavailable` means a fact stopped being consulted.

## Scenarios

### loop refactor safety: verdict classification

#### discharges all 13 obligations for fresh local facts and refuses every fail-closed fact

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Evaluate a builder idiom against the verified-local facts
   - Expected: ok.all_discharged is true
   - Expected: ok.candidate.obligations.len() equals `13)  # oracle: one status per SafetyObligationKind variant, 13 variants`
   - Expected: ok.candidate.applicability equals `PerfFixApplicability.VerifiedSafe)  # oracle: zero failures is the only route... (full value in folded executable source)`
   - Expected: ok.candidate.rule_id equals `"PERF-STYLE-001")  # oracle: a safe candidate stays a style hint, not a fix r... (full value in folded executable source)`
   - Expected: ok.candidate.fix_kind equals `PerfFixKind.Refactor)  # oracle: the verifier only classifies loop-to-collect... (full value in folded executable source)`
   - Expected: ok.candidate.disabled_reason.? is false
   - Expected: ok.finding.rule_code equals `"PERF-STYLE-001")  # oracle: finding and candidate share the rule code`
   - Expected: ok.finding.stable_occurrence_id equals `"PERF-STYLE-001:f1:r1")  # oracle: occurrence id is rule:function:region`
   - Expected: ok.finding.semantic_fingerprint equals `"rev-1:dep-1")  # oracle: fingerprint is current revision joined with current... (full value in folded executable source)`
   - Expected: ok.candidate.action_id equals `"perf.loop_idiom.map:f1:r1")  # oracle: action id is perf.loop_idiom.<family>... (full value in folded executable source)`
- Evaluate the same idiom against the fail-closed facts
   - Expected: closed.all_discharged is false
   - Expected: closed.candidate.applicability equals `PerfFixApplicability.Unavailable)  # oracle: any failure with no nogc-only po... (full value in folded executable source)`
   - Expected: sf_failed(closed) equals `"collection_identity,aliasing,mutation,evaluation_order,timing_eagerness,fail... (full value in folded executable source)`
   - Expected: closed.finding.rule_code equals `"PERF-FIX-001")  # oracle: the finding mirrors the refusal rule`
   - Expected: closed.finding.message equals `closed.candidate.disabled_reason.unwrap())  # oracle: the finding message is ... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 21 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-017
step("Evaluate a builder idiom against the verified-local facts")
val ok = evaluate_loop_refactor_safety_v1(sf_idiom(LoopIdiomFamily.Map), sf_facts())
expect(ok.all_discharged).to_equal(true)  # oracle: the verified-local facts are constructed so that no obligation can fail
expect(ok.candidate.obligations.len()).to_equal(13)  # oracle: one status per SafetyObligationKind variant, 13 variants
expect(ok.candidate.applicability).to_equal(PerfFixApplicability.VerifiedSafe)  # oracle: zero failures is the only route to VerifiedSafe
expect(ok.candidate.rule_id).to_equal("PERF-STYLE-001")  # oracle: a safe candidate stays a style hint, not a fix refusal
expect(ok.candidate.fix_kind).to_equal(PerfFixKind.Refactor)  # oracle: the verifier only classifies loop-to-collection refactors
expect(ok.candidate.disabled_reason.?).to_equal(false)  # oracle: a usable candidate carries no refusal text
expect(ok.finding.rule_code).to_equal("PERF-STYLE-001")  # oracle: finding and candidate share the rule code
expect(ok.finding.stable_occurrence_id).to_equal("PERF-STYLE-001:f1:r1")  # oracle: occurrence id is rule:function:region
expect(ok.finding.semantic_fingerprint).to_equal("rev-1:dep-1")  # oracle: fingerprint is current revision joined with current dependency fingerprint
expect(ok.candidate.action_id).to_equal("perf.loop_idiom.map:f1:r1")  # oracle: action id is perf.loop_idiom.<family>:<function>:<region>
step("Evaluate the same idiom against the fail-closed facts")
val closed = evaluate_loop_refactor_safety_v1(sf_idiom(LoopIdiomFamily.Map), loop_safety_facts_fail_closed_v1())
expect(closed.all_discharged).to_equal(false)  # oracle: fail-closed facts assume the worst for every question
expect(closed.candidate.applicability).to_equal(PerfFixApplicability.Unavailable)  # oracle: any failure with no nogc-only policy cause is unavailable
expect(sf_failed(closed)).to_equal("collection_identity,aliasing,mutation,evaluation_order,timing_eagerness,failure_prefix_cleanup,control_flow_exits,capture_lifetime,output_shape_duplicates,runtime_effects,resource_restrictions,revision_currency")  # oracle: 12 of 13 fail; numeric semantics passes because no parallel reduction is requested
expect(closed.candidate.disabled_reason.unwrap()).to_start_with("PERF-FIX-001: ")  # oracle: a refusal always cites PERF-FIX-001
expect(closed.finding.rule_code).to_equal("PERF-FIX-001")  # oracle: the finding mirrors the refusal rule
expect(closed.finding.message).to_equal(closed.candidate.disabled_reason.unwrap())  # oracle: the finding message is the refusal text when one exists
```

</details>

#### builds clean fact records whose every flag is the safe value

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Read the three clean sub-records
   - Expected: fx.reads_time or fx.reads_random or fx.volatile_or_mmio or fx.lock_or_sync or fx.async_or_suspension or fx.io_effect or fx.unknown_effect is false
   - Expected: edit.from_unmapped_macro_expansion or edit.loses_inner_comments or edit.has_uncapturable_scope_or_mutable_borrow or edit.requires_missing_import_or_unsupported_syntax is false
   - Expected: res.drop_order_preserved is true
   - Expected: res.in_nogc_or_noalloc_scope or res.strict_noalloc_enforcement or res.adapter_or_closure_allocates or res.allocation_failure_observable or res.destructor_or_drop_order_observable is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-017
step("Read the three clean sub-records")
val fx = loop_runtime_effects_clean_v1()
expect(fx.reads_time or fx.reads_random or fx.volatile_or_mmio or fx.lock_or_sync or fx.async_or_suspension or fx.io_effect or fx.unknown_effect).to_equal(false)  # oracle: a clean effect record has no effect flag set
val edit = source_edit_integrity_clean_v1()
expect(edit.from_unmapped_macro_expansion or edit.loses_inner_comments or edit.has_uncapturable_scope_or_mutable_borrow or edit.requires_missing_import_or_unsupported_syntax).to_equal(false)  # oracle: a clean edit record has no integrity hazard
val res = resource_and_destructor_clean_v1()
expect(res.drop_order_preserved).to_equal(true)  # oracle: with nothing observable the drop order is trivially preserved
expect(res.in_nogc_or_noalloc_scope or res.strict_noalloc_enforcement or res.adapter_or_closure_allocates or res.allocation_failure_observable or res.destructor_or_drop_order_observable).to_equal(false)  # oracle: clean resources impose no restriction
```

</details>

### loop refactor safety: identity, aliasing and mutation

#### refuses a builder that is not fresh or whose identity an outside reference observes

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Clear builder_is_fresh_local
   - Expected: sf_failed_of(LoopIdiomFamily.Map, stale) equals `"collection_identity")  # oracle: S06 requires a fresh local builder for a bu... (full value in folded executable source)`
- Let an external reference observe the builder, with and without an in-place collect contract
   - Expected: sf_failed_of(LoopIdiomFamily.Filter, observed) equals `"collection_identity")  # oracle: a fresh collect changes object identity tha... (full value in folded executable source)`
   - Expected: sf_failed_of(LoopIdiomFamily.Filter, observed) equals `"")  # oracle: a proven in-place collect keeps the identity, so the obligatio... (full value in folded executable source)`
- Observe the accumulator identity of a fold and a search
   - Expected: sf_failed_of(LoopIdiomFamily.OrderedFold, acc_observed) equals `"collection_identity")  # oracle: a non-builder family has no in-place escape... (full value in folded executable source)`
   - Expected: sf_failed_of(LoopIdiomFamily.FilterMap, acc_observed) equals `"collection_identity")  # oracle: the filter-map builder family is judged by ... (full value in folded executable source)`
   - Expected: sf_failed_of(LoopIdiomFamily.OrderedFold, sf_facts()) equals `"")  # oracle: with no outside observer a fold passes the identity obligation`


<details>
<summary>Executable SSpec</summary>

Runnable source: 19 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-017
step("Clear builder_is_fresh_local")
var stale = sf_facts()
stale.builder_is_fresh_local = false
expect(sf_failed_of(LoopIdiomFamily.Map, stale)).to_equal("collection_identity")  # oracle: S06 requires a fresh local builder for a builder family
step("Let an external reference observe the builder, with and without an in-place collect contract")
var observed = sf_facts()
observed.external_ref_observes_builder_identity = true
expect(sf_failed_of(LoopIdiomFamily.Filter, observed)).to_equal("collection_identity")  # oracle: a fresh collect changes object identity that someone can see
observed.in_place_collect_contract_proven = true
expect(sf_failed_of(LoopIdiomFamily.Filter, observed)).to_equal("")  # oracle: a proven in-place collect keeps the identity, so the obligation holds
step("Observe the accumulator identity of a fold and a search")
var acc_observed = sf_facts()
acc_observed.external_ref_observes_builder_identity = true
expect(sf_failed_of(LoopIdiomFamily.OrderedFold, acc_observed)).to_equal("collection_identity")  # oracle: a non-builder family has no in-place escape hatch
expect(sf_failed_of(LoopIdiomFamily.FilterMap, acc_observed)).to_equal("collection_identity")  # oracle: the filter-map builder family is judged by the builder rules
expect(sf_failed_of(LoopIdiomFamily.OrderedFold, sf_facts())).to_equal("")  # oracle: with no outside observer a fold passes the identity obligation
val reason = sf_reason_of(evaluate_loop_refactor_safety_v1(sf_idiom(LoopIdiomFamily.OrderedFold), acc_observed), SafetyObligationKind.CollectionIdentity)
expect(reason).to_contain("accumulator object identity")  # oracle: the fold branch names the accumulator, not the builder
```

</details>

#### refuses input and output aliasing, partial-output observation and aliased captures

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Alias input and output through the idiom and through the facts
   - Expected: sf_failed(evaluate_loop_refactor_safety_v1(idiom_alias, base)) equals `"aliasing")  # oracle: S03 the iterated source is the output builder`
   - Expected: sf_failed_of(LoopIdiomFamily.Map, fact_alias) equals `"aliasing")  # oracle: the fact form of the same hazard`
- Observe the partially built output
   - Expected: sf_failed_of(LoopIdiomFamily.Map, partial) equals `"aliasing")  # oracle: S04 a callback that sees the half-built output cannot ... (full value in folded executable source)`
   - Expected: sf_failed(evaluate_loop_refactor_safety_v1(body_ref, base)) equals `"aliasing")  # oracle: a builder body that reads its own target observes the ... (full value in folded executable source)`
   - Expected: sf_failed(evaluate_loop_refactor_safety_v1(fold_ref, base)) equals `"")  # oracle: a fold reads its accumulator by design, so the body reference ... (full value in folded executable source)`
- Let a capture alias the iteration state
   - Expected: sf_failed_of(LoopIdiomFamily.Map, capture) equals `"aliasing")  # oracle: captures that may alias mutable iteration state are re... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 24 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-017
step("Alias input and output through the idiom and through the facts")
val base = sf_facts()
var idiom_alias = sf_idiom(LoopIdiomFamily.Map)
idiom_alias.source_aliases_target_binding = true
expect(sf_failed(evaluate_loop_refactor_safety_v1(idiom_alias, base))).to_equal("aliasing")  # oracle: S03 the iterated source is the output builder
var fact_alias = base
fact_alias.input_aliases_output = true
expect(sf_failed_of(LoopIdiomFamily.Map, fact_alias)).to_equal("aliasing")  # oracle: the fact form of the same hazard
step("Observe the partially built output")
var partial = base
partial.callback_observes_partial_output = true
expect(sf_failed_of(LoopIdiomFamily.Map, partial)).to_equal("aliasing")  # oracle: S04 a callback that sees the half-built output cannot become a collect
var body_ref = sf_idiom(LoopIdiomFamily.Filter)
body_ref.body_references_target_binding = true
expect(sf_failed(evaluate_loop_refactor_safety_v1(body_ref, base))).to_equal("aliasing")  # oracle: a builder body that reads its own target observes the partial output
var fold_ref = sf_idiom(LoopIdiomFamily.OrderedFold)
fold_ref.body_references_target_binding = true
expect(sf_failed(evaluate_loop_refactor_safety_v1(fold_ref, base))).to_equal("")  # oracle: a fold reads its accumulator by design, so the body reference is not a hazard
step("Let a capture alias the iteration state")
var capture = base
capture.captured_aliases_disjoint = false
expect(sf_failed_of(LoopIdiomFamily.Map, capture)).to_equal("aliasing")  # oracle: captures that may alias mutable iteration state are refused
expect(sf_reason_of(evaluate_loop_refactor_safety_v1(sf_idiom(LoopIdiomFamily.Map), capture), SafetyObligationKind.Aliasing)).to_contain("captured references")  # oracle: the capture branch has its own reason text
```

</details>

#### refuses a callback that mutates the iterated source

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Set callback_mutates_iterated_source
   - Expected: sf_failed_of(LoopIdiomFamily.Map, mutating) equals `"mutation")  # oracle: invalidating the iterator state is the only mutation h... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-017
step("Set callback_mutates_iterated_source")
var mutating = sf_facts()
mutating.callback_mutates_iterated_source = true
expect(sf_failed_of(LoopIdiomFamily.Map, mutating)).to_equal("mutation")  # oracle: invalidating the iterator state is the only mutation hazard modelled
```

</details>

### loop refactor safety: order, timing and failure behaviour

#### refuses lost evaluation order and inexact short-circuit consumption for search families only

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Clear evaluation_order_preserved
   - Expected: sf_failed_of(LoopIdiomFamily.Map, reordered) equals `"evaluation_order")  # oracle: callback order must survive the rewrite`
- Clear short_circuit_consumption_exact for each family
   - Expected: sf_failed_of(LoopIdiomFamily.AnySearch, lazy) equals `"evaluation_order")  # oracle: S12 any() must stop consuming at the same element`
   - Expected: sf_failed_of(LoopIdiomFamily.AllSearch, lazy) equals `"evaluation_order")  # oracle: all() short-circuits like any(`
   - Expected: sf_failed_of(LoopIdiomFamily.FindSearch, lazy) equals `"evaluation_order")  # oracle: find() short-circuits like any(`
   - Expected: sf_failed_of(LoopIdiomFamily.Map, lazy) equals `"")  # oracle: a map consumes the whole input, so the prefix question does no... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-017
step("Clear evaluation_order_preserved")
var reordered = sf_facts()
reordered.evaluation_order_preserved = false
expect(sf_failed_of(LoopIdiomFamily.Map, reordered)).to_equal("evaluation_order")  # oracle: callback order must survive the rewrite
step("Clear short_circuit_consumption_exact for each family")
var lazy = sf_facts()
lazy.short_circuit_consumption_exact = false
expect(sf_failed_of(LoopIdiomFamily.AnySearch, lazy)).to_equal("evaluation_order")  # oracle: S12 any() must stop consuming at the same element
expect(sf_failed_of(LoopIdiomFamily.AllSearch, lazy)).to_equal("evaluation_order")  # oracle: all() short-circuits like any()
expect(sf_failed_of(LoopIdiomFamily.FindSearch, lazy)).to_equal("evaluation_order")  # oracle: find() short-circuits like any()
expect(sf_failed_of(LoopIdiomFamily.Map, lazy)).to_equal("")  # oracle: a map consumes the whole input, so the prefix question does not arise
```

</details>

#### refuses a reassociated reduction whenever it is not provably legal

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Request a reassociated reduction over a non-associative recurrence
   - Expected: sf_failed(non_assoc) equals `"evaluation_order,numeric_semantics")  # oracle: both the order and the numer... (full value in folded executable source)`
- Request it with an unproven algebra
- Request it over standard float, checked integer, and explicit fast-math domains
   - Expected: sf_failed(checked) equals `"evaluation_order,failure_prefix_cleanup,numeric_semantics")  # oracle: a rea... (full value in folded executable source)`
   - Expected: sf_failed_of(LoopIdiomFamily.OrderedFold, par) equals `"")  # oracle: explicit fast-math plus an associative recurrence is the legal... (full value in folded executable source)`
   - Expected: sf_failed_of(LoopIdiomFamily.OrderedFold, par) equals `"")  # oracle: wrapping integer arithmetic is associative, so reassociation i... (full value in folded executable source)`
- Add a runtime effect or a fallible step to an otherwise legal reduction


<details>
<summary>Executable SSpec</summary>

Runnable source: 32 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-017
step("Request a reassociated reduction over a non-associative recurrence")
var par = sf_facts()
par.requests_parallel_or_reassociated_reduction = true
par.recurrence_algebra = RecurrenceAlgebraKind.NonAssociative
val non_assoc = evaluate_loop_refactor_safety_v1(sf_idiom(LoopIdiomFamily.OrderedFold), par)
expect(sf_failed(non_assoc)).to_equal("evaluation_order,numeric_semantics")  # oracle: both the order and the numeric obligation consult the same legality check
expect(sf_reason_of(non_assoc, SafetyObligationKind.NumericSemantics)).to_contain("non-associative")  # oracle: S08 names subtraction-like recurrences
step("Request it with an unproven algebra")
par.recurrence_algebra = RecurrenceAlgebraKind.NotApplicable
expect(sf_reason_of(evaluate_loop_refactor_safety_v1(sf_idiom(LoopIdiomFamily.OrderedFold), par), SafetyObligationKind.NumericSemantics)).to_contain("not proven associative")  # oracle: an algebra that was never classified is not assumed associative
step("Request it over standard float, checked integer, and explicit fast-math domains")
par.recurrence_algebra = RecurrenceAlgebraKind.AssociativeOnly
par.numeric_domain = NumericDomainKind.FloatStandard
expect(sf_reason_of(evaluate_loop_refactor_safety_v1(sf_idiom(LoopIdiomFamily.OrderedFold), par), SafetyObligationKind.NumericSemantics)).to_contain("cancellation-sensitive")  # oracle: S09 IEEE float folds are order sensitive
par.numeric_domain = NumericDomainKind.CheckedInteger
val checked = evaluate_loop_refactor_safety_v1(sf_idiom(LoopIdiomFamily.OrderedFold), par)
expect(sf_reason_of(checked, SafetyObligationKind.NumericSemantics)).to_contain("overflow traps")  # oracle: S10 checked integers trap in sequential order
expect(sf_failed(checked)).to_equal("evaluation_order,failure_prefix_cleanup,numeric_semantics")  # oracle: a reassociated checked fold also changes where the overflow trap fires
par.numeric_domain = NumericDomainKind.FloatExplicitFastMath
expect(sf_failed_of(LoopIdiomFamily.OrderedFold, par)).to_equal("")  # oracle: explicit fast-math plus an associative recurrence is the legal case
par.numeric_domain = NumericDomainKind.WrappingOrUncheckedInt
expect(sf_failed_of(LoopIdiomFamily.OrderedFold, par)).to_equal("")  # oracle: wrapping integer arithmetic is associative, so reassociation is legal
step("Add a runtime effect or a fallible step to an otherwise legal reduction")
par.runtime_effects.reads_time = true
expect(sf_reason_of(evaluate_loop_refactor_safety_v1(sf_idiom(LoopIdiomFamily.OrderedFold), par), SafetyObligationKind.NumericSemantics)).to_contain("runtime effects forbid")  # oracle: S11 an effectful step cannot be reordered
for which in ["random", "volatile", "lock", "async", "io", "unknown"]:
    par.runtime_effects = sf_fx(which)
    expect(sf_reason_of(evaluate_loop_refactor_safety_v1(sf_idiom(LoopIdiomFamily.OrderedFold), par), SafetyObligationKind.NumericSemantics)).to_contain("runtime effects forbid")  # oracle: each of the seven effect flags alone blocks reassociation
par.runtime_effects = loop_runtime_effects_clean_v1()
par.callback_may_fail = true
expect(sf_reason_of(evaluate_loop_refactor_safety_v1(sf_idiom(LoopIdiomFamily.OrderedFold), par), SafetyObligationKind.NumericSemantics)).to_contain("fallible step callback")  # oracle: a step that can fail has an observable order
```

</details>

#### requires a terminal consumer at the original execution point

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Clear each of the three eagerness facts
   - Expected: sf_failed_of(LoopIdiomFamily.Map, lazy_exec) equals `"timing_eagerness")  # oracle: S02 deferring the loop changes when effects run`
   - Expected: sf_failed_of(LoopIdiomFamily.Map, no_consumer) equals `"timing_eagerness")  # oracle: no terminal consumer means the pipeline never ... (full value in folded executable source)`
   - Expected: sf_failed(evaluate_loop_refactor_safety_v1(idiom_no_consumer, sf_facts())) equals `"timing_eagerness")  # oracle: the idiom side of the same fact`
- Offer a builder replacement that does not end in .collect()
   - Expected: sf_failed(bad_preview) equals `"timing_eagerness")  # oracle: a lazy adapter chain is not an eager builder`
   - Expected: sf_failed(evaluate_loop_refactor_safety_v1(fold_no_collect, sf_facts())) equals `"")  # oracle: only builder families must end in collect; a fold ends in fold`


<details>
<summary>Executable SSpec</summary>

Runnable source: 20 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-017
step("Clear each of the three eagerness facts")
var lazy_exec = sf_facts()
lazy_exec.eager_execution_preserved = false
expect(sf_failed_of(LoopIdiomFamily.Map, lazy_exec)).to_equal("timing_eagerness")  # oracle: S02 deferring the loop changes when effects run
var no_consumer = sf_facts()
no_consumer.has_eager_terminal_consumer = false
expect(sf_failed_of(LoopIdiomFamily.Map, no_consumer)).to_equal("timing_eagerness")  # oracle: no terminal consumer means the pipeline never runs
var idiom_no_consumer = sf_idiom(LoopIdiomFamily.Map)
idiom_no_consumer.has_terminal_consumer = false
expect(sf_failed(evaluate_loop_refactor_safety_v1(idiom_no_consumer, sf_facts()))).to_equal("timing_eagerness")  # oracle: the idiom side of the same fact
step("Offer a builder replacement that does not end in .collect()")
var no_collect = sf_idiom(LoopIdiomFamily.Map)
no_collect.replacement_preview = "out = items.iter().map(x -> x * 2)"
val bad_preview = evaluate_loop_refactor_safety_v1(no_collect, sf_facts())
expect(sf_failed(bad_preview)).to_equal("timing_eagerness")  # oracle: a lazy adapter chain is not an eager builder
expect(sf_reason_of(bad_preview, SafetyObligationKind.TimingEagerness)).to_contain(".collect()")  # oracle: the reason names the missing terminal
var fold_no_collect = sf_idiom(LoopIdiomFamily.OrderedFold)
fold_no_collect.replacement_preview = "acc = items.iter().fold(0, (acc, x) -> acc + x)"
expect(sf_failed(evaluate_loop_refactor_safety_v1(fold_no_collect, sf_facts()))).to_equal("")  # oracle: only builder families must end in collect; a fold ends in fold
```

</details>

#### refuses failure paths whose partial output, error order or cleanup would change

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Make the callback fallible with an observable prefix, then with lost cleanup or error order
   - Expected: sf_failed_of(LoopIdiomFamily.Map, prefix) equals `"failure_prefix_cleanup")  # oracle: S05 a failing callback leaves a visible ... (full value in folded executable source)`
   - Expected: sf_failed_of(LoopIdiomFamily.Map, cleanup) equals `"failure_prefix_cleanup")  # oracle: scope cleanup order is part of the failu... (full value in folded executable source)`
   - Expected: sf_failed_of(LoopIdiomFamily.Map, errors) equals `"failure_prefix_cleanup")  # oracle: which error surfaces first must not change`
   - Expected: sf_failed_of(LoopIdiomFamily.Map, safe_fail) equals `"")  # oracle: a fallible callback with every ordering fact preserved is acce... (full value in folded executable source)`
   - Expected: sf_failed(evaluate_loop_refactor_safety_v1(throws, throw_facts)) equals `"failure_prefix_cleanup")  # oracle: a throw or try in the body makes the cal... (full value in folded executable source)`
- Lose iterator cleanup in a search, and in a map
   - Expected: sf_failed_of(LoopIdiomFamily.AnySearch, iter_cleanup) equals `"failure_prefix_cleanup")  # oracle: S12 a short-circuit search changes when ... (full value in folded executable source)`
   - Expected: sf_failed_of(LoopIdiomFamily.Map, iter_cleanup) equals `"")  # oracle: a full traversal always finalizes the iterator`
- Alter an observable destructor order
   - Expected: sf_failed_of(LoopIdiomFamily.Map, drops) equals `"failure_prefix_cleanup,resource_restrictions")  # oracle: S18 both the clean... (full value in folded executable source)`
   - Expected: sf_failed_of(LoopIdiomFamily.Map, drops) equals `"")  # oracle: an observable destructor whose order is preserved is fine`


<details>
<summary>Executable SSpec</summary>

Runnable source: 34 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-017
step("Make the callback fallible with an observable prefix, then with lost cleanup or error order")
var prefix = sf_facts()
prefix.callback_may_fail = true
prefix.partial_prefix_observable_on_failure = true
expect(sf_failed_of(LoopIdiomFamily.Map, prefix)).to_equal("failure_prefix_cleanup")  # oracle: S05 a failing callback leaves a visible partial output
var cleanup = sf_facts()
cleanup.callback_may_fail = true
cleanup.cleanup_order_preserved_on_failure = false
expect(sf_failed_of(LoopIdiomFamily.Map, cleanup)).to_equal("failure_prefix_cleanup")  # oracle: scope cleanup order is part of the failure behaviour
var errors = sf_facts()
errors.callback_may_fail = true
errors.error_order_preserved = false
expect(sf_failed_of(LoopIdiomFamily.Map, errors)).to_equal("failure_prefix_cleanup")  # oracle: which error surfaces first must not change
var safe_fail = sf_facts()
safe_fail.callback_may_fail = true
expect(sf_failed_of(LoopIdiomFamily.Map, safe_fail)).to_equal("")  # oracle: a fallible callback with every ordering fact preserved is acceptable
var throws = sf_idiom(LoopIdiomFamily.Map)
throws.has_throw_or_try = true
var throw_facts = sf_facts()
throw_facts.partial_prefix_observable_on_failure = true
expect(sf_failed(evaluate_loop_refactor_safety_v1(throws, throw_facts))).to_equal("failure_prefix_cleanup")  # oracle: a throw or try in the body makes the callback fallible even when the facts say it is not
step("Lose iterator cleanup in a search, and in a map")
var iter_cleanup = sf_facts()
iter_cleanup.iterator_cleanup_preserved = false
expect(sf_failed_of(LoopIdiomFamily.AnySearch, iter_cleanup)).to_equal("failure_prefix_cleanup")  # oracle: S12 a short-circuit search changes when the iterator is finalized
expect(sf_failed_of(LoopIdiomFamily.Map, iter_cleanup)).to_equal("")  # oracle: a full traversal always finalizes the iterator
step("Alter an observable destructor order")
var drops = sf_facts()
drops.resources.destructor_or_drop_order_observable = true
drops.resources.drop_order_preserved = false
expect(sf_failed_of(LoopIdiomFamily.Map, drops)).to_equal("failure_prefix_cleanup,resource_restrictions")  # oracle: S18 both the cleanup and the resource obligation see the lost drop order
drops.resources.drop_order_preserved = true
expect(sf_failed_of(LoopIdiomFamily.Map, drops)).to_equal("")  # oracle: an observable destructor whose order is preserved is fine
```

</details>

### loop refactor safety: exits, edits and output shape

<details>
<summary>Advanced: refuses unmodeled loop exits and returns that are not part of a search</summary>

#### refuses unmodeled loop exits and returns that are not part of a search

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Set the unmodeled-exit fact, then the idiom break and inner-return flags
   - Expected: sf_failed_of(LoopIdiomFamily.Map, exits) equals `"control_flow_exits")  # oracle: a multi-exit loop has no collect equivalent`
   - Expected: sf_failed(evaluate_loop_refactor_safety_v1(brk, sf_facts())) equals `"control_flow_exits")  # oracle: break and continue cut the traversal short`
   - Expected: sf_failed(evaluate_loop_refactor_safety_v1(ret_map, sf_facts())) equals `"control_flow_exits")  # oracle: a map with an inner return is not a full tra... (full value in folded executable source)`
   - Expected: sf_failed(evaluate_loop_refactor_safety_v1(ret_search, sf_facts())) equals `"")  # oracle: an early return is exactly what a search family models`


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-017
step("Set the unmodeled-exit fact, then the idiom break and inner-return flags")
var exits = sf_facts()
exits.has_unmodeled_control_flow_exit = true
expect(sf_failed_of(LoopIdiomFamily.Map, exits)).to_equal("control_flow_exits")  # oracle: a multi-exit loop has no collect equivalent
var brk = sf_idiom(LoopIdiomFamily.Map)
brk.has_break_or_continue = true
expect(sf_failed(evaluate_loop_refactor_safety_v1(brk, sf_facts()))).to_equal("control_flow_exits")  # oracle: break and continue cut the traversal short
var ret_map = sf_idiom(LoopIdiomFamily.Map)
ret_map.has_inner_return = true
expect(sf_failed(evaluate_loop_refactor_safety_v1(ret_map, sf_facts()))).to_equal("control_flow_exits")  # oracle: a map with an inner return is not a full traversal
var ret_search = sf_idiom(LoopIdiomFamily.FindSearch)
ret_search.has_inner_return = true
expect(sf_failed(evaluate_loop_refactor_safety_v1(ret_search, sf_facts()))).to_equal("")  # oracle: an early return is exactly what a search family models
```

</details>


</details>

#### refuses source edits that lose comments, scope or syntax

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Raise each source-edit hazard on its own
   - Expected: sf_failed_of(LoopIdiomFamily.Map, syntax) equals `"capture_lifetime")  # oracle: each hazard fails only the capture obligation`


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-017
step("Raise each source-edit hazard on its own")
var expanded = sf_facts()
expanded.source_edit.from_unmapped_macro_expansion = true
expect(sf_reason_of(evaluate_loop_refactor_safety_v1(sf_idiom(LoopIdiomFamily.Map), expanded), SafetyObligationKind.CaptureLifetime)).to_contain("macro expansion")  # oracle: S15 an unmapped expansion has no stable source text to edit
var comments = sf_facts()
comments.source_edit.loses_inner_comments = true
expect(sf_reason_of(evaluate_loop_refactor_safety_v1(sf_idiom(LoopIdiomFamily.Map), comments), SafetyObligationKind.CaptureLifetime)).to_contain("comments")  # oracle: the rewrite would delete user comments
var scope = sf_facts()
scope.source_edit.has_uncapturable_scope_or_mutable_borrow = true
expect(sf_reason_of(evaluate_loop_refactor_safety_v1(sf_idiom(LoopIdiomFamily.Map), scope), SafetyObligationKind.CaptureLifetime)).to_contain("cannot legally capture")  # oracle: a closure cannot capture the loop's locals
var syntax = sf_facts()
syntax.source_edit.requires_missing_import_or_unsupported_syntax = true
expect(sf_reason_of(evaluate_loop_refactor_safety_v1(sf_idiom(LoopIdiomFamily.Map), syntax), SafetyObligationKind.CaptureLifetime)).to_contain("unavailable import")  # oracle: the replacement needs something the file lacks
expect(sf_failed_of(LoopIdiomFamily.Map, syntax)).to_equal("capture_lifetime")  # oracle: each hazard fails only the capture obligation
```

</details>

#### keeps output shape, duplicates and the seed of named aggregations

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Lose output shape, then the empty-input fallback
   - Expected: sf_failed_of(LoopIdiomFamily.Map, shape) equals `"output_shape_duplicates")  # oracle: duplicates and order must survive`
   - Expected: sf_failed_of(LoopIdiomFamily.FindSearch, fallback) equals `"output_shape_duplicates")  # oracle: a find with no hit must still return it... (full value in folded executable source)`
- Propose a named aggregation with a non-identity seed, then min and max with and without a non-empty proof
   - Expected: sf_failed_of(LoopIdiomFamily.OrderedFold, named) equals `"")  # oracle: an identity seed makes sum equal to the fold`
   - Expected: sf_failed_of(LoopIdiomFamily.OrderedFold, named) equals `"output_shape_duplicates")  # oracle: max has the same empty-input hazard as min`
   - Expected: sf_failed_of(LoopIdiomFamily.OrderedFold, named) equals `"")  # oracle: a non-empty proof removes the empty-input hazard`


<details>
<summary>Executable SSpec</summary>

Runnable source: 20 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-017
step("Lose output shape, then the empty-input fallback")
var shape = sf_facts()
shape.output_shape_and_duplicates_preserved = false
expect(sf_failed_of(LoopIdiomFamily.Map, shape)).to_equal("output_shape_duplicates")  # oracle: duplicates and order must survive
var fallback = sf_facts()
fallback.fallback_preserved_on_empty_or_miss = false
expect(sf_failed_of(LoopIdiomFamily.FindSearch, fallback)).to_equal("output_shape_duplicates")  # oracle: a find with no hit must still return its fallback
step("Propose a named aggregation with a non-identity seed, then min and max with and without a non-empty proof")
var named = sf_facts()
named.proposed_named_aggregation = "sum"
expect(sf_reason_of(evaluate_loop_refactor_safety_v1(sf_idiom(LoopIdiomFamily.OrderedFold), named), SafetyObligationKind.OutputShapeDuplicates)).to_contain("non-identity seed")  # oracle: S07 sum assumes a zero seed
named.seed_is_identity_for_named_agg = true
expect(sf_failed_of(LoopIdiomFamily.OrderedFold, named)).to_equal("")  # oracle: an identity seed makes sum equal to the fold
named.proposed_named_aggregation = "min"
expect(sf_reason_of(evaluate_loop_refactor_safety_v1(sf_idiom(LoopIdiomFamily.OrderedFold), named), SafetyObligationKind.OutputShapeDuplicates)).to_contain("empty-input behavior")  # oracle: min of nothing differs from the seed
named.proposed_named_aggregation = "max"
expect(sf_failed_of(LoopIdiomFamily.OrderedFold, named)).to_equal("output_shape_duplicates")  # oracle: max has the same empty-input hazard as min
named.input_proven_non_empty = true
expect(sf_failed_of(LoopIdiomFamily.OrderedFold, named)).to_equal("")  # oracle: a non-empty proof removes the empty-input hazard
```

</details>

### loop refactor safety: runtime effects, resources and revisions

#### refuses conversions that cross an effect the closure adapter cannot carry

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Raise unknown, async, volatile, lock and contract-changing effects one at a time
   - Expected: sf_failed(evaluate_loop_refactor_safety_v1(awaits, sf_facts())) equals `"runtime_effects")  # oracle: an await or yield in the body is the idiom-side... (full value in folded executable source)`
- Read time, random or I/O under sequential eager execution, then under deferred or reassociated execution
   - Expected: sf_failed_of(LoopIdiomFamily.Map, fx) equals `"")  # oracle: an eager sequential traversal runs each effect once in order, ... (full value in folded executable source)`
   - Expected: sf_failed_of(LoopIdiomFamily.Map, deferred) equals `"timing_eagerness,runtime_effects")  # oracle: deferred execution loses the t... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 36 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-017
step("Raise unknown, async, volatile, lock and contract-changing effects one at a time")
var unknown = sf_facts()
unknown.runtime_effects.unknown_effect = true
expect(sf_reason_of(evaluate_loop_refactor_safety_v1(sf_idiom(LoopIdiomFamily.Map), unknown), SafetyObligationKind.RuntimeEffects)).to_contain("unknown callback runtime effect")  # oracle: S11 unknown effects fail closed
var async_fx = sf_facts()
async_fx.runtime_effects.async_or_suspension = true
expect(sf_reason_of(evaluate_loop_refactor_safety_v1(sf_idiom(LoopIdiomFamily.Map), async_fx), SafetyObligationKind.RuntimeEffects)).to_contain("suspension")  # oracle: a synchronous adapter cannot suspend
var awaits = sf_idiom(LoopIdiomFamily.Map)
awaits.has_await_or_yield = true
expect(sf_failed(evaluate_loop_refactor_safety_v1(awaits, sf_facts()))).to_equal("runtime_effects")  # oracle: an await or yield in the body is the idiom-side suspension signal
var volatile = sf_facts()
volatile.runtime_effects.volatile_or_mmio = true
expect(sf_reason_of(evaluate_loop_refactor_safety_v1(sf_idiom(LoopIdiomFamily.Map), volatile), SafetyObligationKind.RuntimeEffects)).to_contain("volatile")  # oracle: MMIO access order is architectural
var lock = sf_facts()
lock.runtime_effects.lock_or_sync = true
expect(sf_reason_of(evaluate_loop_refactor_safety_v1(sf_idiom(LoopIdiomFamily.Map), lock), SafetyObligationKind.RuntimeEffects)).to_contain("lock/synchronization")  # oracle: a closure must not run inside a lock scope
var contract = sf_facts()
contract.conversion_alters_effect_contract = true
expect(sf_reason_of(evaluate_loop_refactor_safety_v1(sf_idiom(LoopIdiomFamily.Map), contract), SafetyObligationKind.RuntimeEffects)).to_contain("effect ordering or count")  # oracle: the conversion itself changes effect count
step("Read time, random or I/O under sequential eager execution, then under deferred or reassociated execution")
for which in ["time", "random", "io"]:
    var fx = sf_facts()
    if which == "time":
        fx.runtime_effects.reads_time = true
    elif which == "random":
        fx.runtime_effects.reads_random = true
    else:
        fx.runtime_effects.io_effect = true
    expect(sf_failed_of(LoopIdiomFamily.Map, fx)).to_equal("")  # oracle: an eager sequential traversal runs each effect once in order, which a collect preserves
    var deferred = fx
    deferred.eager_execution_preserved = false
    expect(sf_failed_of(LoopIdiomFamily.Map, deferred)).to_equal("timing_eagerness,runtime_effects")  # oracle: deferred execution loses the timing and the effect order
    var parallel = fx
    parallel.requests_parallel_or_reassociated_reduction = true
    expect(sf_reason_of(evaluate_loop_refactor_safety_v1(sf_idiom(LoopIdiomFamily.Map), parallel), SafetyObligationKind.RuntimeEffects)).to_contain("deferred or parallelized")  # oracle: a reassociated reduction cannot keep a time/random/io order
```

</details>

#### applies nogc and destructor limits and downgrades a pure allocation question to review

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Allocate in a nogc scope with and without strict enforcement
   - Expected: sf_failed(review) equals `"resource_restrictions")  # oracle: S18 the only failure is the nogc allocati... (full value in folded executable source)`
   - Expected: review.candidate.applicability equals `PerfFixApplicability.ReviewRequired)  # oracle: a policy-only nogc question i... (full value in folded executable source)`
   - Expected: review.candidate.rule_id equals `"PERF-STYLE-001")  # oracle: review-required candidates keep the style rule code`
   - Expected: review.candidate.disabled_reason.? is false
   - Expected: review.finding.message equals `review.candidate.resource_tradeoff_note)  # oracle: with no refusal the findi... (full value in folded executable source)`
   - Expected: evaluate_loop_refactor_safety_v1(sf_idiom(LoopIdiomFamily.Map), strict).candidate.applicability equals `PerfFixApplicability.Unavailable)  # oracle: strict no-alloc enforcement turn... (full value in folded executable source)`
- Add an observable allocation failure
   - Expected: failing.candidate.applicability equals `PerfFixApplicability.Unavailable)  # oracle: an observable allocation failure... (full value in folded executable source)`
- Allocate with an observable failure but no nogc scope, and use a nogc scope or observable failure without an allocating adapter
   - Expected: sf_failed(heap_res) equals `"resource_restrictions")  # oracle: an allocating adapter with observable all... (full value in folded executable source)`
   - Expected: heap_res.candidate.applicability equals `PerfFixApplicability.Unavailable)  # oracle: outside a nogc scope there is no... (full value in folded executable source)`
   - Expected: sf_failed_of(LoopIdiomFamily.Map, quiet_nogc) equals `"")  # oracle: a nogc scope only restricts adapters that allocate`
   - Expected: sf_failed_of(LoopIdiomFamily.Map, quiet_observable) equals `"")  # oracle: observable allocation failure only matters when the adapter al... (full value in folded executable source)`
- Fail a second obligation next to the nogc rule
   - Expected: evaluate_loop_refactor_safety_v1(sf_idiom(LoopIdiomFamily.Map), two).candidate.applicability equals `PerfFixApplicability.Unavailable)  # oracle: review is offered only when the ... (full value in folded executable source)`
- Allocate with no nogc scope at all
   - Expected: sf_failed_of(LoopIdiomFamily.Map, heap) equals `"")  # oracle: allocation is unrestricted outside a nogc scope`
- Set an observable destructor whose order is preserved beside the nogc rule
   - Expected: evaluate_loop_refactor_safety_v1(sf_idiom(LoopIdiomFamily.Map), preserved).candidate.applicability equals `PerfFixApplicability.ReviewRequired)  # oracle: a preserved drop order does n... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 47 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-017
step("Allocate in a nogc scope with and without strict enforcement")
var nogc = sf_facts()
nogc.resources.in_nogc_or_noalloc_scope = true
nogc.resources.adapter_or_closure_allocates = true
val review = evaluate_loop_refactor_safety_v1(sf_idiom(LoopIdiomFamily.Map), nogc)
expect(sf_failed(review)).to_equal("resource_restrictions")  # oracle: S18 the only failure is the nogc allocation rule
expect(review.candidate.applicability).to_equal(PerfFixApplicability.ReviewRequired)  # oracle: a policy-only nogc question is a human decision, not a refusal
expect(review.candidate.rule_id).to_equal("PERF-STYLE-001")  # oracle: review-required candidates keep the style rule code
expect(review.candidate.resource_tradeoff_note).to_end_with("Resource review required: closure/adapter allocation inside nogc scope (S18).")  # oracle: the note appends the nogc caveat to the neutral tradeoff text
expect(review.candidate.disabled_reason.?).to_equal(false)  # oracle: review-required is not disabled
expect(review.finding.message).to_equal(review.candidate.resource_tradeoff_note)  # oracle: with no refusal the finding message is the tradeoff note
var strict = nogc
strict.resources.strict_noalloc_enforcement = true
expect(evaluate_loop_refactor_safety_v1(sf_idiom(LoopIdiomFamily.Map), strict).candidate.applicability).to_equal(PerfFixApplicability.Unavailable)  # oracle: strict no-alloc enforcement turns the policy question into a refusal
step("Add an observable allocation failure")
var alloc_fail = nogc
alloc_fail.resources.allocation_failure_observable = true
val failing = evaluate_loop_refactor_safety_v1(sf_idiom(LoopIdiomFamily.Map), alloc_fail)
expect(failing.candidate.applicability).to_equal(PerfFixApplicability.Unavailable)  # oracle: an observable allocation failure is never a pure policy question
expect(sf_reason_of(failing, SafetyObligationKind.ResourceRestrictions)).to_contain("allocation failure is observable")  # oracle: the observable-failure rule fires before the nogc rule
step("Allocate with an observable failure but no nogc scope, and use a nogc scope or observable failure without an allocating adapter")
var observable_heap = sf_facts()
observable_heap.resources.allocation_failure_observable = true
observable_heap.resources.adapter_or_closure_allocates = true
val heap_res = evaluate_loop_refactor_safety_v1(sf_idiom(LoopIdiomFamily.Map), observable_heap)
expect(sf_failed(heap_res)).to_equal("resource_restrictions")  # oracle: an allocating adapter with observable allocation failure breaks the resource rule anywhere
expect(heap_res.candidate.applicability).to_equal(PerfFixApplicability.Unavailable)  # oracle: outside a nogc scope there is no policy question to review
var quiet_nogc = sf_facts()
quiet_nogc.resources.in_nogc_or_noalloc_scope = true
expect(sf_failed_of(LoopIdiomFamily.Map, quiet_nogc)).to_equal("")  # oracle: a nogc scope only restricts adapters that allocate
var quiet_observable = sf_facts()
quiet_observable.resources.allocation_failure_observable = true
expect(sf_failed_of(LoopIdiomFamily.Map, quiet_observable)).to_equal("")  # oracle: observable allocation failure only matters when the adapter allocates
step("Fail a second obligation next to the nogc rule")
var two = nogc
two.callback_mutates_iterated_source = true
expect(evaluate_loop_refactor_safety_v1(sf_idiom(LoopIdiomFamily.Map), two).candidate.applicability).to_equal(PerfFixApplicability.Unavailable)  # oracle: review is offered only when the resource rule is the sole failure
step("Allocate with no nogc scope at all")
var heap = sf_facts()
heap.resources.adapter_or_closure_allocates = true
expect(sf_failed_of(LoopIdiomFamily.Map, heap)).to_equal("")  # oracle: allocation is unrestricted outside a nogc scope
step("Set an observable destructor whose order is preserved beside the nogc rule")
var preserved = nogc
preserved.resources.destructor_or_drop_order_observable = true
preserved.resources.drop_order_preserved = true
expect(evaluate_loop_refactor_safety_v1(sf_idiom(LoopIdiomFamily.Map), preserved).candidate.applicability).to_equal(PerfFixApplicability.ReviewRequired)  # oracle: a preserved drop order does not block the review verdict
```

</details>

#### requires the analyzed revision and dependency fingerprint to be current

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Blank the expected revision, mismatch it, then do the same for the dependency fingerprint
   - Expected: sf_failed_of(LoopIdiomFamily.Map, blank_rev) equals `"revision_currency")  # oracle: an empty expected revision proves nothing, ev... (full value in folded executable source)`
   - Expected: sf_failed(stale) equals `"revision_currency")  # oracle: a changed callee model invalidates the verdict`
   - Expected: stale.candidate.dependency_fingerprint equals `"dep-2")  # oracle: the candidate is stamped with the current fingerprint, no... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 18 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-019
step("Blank the expected revision, mismatch it, then do the same for the dependency fingerprint")
var blank_rev = sf_facts()
blank_rev.expected_semantic_revision = ""
blank_rev.current_semantic_revision = ""
expect(sf_failed_of(LoopIdiomFamily.Map, blank_rev)).to_equal("revision_currency")  # oracle: an empty expected revision proves nothing, even when it equals the current one
var moved = sf_facts()
moved.current_semantic_revision = "rev-2"
expect(sf_reason_of(evaluate_loop_refactor_safety_v1(sf_idiom(LoopIdiomFamily.Map), moved), SafetyObligationKind.RevisionCurrency)).to_contain("semantic revision is stale")  # oracle: the source changed since discovery
var blank_dep = sf_facts()
blank_dep.expected_dependency_fingerprint = ""
blank_dep.current_dependency_fingerprint = ""
expect(sf_reason_of(evaluate_loop_refactor_safety_v1(sf_idiom(LoopIdiomFamily.Map), blank_dep), SafetyObligationKind.RevisionCurrency)).to_contain("dependency fingerprint changed")  # oracle: an empty expected fingerprint is treated as changed
var dep_moved = sf_facts()
dep_moved.current_dependency_fingerprint = "dep-2"
val stale = evaluate_loop_refactor_safety_v1(sf_idiom(LoopIdiomFamily.Map), dep_moved)
expect(sf_failed(stale)).to_equal("revision_currency")  # oracle: a changed callee model invalidates the verdict
expect(stale.candidate.dependency_fingerprint).to_equal("dep-2")  # oracle: the candidate is stamped with the current fingerprint, not the discovered one
```

</details>

### loop refactor safety: derived facts and ordered folds

#### derives hazard facts from the recognized idiom and the enclosing function

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Derive facts for a plain idiom
   - Expected: evaluate_loop_refactor_safety_v1(sf_idiom(LoopIdiomFamily.Map), plain).all_discharged is true
- Derive facts for an idiom carrying every hazard flag in a nogc function
   - Expected: derived.input_aliases_output is true
   - Expected: derived.has_eager_terminal_consumer is false
   - Expected: derived.callback_observes_partial_output is true
   - Expected: derived.callback_may_fail and derived.partial_prefix_observable_on_failure is true
   - Expected: derived.has_unmodeled_control_flow_exit is true
   - Expected: derived.runtime_effects.async_or_suspension is true
   - Expected: derived.resources.in_nogc_or_noalloc_scope and derived.resources.adapter_or_closure_allocates is true
   - Expected: derived.current_semantic_revision equals `"rev-9")  # oracle: the current revision comes from the caller`
   - Expected: derived.current_dependency_fingerprint equals `"dep-9")  # oracle: the current fingerprint comes from the caller`
   - Expected: derived.expected_semantic_revision equals `"rev-1")  # oracle: the expected revision comes from the idiom, so a caller w... (full value in folded executable source)`
   - Expected: derive_hir_loop_safety_facts_v1(fold, false, "rev-1", "dep-1").callback_observes_partial_output is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 26 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-017
step("Derive facts for a plain idiom")
val plain = derive_hir_loop_safety_facts_v1(sf_idiom(LoopIdiomFamily.Map), false, "rev-1", "dep-1")
expect(evaluate_loop_refactor_safety_v1(sf_idiom(LoopIdiomFamily.Map), plain).all_discharged).to_equal(true)  # oracle: an idiom with no hazard flag derives the verified-local facts
step("Derive facts for an idiom carrying every hazard flag in a nogc function")
var hazard = sf_idiom(LoopIdiomFamily.Map)
hazard.source_aliases_target_binding = true
hazard.body_references_target_binding = true
hazard.has_throw_or_try = true
hazard.has_break_or_continue = true
hazard.has_await_or_yield = true
hazard.has_terminal_consumer = false
val derived = derive_hir_loop_safety_facts_v1(hazard, true, "rev-9", "dep-9")
expect(derived.input_aliases_output).to_equal(true)  # oracle: alias flag is copied
expect(derived.has_eager_terminal_consumer).to_equal(false)  # oracle: consumer flag is copied
expect(derived.callback_observes_partial_output).to_equal(true)  # oracle: an eager builder body that reads its target observes partial output
expect(derived.callback_may_fail and derived.partial_prefix_observable_on_failure).to_equal(true)  # oracle: a throw makes the callback fallible with an observable prefix
expect(derived.has_unmodeled_control_flow_exit).to_equal(true)  # oracle: break or continue is an unmodeled exit
expect(derived.runtime_effects.async_or_suspension).to_equal(true)  # oracle: await or yield is a suspension
expect(derived.resources.in_nogc_or_noalloc_scope and derived.resources.adapter_or_closure_allocates).to_equal(true)  # oracle: a nogc function forbids adapter allocation
expect(derived.current_semantic_revision).to_equal("rev-9")  # oracle: the current revision comes from the caller
expect(derived.current_dependency_fingerprint).to_equal("dep-9")  # oracle: the current fingerprint comes from the caller
expect(derived.expected_semantic_revision).to_equal("rev-1")  # oracle: the expected revision comes from the idiom, so a caller with a newer revision is stale
var fold = sf_idiom(LoopIdiomFamily.OrderedFold)
fold.body_references_target_binding = true
expect(derive_hir_loop_safety_facts_v1(fold, false, "rev-1", "dep-1").callback_observes_partial_output).to_equal(false)  # oracle: only builders that need an eager collect can observe partial output
```

</details>

#### separates sequential fold legality from named aggregation and parallel reassociation

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Assess a plain subtraction fold
   - Expected: seq_res.ordered_fold_allowed is true
   - Expected: seq_res.named_aggregation_allowed is false
   - Expected: seq_res.parallel_reassociation_allowed is false
- Assess a commutative integer sum, with and without min or max
   - Expected: sum_res.named_aggregation_allowed is true
   - Expected: sum_res.parallel_reassociation_allowed is true
   - Expected: sum_res.parallel_rejection_reason.? is false
   - Expected: assess_ordered_fold_and_reduction_v1(fold, sum).named_aggregation_allowed is false
   - Expected: assess_ordered_fold_and_reduction_v1(fold, sum).named_aggregation_allowed is true
   - Expected: assess_ordered_fold_and_reduction_v1(fold, sum).named_aggregation_allowed is true
   - Expected: assess_ordered_fold_and_reduction_v1(fold, sum).named_aggregation_allowed is false
- Assess a fold whose own facts already fail
   - Expected: broken_res.ordered_fold_allowed is false
   - Expected: broken_res.named_aggregation_allowed is false
   - Expected: broken_res.parallel_reassociation_allowed is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 35 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-017
step("Assess a plain subtraction fold")
val fold = sf_idiom(LoopIdiomFamily.OrderedFold)
var seq = sf_facts()
seq.recurrence_algebra = RecurrenceAlgebraKind.NonAssociative
val seq_res = assess_ordered_fold_and_reduction_v1(fold, seq)
expect(seq_res.ordered_fold_allowed).to_equal(true)  # oracle: S08 a sequential left fold is always legal
expect(seq_res.named_aggregation_allowed).to_equal(false)  # oracle: the seed is not an identity, so no named aggregation
expect(seq_res.parallel_reassociation_allowed).to_equal(false)  # oracle: subtraction is not associative
expect(seq_res.parallel_rejection_reason.unwrap()).to_contain("non-associative")  # oracle: the rejection names the algebra
step("Assess a commutative integer sum, with and without min or max")
var sum = sf_facts()
sum.recurrence_algebra = RecurrenceAlgebraKind.AssociativeCommutative
sum.numeric_domain = NumericDomainKind.WrappingOrUncheckedInt
sum.seed_is_identity_for_named_agg = true
sum.proposed_named_aggregation = "sum"
val sum_res = assess_ordered_fold_and_reduction_v1(fold, sum)
expect(sum_res.named_aggregation_allowed).to_equal(true)  # oracle: identity seed and a non-min/max name are enough
expect(sum_res.parallel_reassociation_allowed).to_equal(true)  # oracle: wrapping integers are associative and no effect blocks reassociation
expect(sum_res.parallel_rejection_reason.?).to_equal(false)  # oracle: a legal reduction has no rejection reason
sum.proposed_named_aggregation = "min"
expect(assess_ordered_fold_and_reduction_v1(fold, sum).named_aggregation_allowed).to_equal(false)  # oracle: min needs a non-empty proof
sum.input_proven_non_empty = true
expect(assess_ordered_fold_and_reduction_v1(fold, sum).named_aggregation_allowed).to_equal(true)  # oracle: with the proof min is allowed
sum.proposed_named_aggregation = "max"
expect(assess_ordered_fold_and_reduction_v1(fold, sum).named_aggregation_allowed).to_equal(true)  # oracle: max with a non-empty proof is allowed like min
sum.input_proven_non_empty = false
expect(assess_ordered_fold_and_reduction_v1(fold, sum).named_aggregation_allowed).to_equal(false)  # oracle: max without the proof changes empty-input behaviour
step("Assess a fold whose own facts already fail")
var broken = sum
broken.callback_mutates_iterated_source = true
val broken_res = assess_ordered_fold_and_reduction_v1(fold, broken)
expect(broken_res.ordered_fold_allowed).to_equal(false)  # oracle: a failed obligation blocks every rewrite
expect(broken_res.named_aggregation_allowed).to_equal(false)  # oracle: a named aggregation needs the fold to be allowed first
expect(broken_res.parallel_reassociation_allowed).to_equal(false)  # oracle: reassociation needs the fold to be allowed first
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

- `REQ-017`
- `REQ-019`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `bda4651d225ca8b475aa929e03c4b740693b11dd8e9a0b47d5ba9c63497c7b78`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `bda4651d225ca8b475aa929e03c4b740693b11dd8e9a0b47d5ba9c63497c7b78`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `bda4651d225ca8b475aa929e03c4b740693b11dd8e9a0b47d5ba9c63497c7b78`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **95/100**; effective score: **95/100**; blockers: **0**.

SSpec documentization score: 95/100
source: 01_unit/compiler/semantics/loop_refactor_safety_obligations_spec.spl
mirror: doc/06_spec/01_unit/compiler/semantics/loop_refactor_safety_obligations_spec.md (current)
findings: 2 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=85 coverage=100 maintainability=80
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
doc/06_spec/01_unit/compiler/semantics/loop_refactor_safety_obligations_spec.md:1:1: warning SSDOC-EVD-003 [evidence] (-15): source captures are not rendered as manual evidence
  why: Retained evidence must be visible or linked from the professional manual.
  improve: Select a supported evidence display and regenerate.
doc/06_spec/01_unit/compiler/semantics/loop_refactor_safety_obligations_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: assumptions/preconditions
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
