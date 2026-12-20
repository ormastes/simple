# perf_facts_collector_and_types_spec

> Executable specification of the typed HIR performance-fact collector

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 13 | 13 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# perf_facts_collector_and_types_spec

Executable specification of the typed HIR performance-fact collector

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/semantics/perf_facts_collector_and_types_spec.spl` |
| Updated | 2026-11-28 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Executable specification of the typed HIR performance-fact collector
(`perf_facts/collector.spl`) and the operation registry value type
(`perf_facts/types.spl`), for the semantic-analysis owners who must keep
"unknown stays unknown" true. The collector may only report facts that a
verified registry row justifies; the registry must refuse every contradictory
or incomplete row.

## Operator workflow
Run `<seed> test test/01_unit/compiler/semantics/perf_facts_collector_and_types_spec.spl`.
HIR nodes are hand-built, so each scenario states the one node shape it feeds to
the collector or the one field it corrupts in a registry row.

## Compatibility and limitations
This spec complements `hir_perf_facts_spec.spl` (end-to-end COLL002 scenarios)
and does not repeat them. Frontend resolution is out of scope.

## Verification guidance and troubleshooting
A registry scenario failing means a malformed row was admitted (or a valid row
refused). A collector scenario failing names the node kind whose loop-depth or
coverage accounting changed.

## Scenarios

### perf facts collector: iteration domains

#### treats literal and typed iteration domains of at most 16 elements as small

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Iterate array literals of 16 and 17 elements
   - Expected: cs_depth(cs_expr(HirExprKind.ArrayLit(sixteen, nil), cs_array(nil), 5)) equals `0)  # oracle: 16 elements is the largest suppressed domain`
   - Expected: cs_depth(cs_expr(HirExprKind.ArrayLit(sixteen, nil), cs_array(nil), 5)) equals `1)  # oracle: 17 elements exceeds the bound so the loop counts`
- Iterate repeat arrays of count 16, 17, negative and a non-literal count
   - Expected: cs_depth(cs_expr(HirExprKind.ArrayRepeat(cs_int(0), cs_int(16), nil), cs_array(nil), 5)) equals `0)  # oracle: [0; 16] has exactly 16 elements`
   - Expected: cs_depth(cs_expr(HirExprKind.ArrayRepeat(cs_int(0), cs_int(17), nil), cs_array(nil), 5)) equals `1)  # oracle: [0; 17] exceeds the bound`
   - Expected: cs_depth(cs_expr(HirExprKind.ArrayRepeat(cs_int(0), cs_int(-1), nil), cs_array(nil), 5)) equals `1)  # oracle: a negative literal count is not a proven small domain`
   - Expected: cs_depth(cs_expr(HirExprKind.ArrayRepeat(cs_int(0), dynamic_count, nil), cs_array(nil), 5)) equals `1)  # oracle: a runtime count is dynamic`
- Iterate a named array whose static size is 16, 17, negative or unknown
   - Expected: cs_depth(cs_named(16)) equals `0)  # oracle: a static size of 16 is small`
   - Expected: cs_depth(cs_named(17)) equals `1)  # oracle: static size 17 is not small`
   - Expected: cs_depth(cs_named(-1)) equals `1)  # oracle: a negative static size is rejected`
   - Expected: cs_depth(cs_named(nil)) equals `1)  # oracle: no static size means dynamic`
- Ask about an untyped expression and a non-array typed expression
   - Expected: hir_perf_iteration_is_fixed_small(untyped) is false
   - Expected: hir_perf_iteration_is_fixed_small(cs_int(3)) is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 25 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-009 REQ-024
step("Iterate array literals of 16 and 17 elements")
var sixteen: [HirExpr] = []
var index = 0
while index < 16:
    sixteen.push(cs_int(index))
    index = index + 1
expect(cs_depth(cs_expr(HirExprKind.ArrayLit(sixteen, nil), cs_array(nil), 5))).to_equal(0)  # oracle: 16 elements is the largest suppressed domain
sixteen.push(cs_int(16))
expect(cs_depth(cs_expr(HirExprKind.ArrayLit(sixteen, nil), cs_array(nil), 5))).to_equal(1)  # oracle: 17 elements exceeds the bound so the loop counts
step("Iterate repeat arrays of count 16, 17, negative and a non-literal count")
expect(cs_depth(cs_expr(HirExprKind.ArrayRepeat(cs_int(0), cs_int(16), nil), cs_array(nil), 5))).to_equal(0)  # oracle: [0; 16] has exactly 16 elements
expect(cs_depth(cs_expr(HirExprKind.ArrayRepeat(cs_int(0), cs_int(17), nil), cs_array(nil), 5))).to_equal(1)  # oracle: [0; 17] exceeds the bound
expect(cs_depth(cs_expr(HirExprKind.ArrayRepeat(cs_int(0), cs_int(-1), nil), cs_array(nil), 5))).to_equal(1)  # oracle: a negative literal count is not a proven small domain
val dynamic_count = cs_expr(HirExprKind.NamedVar(SymbolId(id: 50), "n"), cs_i64(), 5)
expect(cs_depth(cs_expr(HirExprKind.ArrayRepeat(cs_int(0), dynamic_count, nil), cs_array(nil), 5))).to_equal(1)  # oracle: a runtime count is dynamic
step("Iterate a named array whose static size is 16, 17, negative or unknown")
expect(cs_depth(cs_named(16))).to_equal(0)  # oracle: a static size of 16 is small
expect(cs_depth(cs_named(17))).to_equal(1)  # oracle: static size 17 is not small
expect(cs_depth(cs_named(-1))).to_equal(1)  # oracle: a negative static size is rejected
expect(cs_depth(cs_named(nil))).to_equal(1)  # oracle: no static size means dynamic
step("Ask about an untyped expression and a non-array typed expression")
val untyped = HirExpr(kind: HirExprKind.NamedVar(SymbolId(id: 12), "q"), has_type_: false, type_: cs_i64(), span: cs_span(5))
expect(hir_perf_iteration_is_fixed_small(untyped)).to_equal(false)  # oracle: absent type evidence proves nothing
expect(hir_perf_iteration_is_fixed_small(cs_int(3))).to_equal(false)  # oracle: an integer is not an iterable domain
```

</details>

<details>
<summary>Advanced: counts a bare loop as an unknown domain and nests depth</summary>

#### counts a bare loop as an unknown domain and nests depth

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Place a lookup inside a bare loop nested in a for loop
   - Expected: facts.collection_ops[0].loop_depth equals `2)  # oracle: one for loop plus one bare loop is depth two`
   - Expected: facts.unknown_execution_domains equals `1)  # oracle: only the bare loop has an unknown trip count`
   - Expected: facts.coverage_complete is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-009
step("Place a lookup inside a bare loop nested in a for loop")
val lookup = cs_lookup(cs_array(nil), cs_resolution())
val inner = cs_expr(HirExprKind.Loop(cs_block([lookup]), nil), cs_ty(HirTypeKind.Unit), 3)
val outer = cs_expr(HirExprKind.For(SymbolId(id: 13), cs_named(nil), cs_block([inner]), nil), cs_ty(HirTypeKind.Unit), 2)
val facts = collect_hir_function_perf_facts(cs_function(20, false, [outer]), cs_registry(cs_summary(30)))
expect(facts.collection_ops[0].loop_depth).to_equal(2)  # oracle: one for loop plus one bare loop is depth two
expect(facts.unknown_execution_domains).to_equal(1)  # oracle: only the bare loop has an unknown trip count
expect(facts.coverage_complete).to_equal(false)
```

</details>


</details>

<details>
<summary>Advanced: does not inherit loop depth into a lambda body</summary>

#### does not inherit loop depth into a lambda body

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Put a lookup inside a lambda inside a for loop
   - Expected: facts.collection_ops[0].loop_depth equals `0)  # oracle: a closure body is its own execution domain, lexical placement i... (full value in folded executable source)`
   - Expected: facts.unknown_execution_domains equals `1)  # oracle: the lambda is exactly one unknown domain`
   - Expected: facts.coverage_complete is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-009
step("Put a lookup inside a lambda inside a for loop")
val lookup = cs_lookup(cs_array(nil), cs_resolution())
val lambda = cs_expr(HirExprKind.Lambda([], lookup, []), cs_ty(HirTypeKind.Unit), 3)
val loop = cs_expr(HirExprKind.For(SymbolId(id: 13), cs_named(nil), cs_block([lambda]), nil), cs_ty(HirTypeKind.Unit), 2)
val facts = collect_hir_function_perf_facts(cs_function(20, false, [loop]), cs_registry(cs_summary(30)))
expect(facts.collection_ops[0].loop_depth).to_equal(0)  # oracle: a closure body is its own execution domain, lexical placement is not evidence
expect(facts.unknown_execution_domains).to_equal(1)  # oracle: the lambda is exactly one unknown domain
expect(facts.coverage_complete).to_equal(false)
```

</details>


</details>

### perf facts collector: admission outcomes

#### marks a receiver that disagrees with the registry row as incomplete

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Call contains on a dictionary receiver against an Array row
   - Expected: facts.collection_ops.len() equals `1)  # oracle: the call is kept, but as an unknown op`
   - Expected: facts.incomplete_ops equals `1)  # oracle: exactly this op is incomplete`
   - Expected: facts.collection_ops[0].metadata_admitted is false
   - Expected: typed_coll002_linear_lookup_findings(facts).len() equals `0)  # oracle: unadmitted ops never produce findings`


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-010 REQ-023
step("Call contains on a dictionary receiver against an Array row")
val dict_type = cs_ty(HirTypeKind.Dict(cs_i64(), cs_i64()))
val lookup = cs_lookup(dict_type, cs_resolution())
val facts = collect_hir_function_perf_facts(cs_function(20, false, [lookup]), cs_registry(cs_summary(30)))
expect(facts.collection_ops.len()).to_equal(1)  # oracle: the call is kept, but as an unknown op
expect(facts.incomplete_ops).to_equal(1)  # oracle: exactly this op is incomplete
expect(facts.collection_ops[0].metadata_admitted).to_equal(false)
expect(facts.collection_ops[0].incomplete_reason).to_contain("receiver type")
expect(typed_coll002_linear_lookup_findings(facts).len()).to_equal(0)  # oracle: unadmitted ops never produce findings
```

</details>

<details>
<summary>Advanced: reports nothing for an invalid registry and for non-loop, cheap or non-array lookups</summary>

#### reports nothing for an invalid registry and for non-loop, cheap or non-array lookups

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Collect against a registry that recorded a registration error
   - Expected: invalid.registry_structurally_valid is false
   - Expected: invalid.unclassified_method_calls equals `1)  # oracle: an invalid registry admits nothing`
   - Expected: typed_coll002_linear_lookup_findings(invalid).len() equals `0)  # oracle: no admitted ops exist to find from`
- Collect a lookup outside any loop
   - Expected: typed_coll002_linear_lookup_findings(flat).len() equals `0)  # oracle: loop depth zero is not a repetition risk`
- Collect a constant-cost lookup inside a loop
   - Expected: cheap_facts.collection_ops.len() equals `1)  # oracle: the single contains call is admitted`
   - Expected: typed_coll002_linear_lookup_findings(cheap_facts).len() equals `0)  # oracle: COLL002 needs linear cost`
- Loop a contains lookup on a slice receiver
   - Expected: slice_facts.collection_ops[0].metadata_admitted is true
   - Expected: typed_coll002_linear_lookup_findings(slice_facts).len() equals `0)  # oracle: COLL002 is defined for Array receivers only`


<details>
<summary>Executable SSpec</summary>

Runnable source: 25 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-010
step("Collect against a registry that recorded a registration error")
var bad = CollectionOperationRegistry.new("v1")
bad.register(cs_summary(-3))
val lookup = cs_lookup(cs_array(nil), cs_resolution())
val invalid = collect_hir_function_perf_facts(cs_function(20, false, [lookup]), bad)
expect(invalid.registry_structurally_valid).to_equal(false)
expect(invalid.unclassified_method_calls).to_equal(1)  # oracle: an invalid registry admits nothing
expect(typed_coll002_linear_lookup_findings(invalid).len()).to_equal(0)  # oracle: no admitted ops exist to find from
step("Collect a lookup outside any loop")
val flat = collect_hir_function_perf_facts(cs_function(20, false, [lookup]), cs_registry(cs_summary(30)))
expect(typed_coll002_linear_lookup_findings(flat).len()).to_equal(0)  # oracle: loop depth zero is not a repetition risk
step("Collect a constant-cost lookup inside a loop")
var cheap = cs_summary(30)
cheap.cost = HirPerfCostClass.Constant
val cheap_facts = collect_hir_function_perf_facts(cs_for(cs_named(nil), cs_array(nil)), cs_registry(cheap))
expect(cheap_facts.collection_ops.len()).to_equal(1)  # oracle: the single contains call is admitted
expect(typed_coll002_linear_lookup_findings(cheap_facts).len()).to_equal(0)  # oracle: COLL002 needs linear cost
step("Loop a contains lookup on a slice receiver")
var slice_row = cs_summary(30)
slice_row.expected_receiver = HirPerfReceiverKind.Slice
val slice_type = cs_ty(HirTypeKind.Slice(cs_i64()))
val slice_facts = collect_hir_function_perf_facts(cs_for(cs_named(nil), slice_type), cs_registry(slice_row))
expect(slice_facts.collection_ops[0].metadata_admitted).to_equal(true)
expect(typed_coll002_linear_lookup_findings(slice_facts).len()).to_equal(0)  # oracle: COLL002 is defined for Array receivers only
```

</details>


</details>

#### scans a module, skips extern functions and counts class methods without bodies

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Collect a module with one body and one extern function
   - Expected: plain.functions_scanned equals `1)  # oracle: the extern function is not scanned`
- Collect a module whose only class names a method with no body
   - Expected: gap.unavailable_method_bodies equals `1)  # oracle: method symbol 99 is absent from the function table`
   - Expected: gap.coverage_complete is false
- Collect a module whose class method has a body
   - Expected: complete.unavailable_method_bodies equals `0)  # oracle: method symbol 20 is in the function table`
   - Expected: complete.coverage_complete is true
- Collect a single extern function
   - Expected: extern_only.functions_scanned equals `0)  # oracle: extern functions have no body to scan`


<details>
<summary>Executable SSpec</summary>

Runnable source: 18 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-009
step("Collect a module with one body and one extern function")
val real = cs_function(20, false, [cs_lookup(cs_array(nil), cs_resolution())])
val ext = cs_function(21, true, [])
val registry = cs_registry(cs_summary(30))
val plain = collect_hir_perf_facts(cs_module([real, ext], []), registry)
expect(plain.functions_scanned).to_equal(1)  # oracle: the extern function is not scanned
step("Collect a module whose only class names a method with no body")
val gap = collect_hir_perf_facts(cs_module([real], [cs_class(99)]), registry)
expect(gap.unavailable_method_bodies).to_equal(1)  # oracle: method symbol 99 is absent from the function table
expect(gap.coverage_complete).to_equal(false)
step("Collect a module whose class method has a body")
val complete = collect_hir_perf_facts(cs_module([real], [cs_class(20)]), registry)
expect(complete.unavailable_method_bodies).to_equal(0)  # oracle: method symbol 20 is in the function table
expect(complete.coverage_complete).to_equal(true)
step("Collect a single extern function")
val extern_only = collect_hir_function_perf_facts(ext, registry)
expect(extern_only.functions_scanned).to_equal(0)  # oracle: extern functions have no body to scan
```

</details>

### perf facts collector: classification helpers

#### maps every type shape to a receiver kind and matches only equal kinds

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Classify each type shape
   - Expected: cs_is_kind(cs_array(nil), HirPerfReceiverKind.Array) is true
   - Expected: cs_is_kind(cs_ty(HirTypeKind.Slice(cs_i64())), HirPerfReceiverKind.Slice) is true
   - Expected: cs_is_kind(cs_ty(HirTypeKind.Dict(cs_i64(), cs_i64())), HirPerfReceiverKind.Dict) is true
   - Expected: cs_is_kind(cs_ty(HirTypeKind.Str), HirPerfReceiverKind.Text) is true
   - Expected: cs_is_kind(cs_ty(HirTypeKind.Tuple([cs_i64()])), HirPerfReceiverKind.Tuple) is true
   - Expected: cs_is_kind(named, HirPerfReceiverKind.Named(5)) is true
   - Expected: cs_is_kind(named, HirPerfReceiverKind.Named(6)) is false
- Look through references and isolation wrappers
   - Expected: cs_is_kind(cs_ty(HirTypeKind.Ref(cs_array(nil), false)), HirPerfReceiverKind.Array) is true
   - Expected: cs_is_kind(cs_ty(HirTypeKind.Isolated(cs_ty(HirTypeKind.Str))), HirPerfReceiverKind.Text) is true
- Classify a scalar and cross-compare mismatching kinds
   - Expected: cs_is_kind(cs_i64(), HirPerfReceiverKind.Array) is false
   - Expected: hir_perf_receiver_matches(HirPerfReceiverKind.Unknown("x"), HirPerfReceiverKind.Unknown("x")) is false
   - Expected: hir_perf_receiver_matches(expected, HirPerfReceiverKind.Unknown("y")) is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 19 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012
step("Classify each type shape")
expect(cs_is_kind(cs_array(nil), HirPerfReceiverKind.Array)).to_equal(true)
expect(cs_is_kind(cs_ty(HirTypeKind.Slice(cs_i64())), HirPerfReceiverKind.Slice)).to_equal(true)
expect(cs_is_kind(cs_ty(HirTypeKind.Dict(cs_i64(), cs_i64())), HirPerfReceiverKind.Dict)).to_equal(true)
expect(cs_is_kind(cs_ty(HirTypeKind.Str), HirPerfReceiverKind.Text)).to_equal(true)
expect(cs_is_kind(cs_ty(HirTypeKind.Tuple([cs_i64()])), HirPerfReceiverKind.Tuple)).to_equal(true)
val named = cs_ty(HirTypeKind.Named(SymbolId(id: 5), []))
expect(cs_is_kind(named, HirPerfReceiverKind.Named(5))).to_equal(true)
expect(cs_is_kind(named, HirPerfReceiverKind.Named(6))).to_equal(false)  # oracle: named kinds compare by symbol id
step("Look through references and isolation wrappers")
expect(cs_is_kind(cs_ty(HirTypeKind.Ref(cs_array(nil), false)), HirPerfReceiverKind.Array)).to_equal(true)
expect(cs_is_kind(cs_ty(HirTypeKind.Isolated(cs_ty(HirTypeKind.Str))), HirPerfReceiverKind.Text)).to_equal(true)
step("Classify a scalar and cross-compare mismatching kinds")
expect(cs_is_kind(cs_i64(), HirPerfReceiverKind.Array)).to_equal(false)  # oracle: an integer is not a collection
expect(hir_perf_receiver_matches(HirPerfReceiverKind.Unknown("x"), HirPerfReceiverKind.Unknown("x"))).to_equal(false)  # oracle: unknown never matches, not even itself
for expected in [HirPerfReceiverKind.Array, HirPerfReceiverKind.Slice, HirPerfReceiverKind.Dict,
        HirPerfReceiverKind.Text, HirPerfReceiverKind.Tuple, HirPerfReceiverKind.Named(1)]:
    expect(hir_perf_receiver_matches(expected, HirPerfReceiverKind.Unknown("y"))).to_equal(false)  # oracle: no known kind matches an unknown actual
```

</details>

#### extracts the resolved symbol from each resolution form

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Resolve instance, trait, free-function and static forms, then the two symbol-less forms
   - Expected: hir_perf_resolved_method_symbol(MethodResolution.InstanceMethod(SymbolId(id: 1), SymbolId(id: 2))).unwrap() equals `2)  # oracle: the method id, not the type id, is reported`
   - Expected: hir_perf_resolved_method_symbol(MethodResolution.TraitMethod(SymbolId(id: 1), SymbolId(id: 3))).unwrap() equals `3)  # oracle: the trait method id is reported`
   - Expected: hir_perf_resolved_method_symbol(MethodResolution.FreeFunction(SymbolId(id: 4))).unwrap() equals `4)  # oracle: the function id is reported`
   - Expected: hir_perf_resolved_method_symbol(MethodResolution.StaticMethod(SymbolId(id: 1), SymbolId(id: 5))).unwrap() equals `5)  # oracle: the static method id is reported`
   - Expected: hir_perf_resolved_method_symbol(MethodResolution.Unresolved).? is false
   - Expected: hir_perf_resolved_method_symbol(MethodResolution.BuiltinCollection(CollectionBuiltinOperation.ArrayMap)).? is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012
step("Resolve instance, trait, free-function and static forms, then the two symbol-less forms")
expect(hir_perf_resolved_method_symbol(MethodResolution.InstanceMethod(SymbolId(id: 1), SymbolId(id: 2))).unwrap()).to_equal(2)  # oracle: the method id, not the type id, is reported
expect(hir_perf_resolved_method_symbol(MethodResolution.TraitMethod(SymbolId(id: 1), SymbolId(id: 3))).unwrap()).to_equal(3)  # oracle: the trait method id is reported
expect(hir_perf_resolved_method_symbol(MethodResolution.FreeFunction(SymbolId(id: 4))).unwrap()).to_equal(4)  # oracle: the function id is reported
expect(hir_perf_resolved_method_symbol(MethodResolution.StaticMethod(SymbolId(id: 1), SymbolId(id: 5))).unwrap()).to_equal(5)  # oracle: the static method id is reported
expect(hir_perf_resolved_method_symbol(MethodResolution.Unresolved).?).to_equal(false)  # oracle: unresolved calls carry no symbol
expect(hir_perf_resolved_method_symbol(MethodResolution.BuiltinCollection(CollectionBuiltinOperation.ArrayMap)).?).to_equal(false)  # oracle: builtin dispatch grants no registry identity
```

</details>

### perf facts registry value: admission of one summary

#### accepts a complete summary and answers lookups

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Register one valid summary and look up present and absent ids
   - Expected: registry.is_structurally_valid() is true
   - Expected: registry contains `30`
   - Expected: registry.lookup(30).? is true
   - Expected: registry.lookup(31).? is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-010
step("Register one valid summary and look up present and absent ids")
val registry = cs_registry(cs_summary(30))
expect(registry.is_structurally_valid()).to_equal(true)
expect(registry.contains(30)).to_equal(true)
expect(registry.lookup(30).?).to_equal(true)
expect(registry.lookup(31).?).to_equal(false)  # oracle: only id 30 was registered
```

</details>

#### refuses identity, version and evidence defects with one error each

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Corrupt one identity or evidence field at a time
   - Expected: cs_registry_error(cs_summary(-1)) equals `"operation metadata has invalid symbol id: Array.contains")  # oracle: negati... (full value in folded executable source)`
   - Expected: cs_registry_error(arity) equals `"operation metadata has invalid argument count: Array.contains")  # oracle: n... (full value in folded executable source)`
   - Expected: cs_registry_error(version) equals `"operation metadata version mismatch: Array.contains")  # oracle: the row ver... (full value in folded executable source)`
   - Expected: cs_registry_error(name) equals `"operation metadata lacks verification evidence: ")  # oracle: a nameless row... (full value in folded executable source)`
   - Expected: cs_registry_error(provenance) equals `"operation metadata lacks verification evidence: Array.contains")  # oracle: ... (full value in folded executable source)`
   - Expected: cs_registry_error(signature) equals `"operation metadata lacks verification evidence: Array.contains")  # oracle: ... (full value in folded executable source)`
   - Expected: cs_registry_error(receipt) equals `"operation metadata lacks verification evidence: Array.contains")  # oracle: ... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 21 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-010 REQ-023
step("Corrupt one identity or evidence field at a time")
expect(cs_registry_error(cs_summary(-1))).to_equal("operation metadata has invalid symbol id: Array.contains")  # oracle: negative symbol ids are invalid
var arity = cs_summary(30)
arity.explicit_argument_count = -1
expect(cs_registry_error(arity)).to_equal("operation metadata has invalid argument count: Array.contains")  # oracle: negative arity is invalid
var version = cs_summary(30)
version.metadata_version = "v0"
expect(cs_registry_error(version)).to_equal("operation metadata version mismatch: Array.contains")  # oracle: the row version must equal the registry version
var name = cs_summary(30)
name.stable_name = ""
expect(cs_registry_error(name)).to_equal("operation metadata lacks verification evidence: ")  # oracle: a nameless row has no verification evidence
var provenance = cs_summary(30)
provenance.provenance = ""
expect(cs_registry_error(provenance)).to_equal("operation metadata lacks verification evidence: Array.contains")  # oracle: provenance is required
var signature = cs_summary(30)
signature.signature_fingerprint = ""
expect(cs_registry_error(signature)).to_equal("operation metadata lacks verification evidence: Array.contains")  # oracle: a signature fingerprint is required
var receipt = cs_summary(30)
receipt.evidence_receipt = ""
expect(cs_registry_error(receipt)).to_equal("operation metadata lacks verification evidence: Array.contains")  # oracle: an evidence receipt is required
```

</details>

#### refuses unknown or contradictory classification fields

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Mark each classification field unknown or out of range
   - Expected: cs_registry_error(unknown_effects) equals `"operation metadata is incomplete or contradictory: Array.contains")  # oracl... (full value in folded executable source)`
   - Expected: cs_registry_error(receiver) equals `"operation metadata is incomplete or contradictory: Array.contains")  # oracl... (full value in folded executable source)`
   - Expected: cs_registry_error(operation) equals `"operation metadata is incomplete or contradictory: Array.contains")  # oracl... (full value in folded executable source)`
   - Expected: cs_registry_error(cost) equals `"operation metadata is incomplete or contradictory: Array.contains")  # oracl... (full value in folded executable source)`
   - Expected: cs_registry_error(exact) equals `"operation metadata is incomplete or contradictory: Array.contains")  # oracl... (full value in folded executable source)`
   - Expected: cs_registry_error(card_unknown) equals `"operation metadata is incomplete or contradictory: Array.contains")  # oracl... (full value in folded executable source)`
   - Expected: cs_registry_error(repeated) equals `"operation metadata is incomplete or contradictory: Array.contains")  # oracl... (full value in folded executable source)`
   - Expected: cs_registry_error(enum_unknown) equals `"operation metadata is incomplete or contradictory: Array.contains")  # oracl... (full value in folded executable source)`
   - Expected: cs_registry_error(alloc_unknown) equals `"operation metadata is incomplete or contradictory: Array.contains")  # oracl... (full value in folded executable source)`
- Declare allocation class and allocates flag in contradiction, then in agreement
   - Expected: cs_registry_error(none_allocating) equals `"operation metadata is incomplete or contradictory: Array.contains")  # oracl... (full value in folded executable source)`
   - Expected: cs_registry_error(quiet) equals `"operation metadata is incomplete or contradictory: Array.contains")  # oracl... (full value in folded executable source)`
   - Expected: cs_registry_error(quiet) equals `"")  # oracle: agreement makes the same row valid`


<details>
<summary>Executable SSpec</summary>

Runnable source: 39 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-010 REQ-023
step("Mark each classification field unknown or out of range")
var unknown_effects = cs_summary(30)
unknown_effects.effects.unknown = true
expect(cs_registry_error(unknown_effects)).to_equal("operation metadata is incomplete or contradictory: Array.contains")  # oracle: unknown effects are incomplete
var receiver = cs_summary(30)
receiver.expected_receiver = HirPerfReceiverKind.Unknown("r")
expect(cs_registry_error(receiver)).to_equal("operation metadata is incomplete or contradictory: Array.contains")  # oracle: an unknown receiver is incomplete
var operation = cs_summary(30)
operation.operation = HirPerfOperationKind.Unknown("o")
expect(cs_registry_error(operation)).to_equal("operation metadata is incomplete or contradictory: Array.contains")  # oracle: an unknown operation is incomplete
var cost = cs_summary(30)
cost.cost = HirPerfCostClass.Unknown("c")
expect(cs_registry_error(cost)).to_equal("operation metadata is incomplete or contradictory: Array.contains")  # oracle: an unknown cost is incomplete
var exact = cs_summary(30)
exact.output_cardinality = HirPerfCardinality.Exact(-1)
expect(cs_registry_error(exact)).to_equal("operation metadata is incomplete or contradictory: Array.contains")  # oracle: a negative exact cardinality is impossible
var card_unknown = cs_summary(30)
card_unknown.output_cardinality = HirPerfCardinality.Unknown("c")
expect(cs_registry_error(card_unknown)).to_equal("operation metadata is incomplete or contradictory: Array.contains")  # oracle: an unknown cardinality is incomplete
var repeated = cs_summary(30)
repeated.enumeration = HirPerfEnumerationClass.Repeated(-2)
expect(cs_registry_error(repeated)).to_equal("operation metadata is incomplete or contradictory: Array.contains")  # oracle: a negative repeat count is impossible
var enum_unknown = cs_summary(30)
enum_unknown.enumeration = HirPerfEnumerationClass.Unknown
expect(cs_registry_error(enum_unknown)).to_equal("operation metadata is incomplete or contradictory: Array.contains")  # oracle: an unknown enumeration class is incomplete
var alloc_unknown = cs_summary(30)
alloc_unknown.allocation = HirPerfAllocationClass.Unknown
expect(cs_registry_error(alloc_unknown)).to_equal("operation metadata is incomplete or contradictory: Array.contains")  # oracle: an unknown allocation class is incomplete
step("Declare allocation class and allocates flag in contradiction, then in agreement")
var none_allocating = cs_summary(30)
none_allocating.effects.allocates = true
expect(cs_registry_error(none_allocating)).to_equal("operation metadata is incomplete or contradictory: Array.contains")  # oracle: allocation none contradicts allocates=true
for klass in [HirPerfAllocationClass.InitOnly, HirPerfAllocationClass.BoundedPool, HirPerfAllocationClass.Unbounded]:
    var quiet = cs_summary(30)
    quiet.allocation = klass
    expect(cs_registry_error(quiet)).to_equal("operation metadata is incomplete or contradictory: Array.contains")  # oracle: an allocating class without allocates=true contradicts itself
    quiet.effects.allocates = true
    expect(cs_registry_error(quiet)).to_equal("")  # oracle: agreement makes the same row valid
```

</details>

#### admits every other known classification variant

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Register one row per remaining operation, receiver, cost, cardinality and enumeration variant
   - Expected: cs_registry_error(row) equals `"")  # oracle: every named operation kind is admissible`
   - Expected: cs_registry_error(row) equals `"")  # oracle: every named receiver kind is admissible`
   - Expected: cs_registry_error(row) equals `"")  # oracle: every named cost class is admissible`
   - Expected: cs_registry_error(row) equals `"")  # oracle: every relational cardinality is admissible`
   - Expected: cs_registry_error(row) equals `"")  # oracle: every known enumeration class is admissible`


<details>
<summary>Executable SSpec</summary>

Runnable source: 27 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-010
step("Register one row per remaining operation, receiver, cost, cardinality and enumeration variant")
for op in [HirPerfOperationKind.Map, HirPerfOperationKind.Filter, HirPerfOperationKind.FlatMap,
        HirPerfOperationKind.DistinctBy, HirPerfOperationKind.CollectArray, HirPerfOperationKind.LinearLookup,
        HirPerfOperationKind.IndexedLookup, HirPerfOperationKind.Materialize, HirPerfOperationKind.Sort,
        HirPerfOperationKind.Append, HirPerfOperationKind.Enumerate]:
    var row = cs_summary(30)
    row.operation = op
    expect(cs_registry_error(row)).to_equal("")  # oracle: every named operation kind is admissible
for rk in [HirPerfReceiverKind.Slice, HirPerfReceiverKind.Dict, HirPerfReceiverKind.Text,
        HirPerfReceiverKind.Tuple, HirPerfReceiverKind.Named(4)]:
    var row = cs_summary(30)
    row.expected_receiver = rk
    expect(cs_registry_error(row)).to_equal("")  # oracle: every named receiver kind is admissible
for ck in [HirPerfCostClass.Constant, HirPerfCostClass.AmortizedConstant,
        HirPerfCostClass.ExpectedConstant, HirPerfCostClass.NLogNReceiver]:
    var row = cs_summary(30)
    row.cost = ck
    expect(cs_registry_error(row)).to_equal("")  # oracle: every named cost class is admissible
for card in [HirPerfCardinality.SameAsReceiver, HirPerfCardinality.AtMostReceiver, HirPerfCardinality.Product]:
    var row = cs_summary(30)
    row.output_cardinality = card
    expect(cs_registry_error(row)).to_equal("")  # oracle: every relational cardinality is admissible
for en in [HirPerfEnumerationClass.None, HirPerfEnumerationClass.Repeated(2), HirPerfEnumerationClass.InputDependent]:
    var row = cs_summary(30)
    row.enumeration = en
    expect(cs_registry_error(row)).to_equal("")  # oracle: every known enumeration class is admissible
```

</details>

### perf facts registry value: duplicate symbols stay poisoned

#### keeps a symbol ambiguous after a third registration

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Register the same symbol id three times
   - Expected: registry.errors.len() equals `2)  # oracle: the second and third registrations each record one duplicate error`
   - Expected: registry does not contain `30`
   - Expected: registry.is_structurally_valid() is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-010
step("Register the same symbol id three times")
var registry = cs_registry(cs_summary(30))
registry.register(cs_summary(30))
registry.register(cs_summary(30))
expect(registry.errors.len()).to_equal(2)  # oracle: the second and third registrations each record one duplicate error
expect(registry.contains(30)).to_equal(false)  # oracle: a poisoned id is never admitted again
expect(registry.is_structurally_valid()).to_equal(false)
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

- `REQ-009`
- `REQ-024`
- `REQ-010`
- `REQ-023`
- `REQ-012`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `06db6bf974c6d381ed010071873afb5552c77fd2c7f88aa89a0dfc9e73555fe5`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `06db6bf974c6d381ed010071873afb5552c77fd2c7f88aa89a0dfc9e73555fe5`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `06db6bf974c6d381ed010071873afb5552c77fd2c7f88aa89a0dfc9e73555fe5`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **98/100**; effective score: **98/100**; blockers: **0**.

SSpec documentization score: 98/100
source: 01_unit/compiler/semantics/perf_facts_collector_and_types_spec.spl
mirror: doc/06_spec/01_unit/compiler/semantics/perf_facts_collector_and_types_spec.md (current)
findings: 1 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=100 coverage=100 maintainability=80
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
doc/06_spec/01_unit/compiler/semantics/perf_facts_collector_and_types_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: assumptions/preconditions
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
