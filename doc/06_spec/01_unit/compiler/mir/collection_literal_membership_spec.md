# collection_literal_membership_spec

> Executable spec of the parsed builtin collection membership consumer for the

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 13 | 13 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# collection_literal_membership_spec

Executable spec of the parsed builtin collection membership consumer for the

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/mir/collection_literal_membership_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Executable spec of the parsed builtin collection membership consumer for the
MIR maintainers who own
`src/compiler/50.mir/_MirLoweringExpr/collection_literal_membership.spl`
and for the owners of collection plan admission. A literal dictionary receiver
with a `contains_key` probe may be lowered to a guarded linear scan only when
the target is explicitly admitted, the optimization level and scratch budget
allow it, and the key type is a proven integer; otherwise the original runtime
dictionary call must stay. The spec pins that consume-or-fall-back contract in
real parsed MIR, in LLVM text, and under an interpreted fault model.

## Operator workflow
Run: `simple test test/01_unit/compiler/mir/collection_literal_membership_spec.spl`
from the repository root. Helpers parse source with `parse_full_frontend`,
lower it through `HirLowering` and `MirLowering.new_for_target`, then inspect
serialized MIR. The fault-model helper rewrites the runtime calls of the
generated graph and runs it in the MIR interpreter. The describe block carries
the `only-compiled` tag.

## Compatibility and limitations
Admission depends on an explicit target context, so a made-up target triple
keeps Original. Receipts must survive every module reconstruction pass listed
in the last scenario (SIMD lowering, auto-vectorization, inlining, storage
projection, typed storage view production and debug-trace injection). The spec
does not measure speed and does not cover non-literal receivers or generic
set and map plans.

## Verification guidance and troubleshooting
A scenario that expects `typed_mir=consumed` but sees Original means an
admission gate (target, level, budget, key type) became too strict. The
reverse means a gate opened without proof, for example one byte of scratch
budget below the 384-byte boundary. A wrong `rt_dict_*` count means
construction or the probe was dropped, duplicated or reordered. An LLVM
signature failure means the byte-status ABI of `rt_dict_set` and
`rt_dict_contains` diverged from the host preamble.

## Scenarios

### literal dictionary membership physical consumer

#### keeps Original when an explicit target merely resembles host facts

- Lower a parsed probe against a made-up target triple that only resembles the host


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-005
step("Lower a parsed probe against a made-up target triple that only resembles the host")
val graph = collection_literal_graph("fn pick(key: i64) -> bool:\n    {1: 10}.contains_key(key)\n",
    512, 2, "x86_64-madeup")
val mir = serialize_mir_module(graph)
expect(mir).to_contain("typed_mir=original")
expect(mir).to_contain("target.admitted=false")
expect(mir.contains("typed_mir=consumed")).to_be(false)
```

</details>

#### consumes bounded linear selection from real parsed parameter types

- Lower parsed integer parameter membership to guarded MIR
   - Expected: mir does not contain `HIR_ERROR:`
   - Expected: mir does not contain `MIR_ERROR:`


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Lower parsed integer parameter membership to guarded MIR")
# @req REQ-PSC-003 REQ-PSC-005
val mir = collection_literal_mir("fn pick(key: i64) -> bool:\n    {1: 10, 2: 20}.contains_key(key)\n", 384)
expect(mir.contains("HIR_ERROR:")).to_equal(false)
expect(mir.contains("MIR_ERROR:")).to_equal(false)
expect(mir).to_contain("typed_mir=consumed")
expect(mir).to_contain("selected=linear")
expect(mir).to_contain("rt_dict_new")
expect(mir).to_contain("rt_dict_set")
expect(mir).to_contain("collection_original_on_failed_insert")
```

</details>

#### keeps original when scratch budget is one byte too small

- Reject the candidate at the exact extra scratch boundary


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Reject the candidate at the exact extra scratch boundary")
val mir = collection_literal_mir("fn pick(key: i64) -> bool:\n    {1: 10, 2: 20}.contains_key(key)\n", 383)
expect(mir).to_contain("rt_dict_contains")
expect(mir).to_contain("memory-budget-exceeded")
expect(mir).to_contain("typed_mir=original")
```

</details>

#### keeps original without a budget or at optimization level zero

- Preserve Original without explicit optimization admission


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Preserve Original without explicit optimization admission")
val source = "fn pick(key: i64) -> bool:\n    {1: 10}.contains_key(key)\n"
expect(collection_literal_mir(source, -1)).to_contain("rt_dict_contains")
expect(collection_literal_mir(source, 1024, 0)).to_contain("rt_dict_contains")
```

</details>

#### rejects ambiguous probe types and noninteger keys

- Reject absent primitive equality evidence


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Reject absent primitive equality evidence")
expect(collection_literal_mir("fn pick(key: Any) -> bool:\n    {1: 10}.contains_key(key)\n", 1024)).to_contain("rt_dict_contains")
expect(collection_literal_mir("fn pick(key: text) -> bool:\n    {\"x\": 10}.contains_key(key)\n", 1024)).to_contain("rt_dict_contains")
```

</details>

#### retains construction before one side effecting typed probe call

- Check construction and probe call count and order in emitted MIR
   - Expected: mir.split("rt_dict_new").len() equals `2)  # oracle: one allocation call splits the text into two parts`
   - Expected: mir.split("rt_dict_set").len() equals `3)  # oracle: the two literal entries emit two insertion calls, so three parts`
   - Expected: mir.split("rt_dict_contains").len() equals `2)  # oracle: one probe emits one membership call, so two parts`
   - Expected: function.split("probe").len() equals `2)  # oracle: the effectful probe is called exactly once, so two parts`
   - Expected: construction.split("rt_dict_new").len() equals `2)  # oracle: construction before the probe allocates exactly once`
   - Expected: construction.split("rt_dict_set").len() equals `3)  # oracle: construction before the probe inserts the two literal entries`


<details>
<summary>Executable SSpec</summary>

Runnable source: 16 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Check construction and probe call count and order in emitted MIR")
val source = "fn probe() -> i64:\n    print 7\n    2\nfn pick() -> bool:\n    {1: 10, 2: 20}.contains_key(probe())\n"
val mir = collection_literal_mir(source, 384)
expect(mir).to_contain("typed_mir=consumed")
expect(mir).to_contain("rt_dict_set")
expect(mir).to_contain("collection_original_on_failed_insert")
expect(mir.split("rt_dict_new").len()).to_equal(2)  # oracle: one allocation call splits the text into two parts
expect(mir.split("rt_dict_set").len()).to_equal(3)  # oracle: the two literal entries emit two insertion calls, so three parts
expect(mir.split("rt_dict_contains").len()).to_equal(2)  # oracle: one probe emits one membership call, so two parts
val function = collection_literal_function(source, "pick")
expect(function.split("probe").len()).to_equal(2)  # oracle: the effectful probe is called exactly once, so two parts
val probe_at = function.index_of("probe")
val construction = function[0:probe_at]
expect(construction.split("rt_dict_new").len()).to_equal(2)  # oracle: construction before the probe allocates exactly once
expect(construction.split("rt_dict_set").len()).to_equal(3)  # oracle: construction before the probe inserts the two literal entries
expect(function).to_contain("\"return_type\":\"I8\"")
```

</details>

#### executes the Original branch after a failed insertion

- Execute generated guard with successful and failed insertion statuses
   - Expected: collection_literal_fault_model(true) equals `0)  # oracle: a failed first insertion falls back to Original, which misses k... (full value in folded executable source)`
   - Expected: collection_literal_fault_model(false) equals `1)  # oracle: successful insertions let the guarded scan find key 1`


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Execute generated guard with successful and failed insertion statuses")
expect(collection_literal_fault_model(true)).to_equal(0)  # oracle: a failed first insertion falls back to Original, which misses key 1
expect(collection_literal_fault_model(false)).to_equal(1)  # oracle: successful insertions let the guarded scan find key 1
```

</details>

#### preserves duplicate insertion attempts with one guarded membership

- Keep duplicate construction and explain the failure fallback
   - Expected: mir.split("rt_dict_set").len() equals `4)  # oracle: the three literal entries, including the duplicate key, emit th... (full value in folded executable source)`
   - Expected: mir does not contain `fallback=none-after-selection`


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Keep duplicate construction and explain the failure fallback")
val mir = collection_literal_mir("fn pick(key: i64) -> bool:\n    {1: 10, 2: 20, 1: 30}.contains_key(key)\n", 512)
expect(mir).to_contain("typed_mir=consumed")
expect(mir.split("rt_dict_set").len()).to_equal(4)  # oracle: the three literal entries, including the duplicate key, emit three insertions
expect(mir).to_contain("fallback=original-on-materialization-failure")
expect(mir.contains("fallback=none-after-selection")).to_equal(false)
```

</details>

#### separates policy budget and target compiler cache identities

- Compare compilation identities for every new semantic input
   - Expected: baseline.hash == policy.hash is false
   - Expected: baseline.hash == budget.hash is false
   - Expected: baseline.hash == target.hash is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Compare compilation identities for every new semantic input")
val baseline = compile_options_hash_compute("llvm", 2, false, false, false, "dev", [], [], [], [], "moderate", 512, "x86_64-unknown-linux-gnu")
val policy = compile_options_hash_compute("llvm", 2, false, false, false, "dev", [], [], [], [], "strict", 512, "x86_64-unknown-linux-gnu")
val budget = compile_options_hash_compute("llvm", 2, false, false, false, "dev", [], [], [], [], "moderate", 511, "x86_64-unknown-linux-gnu")
val target = compile_options_hash_compute("llvm", 2, false, false, false, "dev", [], [], [], [], "moderate", 512, "aarch64-unknown-linux-gnu")
expect(baseline.hash == policy.hash).to_equal(false)
expect(baseline.hash == budget.hash).to_equal(false)
expect(baseline.hash == target.hash).to_equal(false)
```

</details>

#### preserves the empty receiver allocation and an effectful probe

- Lower empty membership without deleting construction or probe calls
   - Expected: function.split("rt_dict_new").len() equals `2)  # oracle: the empty receiver is still allocated exactly once`
   - Expected: function does not contain `rt_dict_set`
   - Expected: function.split("probe").len() equals `2)  # oracle: the effectful probe is called exactly once, so two parts`
   - Expected: collection_literal_fault_model(false, true, false) equals `0)  # oracle: an empty receiver contains no key, so membership is 0`
   - Expected: collection_literal_fault_model(false, true, true) equals `0)  # oracle: a failed allocation falls back to Original, which also reports 0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Lower empty membership without deleting construction or probe calls")
val source = "fn probe() -> i64:\n    print 7\n    1\nfn pick() -> bool:\n    {}.contains_key(probe())\n"
val mir = collection_literal_mir(source, 128)
expect(mir).to_contain("typed_mir=consumed")
expect(mir).to_contain("static.size=0")
val function = collection_literal_function(source, "pick")
expect(function.split("rt_dict_new").len()).to_equal(2)  # oracle: the empty receiver is still allocated exactly once
expect(function.contains("rt_dict_set")).to_equal(false)
expect(function.split("probe").len()).to_equal(2)  # oracle: the effectful probe is called exactly once, so two parts
expect(function.index_of("rt_dict_new")).to_be_less_than(function.index_of("probe"))
expect(function).to_contain("collection_linear")
expect(collection_literal_fault_model(false, true, false)).to_equal(0)  # oracle: an empty receiver contains no key, so membership is 0
expect(collection_literal_fault_model(false, true, true)).to_equal(0)  # oracle: a failed allocation falls back to Original, which also reports 0
```

</details>

#### uses the runtime byte status in generated LLVM and the host preamble

- Compare actual emitted and prefixed dictionary call signatures


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Compare actual emitted and prefixed dictionary call signatures")
val source = "fn pick(key: i64) -> bool:\n    {1: 10, 2: 20}.contains_key(key)\n"
val graph = collection_literal_graph(source, 384)
var translator = MirToLlvm.create("collection_status", CodegenTarget.X86_64, nil)
val llvm = translator.translate_module(graph)
val preamble = generate_runtime_declarations_for_target(CodegenTarget.X86_64)
expect(llvm).to_contain("call i8 @rt_dict_set(")
expect(llvm).to_contain("call i8 @rt_dict_contains(")
expect(preamble).to_contain("declare i8 @rt_dict_set(i64, i64, i64)")
expect(preamble).to_contain("declare i8 @rt_dict_contains(i64, i64)")
```

</details>

#### keeps ignored setters and ordinary membership on the same byte ABI

- Lower preexisting mutation and membership callers through LLVM
   - Expected: llvm does not contain `call i64 @rt_dict_set(`
   - Expected: llvm does not contain `call i64 @rt_dict_contains(`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Lower preexisting mutation and membership callers through LLVM")
val source = "fn pick() -> bool:\n    val values = {1: 10}\n    values.set(2, 20)\n    values.contains_key(2)\n"
val graph = collection_literal_graph(source, -1)
var translator = MirToLlvm.create("collection_original_status", CodegenTarget.X86_64, nil)
val llvm = translator.translate_module(graph)
expect(llvm).to_contain("call i8 @rt_dict_set(")
expect(llvm).to_contain("call i8 @rt_dict_contains(")
expect(llvm.contains("call i64 @rt_dict_set(")).to_equal(false)
expect(llvm.contains("call i64 @rt_dict_contains(")).to_equal(false)
```

</details>

#### retains the actual consumed receipt through module reconstructions

- Transform parsed membership MIR and compare the complete original receipt
   - Expected: graph.collection_plan_explanations.len() equals `1)  # oracle: one consumed membership site produces one explanation receipt`
   - Expected: simd.collection_plan_explanations equals `expected`
   - Expected: vectorized.collection_plan_explanations equals `expected`
   - Expected: inlined.collection_plan_explanations equals `expected`
   - Expected: projected.ok is true
   - Expected: projected.module.collection_plan_explanations equals `expected`
   - Expected: produced.ok is true
   - Expected: produced.module.collection_plan_explanations equals `expected`
   - Expected: traced.collection_plan_explanations equals `expected`


<details>
<summary>Executable SSpec</summary>

Runnable source: 24 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Transform parsed membership MIR and compare the complete original receipt")
val source = "fn probe() -> i64:\n    1\nfn pick() -> bool:\n    {1: 10, 2: 20}.contains_key(probe())\n"
val graph = collection_literal_graph(source, 384)
expect(graph.functions.len()).to_be_greater_than(1)
expect(graph.collection_plan_explanations.len()).to_equal(1)  # oracle: one consumed membership site produces one explanation receipt
val expected = graph.collection_plan_explanations
expect(expected[0]).to_contain("typed_mir=consumed")

val simd = run_simd_lowering(graph)
expect(simd.collection_plan_explanations).to_equal(expected)
val vectorized = run_auto_vectorization(simd)
expect(vectorized.collection_plan_explanations).to_equal(expected)
var inliner = ModuleInliner.new(500, InlinePolicy.Aggressive)
val inlined = inliner.inline_module(vectorized)
expect(inlined.collection_plan_explanations).to_equal(expected)
val projected = lower_mir_storage_project_fields_v1(inlined, [])
expect(projected.ok).to_equal(true)
expect(projected.module.collection_plan_explanations).to_equal(expected)
val produced = produce_mir_typed_storage_views_v1(projected.module, [])
expect(produced.ok).to_equal(true)
expect(produced.module.collection_plan_explanations).to_equal(expected)
val traced = inject_debug_trace(produced.module, "functions")
expect(traced.collection_plan_explanations).to_equal(expected)
expect(serialize_mir_module(traced)).to_contain("typed_mir=consumed")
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

- `REQ-PSC-005`
- `REQ-PSC-003`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `8940d1e9e5df0578a9d978bb92c2348146bd5823449769bfadb32c0388731204`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `8940d1e9e5df0578a9d978bb92c2348146bd5823449769bfadb32c0388731204`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `8940d1e9e5df0578a9d978bb92c2348146bd5823449769bfadb32c0388731204`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **93/100**; effective score: **93/100**; blockers: **0**.

SSpec documentization score: 93/100
source: 01_unit/compiler/mir/collection_literal_membership_spec.spl
mirror: doc/06_spec/01_unit/compiler/mir/collection_literal_membership_spec.md (current)
findings: 4 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=70 coverage=100 maintainability=80
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
01_unit/compiler/mir/collection_literal_membership_spec.spl:139:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'keeps Original when an explicit target merely resembles host facts' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/compiler/mir/collection_literal_membership_spec.spl:149:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'consumes bounded linear selection from real parsed parameter types' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/compiler/mir/collection_literal_membership_spec.spl:161:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'keeps original when scratch budget is one byte too small' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
doc/06_spec/01_unit/compiler/mir/collection_literal_membership_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
