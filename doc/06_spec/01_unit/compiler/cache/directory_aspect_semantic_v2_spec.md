# Local aspect typed semantic observations

> Purpose: document and pin `src/compiler/80.driver/cache/directory_aspect_semantic_v2.spl`

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 13 | 13 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Local aspect typed semantic observations

Purpose: document and pin `src/compiler/80.driver/cache/directory_aspect_semantic_v2.spl`

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/cache/directory_aspect_semantic_v2_spec.spl` |
| Updated | 2026-12-01 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience

Purpose: document and pin `src/compiler/80.driver/cache/directory_aspect_semantic_v2.spl`
and its draft producer `directory_aspect_capture_v2.spl`. While the real
parser and HIR owners are alive, the driver captures a draft of every local
aspect declaration, then binds each handler to its actual local function to
record its ABI signature and effects digests. The resulting interface digest
is what directory caches key on; a whole-object observation binds it to an
emitted object without changing the interface.

Scope: draft capture and its refusals, semantic capture (draft currency,
module ownership, supported declaration forms, family ordering, handler
resolution and ABI), the driver entry point, and the object observation.
These are actual parser and HIR owner scenarios; they are not evidence for
the full source inventory, provider or object publication route.

Audience: compiler engineers working on directory TLDR caches and aspect
weaving, and reviewers checking that a cache key never trusts a guess.

## Assumptions and preconditions

The fixture parses real source at `pkg/aspects.spl`, seals the parser
inventory, and lowers the same parser module to HIR. Object receipts in this
spec are structural join fixtures; their hashes are not evidence of emitted
files.

## Operator workflow

1. Run `bin/simple test test/01_unit/compiler/cache/directory_aspect_semantic_v2_spec.spl`.
2. Measure decision/condition coverage with
   `SIMPLE_EXECUTION_MODE=interpreter SIMPLE_COVERAGE=1 SIMPLE_COVERAGE_OUTPUT=<f> <seed> run <this spec>`
   (doc/07_guide/infra/testing/coverage.md).

## Lifecycle

Research: doc/01_research/local/dir_tldr_aspect.md
Plan: doc/03_plan/compiler/cache/generic_aop_macro_semantic_cache_plan_2026-10-24.md
Architecture: doc/04_architecture/compiler/aspect_dynload/typed_facet_pipeline_2026-08-22.md
Design: doc/05_design/compiler/cache/aspect_tldr_async_trace.md

## Compatibility and limitations

Unsupported: non-static modes, unknown families, unmeasurable or prohibited
logical kinds, logical advice without all three obligations, imported or
ambiguous handlers, handlers with parameters, type parameters or a non-unit
result. Each is an error, never a silently smaller inventory. Byte and item
budgets (1 MiB interface, 1024 declarations) are not exercised here.

## Verification guidance and troubleshooting

Every refusal returns a distinct error text; the scenarios assert it. If a
capture unexpectedly fails, read the error first: `draft-not-current` means
the epoch or source projection moved, `handler-unresolved` means the handler
name is not a unique local function. Recovery is a fresh parse in the current
epoch, never reusing a stale draft.

Requirement ids: REQ-DIR-ASPECT-SEM-001 (draft capture), REQ-DIR-ASPECT-SEM-002
(semantic capture and refusals), REQ-DIR-ASPECT-SEM-003 (object observation).

## Scenarios

### local aspect semantics: draft capture

#### refuses a draft from an invalid epoch, an empty parser path, or no fresh parser run

- Parse the fixture, then capture drafts with each precondition broken
- Observe every broken precondition yields no draft and the intact one yields a draft
   - Exec capture: after_step
   - Evidence: execution result verified by 5 expected checks
   - Expected: bad_epoch.is_none() is true
   - Expected: no_path.is_none() is true
   - Expected: negative.is_none() is true
   - Expected: no_run.is_none() is true
   - Expected: fine.is_some() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 19 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-DIR-ASPECT-SEM-001
step("Parse the fixture, then capture drafts with each precondition broken")
val before = parser_initialization_generation_v1()
val parsed = parse_and_build_module_checked_reference_v1(ASPECT_SEMANTIC_SOURCE, PATH).unwrap()
val after = parser_initialization_generation_v1()
val category = category_of(ASPECT_SEMANTIC_SOURCE, parsed)
val good = DirectorySourceEpochV2(driver_identity: 1, generation: 1)
val owner = ModuleSurfaceParserOwner.new(parsed)
val bad_epoch = directory_aspect_capture_v2(owner, PATH, category, DirectorySourceEpochV2(driver_identity: 0, generation: 1), before, after)
val no_path = directory_aspect_capture_v2(owner, "", category, good, before, after)
val negative = directory_aspect_capture_v2(owner, PATH, category, good, -1, after)
val no_run = directory_aspect_capture_v2(owner, PATH, category, good, after, after)
val fine = directory_aspect_capture_v2(owner, PATH, category, good, before, after)
step("Observe every broken precondition yields no draft and the intact one yields a draft")
expect(bad_epoch.is_none()).to_equal(true)
expect(no_path.is_none()).to_equal(true)
expect(negative.is_none()).to_equal(true)
expect(no_run.is_none()).to_equal(true)
expect(fine.is_some()).to_equal(true)
```

</details>

### local aspect semantics: semantic capture

#### captures the actual local handler ABI and effects

- Capture the semantic observation of one forward advice
- Observe one handler named observe with sha256 signature, effects and interface digests
   - Exec capture: after_step
   - Evidence: execution result verified by 5 expected checks
   - Expected: result.handlers.len() equals `1)  # oracle: one @advice declaration`
   - Expected: result.handlers[0].declaration.handler equals `observe`
   - Expected: result.handlers[0].signature_digest.byte_len() equals `64)  # oracle: sha256 hex width`
   - Expected: result.handlers[0].effects_digest.byte_len() equals `64)  # oracle: sha256 hex width`
   - Expected: result.interface_digest.byte_len() equals `64)  # oracle: sha256 hex width`


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-DIR-ASPECT-SEM-002
step("Capture the semantic observation of one forward advice")
val pair = aspect_semantic_fixture(ASPECT_SEMANTIC_SOURCE)
val result = capture(pair.0, pair.1).unwrap()
step("Observe one handler named observe with sha256 signature, effects and interface digests")
expect(result.handlers.len()).to_equal(1)  # oracle: one @advice declaration
expect(result.handlers[0].declaration.handler).to_equal("observe")
expect(result.handlers[0].signature_digest.byte_len()).to_equal(64)  # oracle: sha256 hex width
expect(result.handlers[0].effects_digest.byte_len()).to_equal(64)  # oracle: sha256 hex width
expect(result.interface_digest.byte_len()).to_equal(64)  # oracle: sha256 hex width
```

</details>

#### distinguishes a complete empty inventory from an incomplete draft

- Capture a module with no advice, then the same draft marked incomplete
- Observe a known-empty result and a refusal for the incomplete draft
   - Exec capture: after_step
   - Evidence: execution result verified by 2 expected checks
   - Expected: result.handlers.len() equals `0)  # oracle: no advice declared`
   - Expected: capture(incomplete, pair.1).is_err() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-DIR-ASPECT-SEM-002
step("Capture a module with no advice, then the same draft marked incomplete")
val pair = aspect_semantic_fixture("fn ordinary() -> i64:\n    7\n")
val result = capture(pair.0, pair.1).unwrap()
var incomplete = pair.0
incomplete.inventory_complete = false
step("Observe a known-empty result and a refusal for the incomplete draft")
expect(result.handlers.len()).to_equal(0)  # oracle: no advice declared
expect(capture(incomplete, pair.1).is_err()).to_equal(true)
```

</details>

#### refuses a stale source epoch or source projection

- Capture with a later epoch and with a changed preprocessed digest
- Observe both are refused
   - Exec capture: after_step
   - Evidence: execution result verified by 2 expected checks
   - Expected: directory_aspect_semantic_capture_v2(pair.0, pair.0.source, stale, pair.1, PATH).is_err() is true
   - Expected: directory_aspect_semantic_capture_v2(pair.0, changed, pair.0.epoch, pair.1, PATH).is_err() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-DIR-ASPECT-SEM-002
step("Capture with a later epoch and with a changed preprocessed digest")
val pair = aspect_semantic_fixture(ASPECT_SEMANTIC_SOURCE)
val stale = DirectorySourceEpochV2(driver_identity: 1, generation: 2)
var changed = pair.0.source
changed.preprocessed_digest = sha256_text("different parser input")
step("Observe both are refused")
expect(directory_aspect_semantic_capture_v2(pair.0, pair.0.source, stale, pair.1, PATH).is_err()).to_equal(true)
expect(directory_aspect_semantic_capture_v2(pair.0, changed, pair.0.epoch, pair.1, PATH).is_err()).to_equal(true)
```

</details>

#### refuses a module that is not the owner of the source path

- Capture with an empty source path and with another file's path
- Observe both are refused as an owner mismatch
   - Text capture: after_step
   - Evidence: text output verified by 2 expected checks
   - Expected: empty.unwrap_err() equals `directory-aspect-module-owner-mismatch`
   - Expected: other.unwrap_err() equals `directory-aspect-module-owner-mismatch`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-DIR-ASPECT-SEM-002
step("Capture with an empty source path and with another file's path")
val pair = aspect_semantic_fixture(ASPECT_SEMANTIC_SOURCE)
val empty = directory_aspect_semantic_capture_v2(pair.0, pair.0.source, pair.0.epoch, pair.1, "")
val other = directory_aspect_semantic_capture_v2(pair.0, pair.0.source, pair.0.epoch, pair.1, "pkg/other.spl")
step("Observe both are refused as an owner mismatch")
expect(empty.unwrap_err()).to_equal("directory-aspect-module-owner-mismatch")
expect(other.unwrap_err()).to_equal("directory-aspect-module-owner-mismatch")
```

</details>

#### refuses every declaration form it cannot weave

- Replace the declaration with one broken in each supported-form condition
- Observe each is refused as an unavailable form
   - Exec capture: after_step
   - Evidence: execution result verified by 2 expected checks
   - Expected: e equals `directory-aspect-form-unavailable`
   - Expected: errors.len() equals `8)  # oracle: one refusal per broken declaration`


<details>
<summary>Executable SSpec</summary>

Runnable source: 20 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-DIR-ASPECT-SEM-002
val pair = aspect_semantic_fixture(ASPECT_SEMANTIC_SOURCE)
val b = pair.0.declarations[0]
step("Replace the declaration with one broken in each supported-form condition")
val broken = [
    row_like(b, "logical", 0, "", "forward", "submit", "static", true),
    row_like(b, "logical", 0, "observe", "forward", "", "static", true),
    row_like(b, "logical", 0, "observe", "forward", "submit", "dynamic", true),
    row_like(b, "physical", 0, "observe", "forward", "submit", "static", true),
    row_like(b, "logical", 0, "observe", "no_such_kind", "submit", "static", true),
    row_like(b, "logical", 0, "observe", "scene_commit", "submit", "static", true),
    row_like(b, "logical", 0, "observe", "forward", "submit", "static", false),
    row_like(b, "mir", 0, "observe", "sideways", "submit", "static", false)]
var errors: [text] = []
for row in broken:
    errors.push(capture_error(pair.0, pair.1, [row]))
step("Observe each is refused as an unavailable form")
for e in errors:
    expect(e).to_equal("directory-aspect-form-unavailable")
expect(errors.len()).to_equal(8)  # oracle: one refusal per broken declaration
```

</details>

#### accepts a MIR advice row and reuses one handler's digests across rows

- Capture a MIR before-advice and a logical row that share the observe handler
- Observe two handlers with the same signature digest
   - Exec capture: after_step
   - Evidence: execution result verified by 2 expected checks
   - Expected: result.handlers.len() equals `2)  # oracle: one per declaration row`
   - Expected: result.handlers[0].signature_digest equals `result.handlers[1].signature_digest`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-DIR-ASPECT-SEM-002
val pair = aspect_semantic_fixture(ASPECT_SEMANTIC_SOURCE)
val b = pair.0.declarations[0]
step("Capture a MIR before-advice and a logical row that share the observe handler")
val rows = [row_like(b, "mir", 0, "observe", "before", "submit", "static", false), b]
val result = capture(with_rows(pair.0, rows), pair.1).unwrap()
step("Observe two handlers with the same signature digest")
expect(result.handlers.len()).to_equal(2)  # oracle: one per declaration row
expect(result.handlers[0].signature_digest).to_equal(result.handlers[1].signature_digest)
```

</details>

#### refuses out-of-order family indexes and unresolved handlers

- Capture a row with family index 3 and a row naming a missing handler
- Observe the distinct refusals
   - Text capture: after_step
   - Evidence: text output verified by 2 expected checks
   - Expected: order equals `directory-aspect-family-order-invalid`
   - Expected: missing equals `directory-aspect-handler-unresolved`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-DIR-ASPECT-SEM-002
val pair = aspect_semantic_fixture(ASPECT_SEMANTIC_SOURCE)
val b = pair.0.declarations[0]
step("Capture a row with family index 3 and a row naming a missing handler")
val order = capture_error(pair.0, pair.1, [row_like(b, "logical", 3, "observe", "forward", "submit", "static", true)])
val missing = capture_error(pair.0, pair.1, [row_like(b, "logical", 0, "nowhere", "forward", "submit", "static", true)])
step("Observe the distinct refusals")
expect(order).to_equal("directory-aspect-family-order-invalid")
expect(missing).to_equal("directory-aspect-handler-unresolved")
```

</details>

#### refuses a handler whose ABI is not a unit function without parameters

- Capture advice whose handler takes a parameter, and advice whose handler returns i64
- Observe the ABI and the result refusals
   - Text capture: after_step
   - Evidence: text output verified by 2 expected checks
   - Expected: capture(with_param.0, with_param.1).unwrap_err() equals `directory-aspect-handler-owner-or-abi-unavailable`
   - Expected: capture(with_result.0, with_result.1).unwrap_err() equals `directory-aspect-handler-result-unavailable`


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-DIR-ASPECT-SEM-002
step("Capture advice whose handler takes a parameter, and advice whose handler returns i64")
val with_param = aspect_semantic_fixture("@advice(forward, submit)\n@readonly\n@noalloc\n@bounded_time\nfn observe(n: i64):\n    return\n")
val with_result = aspect_semantic_fixture("@advice(forward, submit)\n@readonly\n@noalloc\n@bounded_time\nfn observe() -> i64:\n    7\n")
step("Observe the ABI and the result refusals")
expect(capture(with_param.0, with_param.1).unwrap_err()).to_equal("directory-aspect-handler-owner-or-abi-unavailable")
expect(capture(with_result.0, with_result.1).unwrap_err()).to_equal("directory-aspect-handler-result-unavailable")
```

</details>

#### refuses an imported handler even with an identical short name

- Rewrite the observe symbol's defining module to another file and capture
- Observe the imported handler is refused
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: capture(pair.0, module).is_err() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-DIR-ASPECT-SEM-002
step("Rewrite the observe symbol's defining module to another file and capture")
val pair = aspect_semantic_fixture(ASPECT_SEMANTIC_SOURCE)
var module = pair.1
for function in module.functions.values():
    if function.name == "observe":
        var symbol = module.symbols.symbols[function.symbol.id]
        symbol.defining_module = Some("other/module.spl")
        module.symbols.symbols[function.symbol.id] = symbol
step("Observe the imported handler is refused")
expect(capture(pair.0, module).is_err()).to_equal(true)
```

</details>

#### captures through the driver entry point only for a clean, current lowering

- Register the draft and projection in a compile context, then call the driver entry point
- Observe only the registered, error-free, unedited, current lowering yields an observation
   - Text capture: after_step
   - Evidence: text output verified by 5 expected checks
   - Expected: empty.is_none() is true
   - Expected: ok.is_some() is true
   - Expected: errors.is_none() is true
   - Expected: edited.is_none() is true
   - Expected: stale.is_none() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 19 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-DIR-ASPECT-SEM-002
step("Register the draft and projection in a compile context, then call the driver entry point")
val pair = aspect_semantic_fixture(ASPECT_SEMANTIC_SOURCE)
var ctx = CompileContext.create(CompileOptions.default())
val empty = driver_directory_aspect_semantic_v2(ctx, pair.1, PATH, ASPECT_SEMANTIC_SOURCE, 0)
ctx.directory_source_epoch_v2 = Some(pair.0.epoch)
ctx.directory_aspect_drafts_v2[PATH] = pair.0
ctx.directory_category_projections_v2[PATH] = pair.0.source
val ok = driver_directory_aspect_semantic_v2(ctx, pair.1, PATH, ASPECT_SEMANTIC_SOURCE, 0)
val errors = driver_directory_aspect_semantic_v2(ctx, pair.1, PATH, ASPECT_SEMANTIC_SOURCE, 1)
val edited = driver_directory_aspect_semantic_v2(ctx, pair.1, PATH, ASPECT_SEMANTIC_SOURCE + "\n", 0)
ctx.directory_source_epoch_v2 = Some(DirectorySourceEpochV2(driver_identity: 1, generation: 2))
val stale = driver_directory_aspect_semantic_v2(ctx, pair.1, PATH, ASPECT_SEMANTIC_SOURCE, 0)
step("Observe only the registered, error-free, unedited, current lowering yields an observation")
expect(empty.is_none()).to_equal(true)
expect(ok.is_some()).to_equal(true)
expect(errors.is_none()).to_equal(true)
expect(edited.is_none()).to_equal(true)
expect(stale.is_none()).to_equal(true)
```

</details>

### local aspect semantics: object observation

#### binds the whole object observation without changing the interface

- Observe one object, then the same object with a different object digest
- Observe the interface digest is stable and the implementation digest changes
   - Exec capture: after_step
   - Evidence: execution result verified by 2 expected checks
   - Expected: before.semantic.interface_digest equals `after.semantic.interface_digest`
   - Expected: before.implementation_digest == after.implementation_digest is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-DIR-ASPECT-SEM-003
step("Observe one object, then the same object with a different object digest")
val pair = aspect_semantic_fixture(ASPECT_SEMANTIC_SOURCE)
val semantic = capture(pair.0, pair.1).unwrap()
var object = aspect_object_fixture(semantic)
val before = directory_aspect_object_observe_v2(semantic, object, pair.0.epoch).unwrap()
object.object_digest = sha256_text("changed-whole-object")
val after = directory_aspect_object_observe_v2(semantic, object, pair.0.epoch).unwrap()
step("Observe the interface digest is stable and the implementation digest changes")
expect(before.semantic.interface_digest).to_equal(after.semantic.interface_digest)
expect(before.implementation_digest == after.implementation_digest).to_equal(false)
```

</details>

#### rejects object metadata from another source, generation, or with a malformed receipt

- Observe the receipt with a later epoch and with each identity field broken
- Observe the stale epoch and every broken receipt are rejected
   - Exec capture: after_step
   - Evidence: execution result verified by 3 expected checks
   - Expected: directory_aspect_object_observe_v2(semantic, good, stale).is_none() is true
   - Expected: variants.len() equals `10)  # oracle: one variant per identity field`
   - Expected: accepted equals `0)  # oracle: every variant breaks one bound field`


<details>
<summary>Executable SSpec</summary>

Runnable source: 47 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-DIR-ASPECT-SEM-003
val pair = aspect_semantic_fixture(ASPECT_SEMANTIC_SOURCE)
val semantic = capture(pair.0, pair.1).unwrap()
val good = aspect_object_fixture(semantic)
step("Observe the receipt with a later epoch and with each identity field broken")
val stale = DirectorySourceEpochV2(driver_identity: 1, generation: 2)
var variants: [MirInitializerObjectReceiptV1] = []
var o = good
o.source_digest = sha256_text("other-source")
variants.push(o)
o = good
o.module_identity = "other_module"
variants.push(o)
o = good
o.source_path = "pkg/other.spl"
variants.push(o)
o = good
o.target_triple = "x86_64-unknown-linux-gnu"
variants.push(o)
o = good
o.environment_policy_digest = sha256_text("other-policy")
variants.push(o)
o = good
o.object_size = 0
variants.push(o)
o = good
o.object_digest = "not-a-digest"
variants.push(o)
o = good
o.capsule_identity_digest = "not-a-digest"
variants.push(o)
o = good
o.executing_image_digest = "not-a-digest"
variants.push(o)
o = good
var other_category = good.category
other_category.cfg_decision_digest = sha256_text("other-cfg")
o.category = other_category
variants.push(o)
var accepted = 0
for v in variants:
    if directory_aspect_object_observe_v2(semantic, v, pair.0.epoch).is_some():
        accepted = accepted + 1
step("Observe the stale epoch and every broken receipt are rejected")
expect(directory_aspect_object_observe_v2(semantic, good, stale).is_none()).to_equal(true)
expect(variants.len()).to_equal(10)  # oracle: one variant per identity field
expect(accepted).to_equal(0)  # oracle: every variant breaks one bound field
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

- `REQ-DIR-ASPECT-SEM-001`
- `REQ-DIR-ASPECT-SEM-002`
- `REQ-DIR-ASPECT-SEM-003`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `11dfb20eab66635e7039756d9772e96984dca58e7461d1165674666e9b788250`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `11dfb20eab66635e7039756d9772e96984dca58e7461d1165674666e9b788250`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `11dfb20eab66635e7039756d9772e96984dca58e7461d1165674666e9b788250`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **100/100**; effective score: **100/100**; blockers: **0**.

SSpec documentization score: 100/100
source: 01_unit/compiler/cache/directory_aspect_semantic_v2_spec.spl
mirror: doc/06_spec/01_unit/compiler/cache/directory_aspect_semantic_v2_spec.md (current)
findings: 0 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=100 coverage=100 maintainability=100
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
<!-- sspec-maintain:scorecard:end -->
