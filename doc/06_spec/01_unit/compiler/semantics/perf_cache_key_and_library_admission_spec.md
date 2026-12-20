# perf_cache_key_and_library_admission_spec

> Executable specification of the incremental cache identity and the library cost

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 6 | 6 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# perf_cache_key_and_library_admission_spec

Executable specification of the incremental cache identity and the library cost

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/semantics/perf_cache_key_and_library_admission_spec.spl` |
| Updated | 2026-11-28 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Executable specification of the incremental cache identity and the library cost
model admission in `src/compiler/35.semantics/perf/perf_cache_key_v1.spl`. A
cost summary may only be reused when every input that could change it is
identical, so `PerfCacheKeyV1` binds the function revision, the type
instantiation, the callee summary hashes, the library implementation identity,
the analyzer and model versions, the effect and numeric policy, the target and
the analysis profile into one digest. A library cost model that declares an
unsupported model version, or a bound that still contains unknown terms, is
admitted only as an explicit unknown. Audience: owners of
`src/compiler/35.semantics/perf/` and of the persistent analysis cache.

## Operator workflow
Run `<seed> test test/01_unit/compiler/semantics/perf_cache_key_and_library_admission_spec.spl`.
Cache scenarios change one field of a fixture key and compare digests, so a
failure names the dimension that no longer invalidates the cache. Admission
scenarios break one precondition of a fixture descriptor.

## Compatibility and limitations
The digest is a SHA-256 of length-prefixed fields, so two keys that differ only
in where a field boundary falls still differ. The cache is in memory.

## Verification guidance and troubleshooting
A cache hit after changing a dimension means that dimension is not part of any
of the five key components. A rejected key names the first missing mandatory
field: the revision, then the analyzer and model versions, then the profile.

## Scenarios

### performance cache key

#### digests a complete key and refuses a key missing a mandatory field

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Digest a complete key twice
   - Expected: digest.len() equals `64)  # oracle: the digest is a 64-character hex string`
   - Expected: ck_digest(ck_key()) equals `digest)  # oracle: the same key always has the same digest`
   - Expected: SUPPORTED_PERF_MODEL_VERSION_V1 equals `"perf-model-v1")  # oracle: the supported model version is the version-1 model`
   - Expected: ck_key().function_id equals `"anonymous")  # oracle: a key built without a function id names it anonymous`
- Blank each mandatory field in turn
   - Expected: ck_digest(no_rev) equals `"error:missing function_semantic_revision")  # oracle: without a revision not... (full value in folded executable source)`
   - Expected: ck_digest(no_analyzer) equals `"error:missing analyzer or model version")  # oracle: a missing analyzer vers... (full value in folded executable source)`
   - Expected: ck_digest(no_model) equals `"error:missing analyzer or model version")  # oracle: a missing model version... (full value in folded executable source)`
   - Expected: ck_digest(no_profile) equals `"error:missing analysis_profile")  # oracle: a missing analysis profile is re... (full value in folded executable source)`
   - Expected: ck_digest(nothing) equals `"error:missing function_semantic_revision")  # oracle: the revision is checke... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 25 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-019 REQ-020
step("Digest a complete key twice")
val digest = ck_digest(ck_key())
expect(digest.len()).to_equal(64)  # oracle: the digest is a 64-character hex string
expect(ck_digest(ck_key())).to_equal(digest)  # oracle: the same key always has the same digest
expect(SUPPORTED_PERF_MODEL_VERSION_V1).to_equal("perf-model-v1")  # oracle: the supported model version is the version-1 model
expect(ck_key().function_id).to_equal("anonymous")  # oracle: a key built without a function id names it anonymous
step("Blank each mandatory field in turn")
var no_rev = ck_key()
no_rev.function_semantic_revision = ""
expect(ck_digest(no_rev)).to_equal("error:missing function_semantic_revision")  # oracle: without a revision nothing can be keyed
var no_analyzer = ck_key()
no_analyzer.analyzer_version = ""
expect(ck_digest(no_analyzer)).to_equal("error:missing analyzer or model version")  # oracle: a missing analyzer version is refused
var no_model = ck_key()
no_model.model_version = ""
expect(ck_digest(no_model)).to_equal("error:missing analyzer or model version")  # oracle: a missing model version is refused the same way
var no_profile = ck_key()
no_profile.analysis_profile = ""
expect(ck_digest(no_profile)).to_equal("error:missing analysis_profile")  # oracle: a missing analysis profile is refused
var nothing = ck_key()
nothing.function_semantic_revision = ""
nothing.analyzer_version = ""
nothing.analysis_profile = ""
expect(ck_digest(nothing)).to_equal("error:missing function_semantic_revision")  # oracle: the revision is checked first
```

</details>

#### changes the digest when any dimension changes

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Change each dimension of the key on its own
- Move a field boundary without changing the concatenated text
- Bridge to the shared analysis key
   - Expected: analysis.snapshot_id.len() equals `64)  # oracle: each component of the shared key is a SHA-256 hex string`
   - Expected: analysis.scope_id.len() equals `64)  # oracle: the scope component is a digest too`


<details>
<summary>Executable SSpec</summary>

Runnable source: 44 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-019 REQ-020
step("Change each dimension of the key on its own")
val base = ck_digest(ck_key())
var revision = ck_key()
revision.function_semantic_revision = "rev-2"
expect(ck_digest(revision)).to_not_equal(base)  # oracle: a changed function revision invalidates
var instantiation = ck_key()
instantiation.type_instantiation = "text"
expect(ck_digest(instantiation)).to_not_equal(base)  # oracle: a different type instantiation is a different analysis
var callees = ck_key()
callees.callee_summary_hashes = ["h1", "h3"]
expect(ck_digest(callees)).to_not_equal(base)  # oracle: a changed callee summary invalidates the caller
var library = ck_key()
library.library_implementation_identity = "lib@2"
expect(ck_digest(library)).to_not_equal(base)  # oracle: replacing a library implementation invalidates the summaries that use it
var analyzer = ck_key()
analyzer.analyzer_version = "an-2"
expect(ck_digest(analyzer)).to_not_equal(base)  # oracle: a new analyzer version invalidates
var model = ck_key()
model.model_version = "perf-model-v2"
expect(ck_digest(model)).to_not_equal(base)  # oracle: a new cost model version invalidates
var policy = ck_key()
policy.effect_numeric_policy = "pol-2"
expect(ck_digest(policy)).to_not_equal(base)  # oracle: a changed effect or numeric policy invalidates
var target = ck_key()
target.target_config = "aarch64"
expect(ck_digest(target)).to_not_equal(base)  # oracle: another target is another analysis
var profile = ck_key()
profile.analysis_profile = "perf-deep"
expect(ck_digest(profile)).to_not_equal(base)  # oracle: another analysis profile is another analysis
var scoped = ck_key()
scoped.function_id = "other_fn"
expect(ck_digest(scoped)).to_not_equal(base)  # oracle: the function identity is part of the key
step("Move a field boundary without changing the concatenated text")
var left = ck_key()
left.callee_summary_hashes = ["ab", "c"]
var right = ck_key()
right.callee_summary_hashes = ["a", "bc"]
expect(ck_digest(left)).to_not_equal(ck_digest(right))  # oracle: length prefixes keep the list ["ab","c"] apart from ["a","bc"]
step("Bridge to the shared analysis key")
val analysis = ck_key().to_analysis_key_v1()
expect(analysis.snapshot_id.len()).to_equal(64)  # oracle: each component of the shared key is a SHA-256 hex string
expect(analysis.scope_id.len()).to_equal(64)  # oracle: the scope component is a digest too
expect(analysis.target_id).to_not_equal(analysis.scope_id)  # oracle: the components are derived from different payloads
```

</details>

#### stores summaries by key digest and refuses invalid keys

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Put a summary, read it back, and read with another key
   - Expected: cache.size() equals `0)  # oracle: a new cache is empty`
   - Expected: ck_put_outcome(stored) equals `"ok:64")  # oracle: a valid key is stored under its 64-character digest`
   - Expected: cache.size() equals `1)  # oracle: one entry`
   - Expected: cache.get(ck_key()).unwrap().function_id equals `"f")  # oracle: the same key finds the summary`
   - Expected: cache.get(other).? is false
- Overwrite the entry, and use a key with no revision
   - Expected: cache.size() equals `1)  # oracle: the same key replaces the entry instead of adding one`
   - Expected: cache.get(ck_key()).unwrap().function_id equals `"g")  # oracle: the replacement is what is read`
   - Expected: ck_put_outcome(refused) equals `"err:missing function_semantic_revision")  # oracle: an invalid key cannot store`
   - Expected: cache.size() equals `1)  # oracle: and the cache is unchanged`
   - Expected: cache.get(invalid).? is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 21 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-019 REQ-020
step("Put a summary, read it back, and read with another key")
var cache = PerfSummaryCacheV1.new()
expect(cache.size()).to_equal(0)  # oracle: a new cache is empty
val stored = cache.put(ck_key(), ck_summary("f"))
expect(ck_put_outcome(stored)).to_equal("ok:64")  # oracle: a valid key is stored under its 64-character digest
expect(cache.size()).to_equal(1)  # oracle: one entry
expect(cache.get(ck_key()).unwrap().function_id).to_equal("f")  # oracle: the same key finds the summary
var other = ck_key()
other.target_config = "riscv64"
expect(cache.get(other).?).to_equal(false)  # oracle: a key with another target misses
step("Overwrite the entry, and use a key with no revision")
cache.put(ck_key(), ck_summary("g"))
expect(cache.size()).to_equal(1)  # oracle: the same key replaces the entry instead of adding one
expect(cache.get(ck_key()).unwrap().function_id).to_equal("g")  # oracle: the replacement is what is read
var invalid = ck_key()
invalid.function_semantic_revision = ""
val refused = cache.put(invalid, ck_summary("h"))
expect(ck_put_outcome(refused)).to_equal("err:missing function_semantic_revision")  # oracle: an invalid key cannot store
expect(cache.size()).to_equal(1)  # oracle: and the cache is unchanged
expect(cache.get(invalid).?).to_equal(false)  # oracle: an invalid key never hits
```

</details>

### library cost model admission

#### admits a current, complete model as an imported contract

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Admit the fixture descriptor
   - Expected: res.admitted is true
   - Expected: res.finding.? is false
   - Expected: res.bound.rendered_expression equals `"n*log(n)")  # oracle: the claimed bound is normalized and rendered`
   - Expected: res.bound.status equals `AnalysisResultStatus.Complete)  # oracle: a complete bound`
   - Expected: res.bound.origin equals `BoundOrigin.ImportedContract)  # oracle: the origin is the library's own cont... (full value in folded executable source)`
   - Expected: res.bound.regime equals `BoundRegime.WorstCase)  # oracle: the claimed regime is kept`
   - Expected: res.bound.assumptions equals `["comparison_is_constant"])  # oracle: the claimed assumptions are kept`
   - Expected: res.bound.provenance_id equals `"lib_model:std.sort:impl-9")  # oracle: provenance names the symbol and its i... (full value in folded executable source)`
   - Expected: res.bound.resource equals `PerfResourceDimension.Work)  # oracle: a library model bounds work`


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012 REQ-019
step("Admit the fixture descriptor")
val res = admit_library_cost_model_v1(ck_descriptor(), "perf-model-v1")
expect(res.admitted).to_equal(true)  # oracle: a complete model with the supported version is admitted
expect(res.finding.?).to_equal(false)  # oracle: an admitted model has no finding
expect(res.bound.rendered_expression).to_equal("n*log(n)")  # oracle: the claimed bound is normalized and rendered
expect(res.bound.status).to_equal(AnalysisResultStatus.Complete)  # oracle: a complete bound
expect(res.bound.origin).to_equal(BoundOrigin.ImportedContract)  # oracle: the origin is the library's own contract, not inference
expect(res.bound.regime).to_equal(BoundRegime.WorstCase)  # oracle: the claimed regime is kept
expect(res.bound.assumptions).to_equal(["comparison_is_constant"])  # oracle: the claimed assumptions are kept
expect(res.bound.provenance_id).to_equal("lib_model:std.sort:impl-9")  # oracle: provenance names the symbol and its implementation identity
expect(res.bound.resource).to_equal(PerfResourceDimension.Work)  # oracle: a library model bounds work
```

</details>

#### downgrades to an unknown bound with a finding when the model is unsupported

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Break each precondition of the descriptor in turn
   - Expected: res.admitted is false
   - Expected: res.bound.status equals `AnalysisResultStatus.Unknown)  # oracle: the replacement bound is unknown`
   - Expected: res.finding.unwrap().rule_code equals `"PERF-ANALYSIS-001")  # oracle: the refusal is reported as an analysis finding`
   - Expected: old.bound.rendered_expression equals `"unknown(unsupported_model_version_perf-model-v0)")  # oracle: the unknown te... (full value in folded executable source)`
   - Expected: old.finding.unwrap().stable_occurrence_id equals `"std.sort:PERF-ANALYSIS-001:model_version")  # oracle: occurrence ids are per... (full value in folded executable source)`
   - Expected: old.finding.unwrap().tier equals `PerfAnalysisTier.T2Compositional)  # oracle: admission is a compositional-tie... (full value in folded executable source)`
   - Expected: old.bound.origin equals `BoundOrigin.ImportedContract)  # oracle: the bound is still attributed to the... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 26 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012 REQ-019
step("Break each precondition of the descriptor in turn")
var no_symbol = ck_descriptor()
no_symbol.library_symbol = ""
var no_identity = ck_descriptor()
no_identity.library_implementation_identity = ""
var no_version = ck_descriptor()
no_version.model_version = ""
var old_version = ck_descriptor()
old_version.model_version = "perf-model-v0"
val cases: [(LibraryCostModelDescriptorV1, text)] = [
    (no_symbol, "perf-model-v1"), (no_identity, "perf-model-v1"),
    (no_version, "perf-model-v1"), (old_version, "perf-model-v1"),
    (ck_descriptor(), "")
]
for pair in cases:
    val res = admit_library_cost_model_v1(pair.0, pair.1)
    expect(res.admitted).to_equal(false)  # oracle: any broken precondition refuses admission
    expect(res.bound.status).to_equal(AnalysisResultStatus.Unknown)  # oracle: the replacement bound is unknown
    expect(res.finding.unwrap().rule_code).to_equal("PERF-ANALYSIS-001")  # oracle: the refusal is reported as an analysis finding
val old = admit_library_cost_model_v1(old_version, "perf-model-v1")
expect(old.bound.rendered_expression).to_equal("unknown(unsupported_model_version_perf-model-v0)")  # oracle: the unknown term names the unsupported version
expect(old.finding.unwrap().message).to_contain("uses unsupported model_version 'perf-model-v0' (expected 'perf-model-v1')")  # oracle: the message states both versions
expect(old.finding.unwrap().stable_occurrence_id).to_equal("std.sort:PERF-ANALYSIS-001:model_version")  # oracle: occurrence ids are per library symbol
expect(old.finding.unwrap().tier).to_equal(PerfAnalysisTier.T2Compositional)  # oracle: admission is a compositional-tier concern
expect(old.bound.origin).to_equal(BoundOrigin.ImportedContract)  # oracle: the bound is still attributed to the library
```

</details>

#### refuses a supported model whose claimed bound has unknown terms

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Claim a bound that contains an unknown term
   - Expected: res.admitted is false
   - Expected: res.bound.rendered_expression equals `"n + unknown(data_dependent)")  # oracle: the known part is kept next to the ... (full value in folded executable source)`
   - Expected: res.bound.status equals `AnalysisResultStatus.Unknown)  # oracle: the bound is unknown`
   - Expected: res.bound.assumptions equals `["comparison_is_constant"])  # oracle: the claimed assumptions are kept`
   - Expected: res.finding.unwrap().stable_occurrence_id equals `"std.sort:PERF-ANALYSIS-001:incomplete_model")  # oracle: this refusal has it... (full value in folded executable source)`
   - Expected: res.finding.unwrap().message equals `"Library cost model for std.sort contains unresolved terms")  # oracle: the m... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012 REQ-019
step("Claim a bound that contains an unknown term")
var incomplete = ck_descriptor()
incomplete.claimed_work_bound = CostExprV1.Add([CostExprV1.Size("n", SizeMeasureKind.Length), CostExprV1.UnknownTerm("data_dependent")])
val res = admit_library_cost_model_v1(incomplete, "perf-model-v1")
expect(res.admitted).to_equal(false)  # oracle: a bound that is not fully known is not admitted
expect(res.bound.rendered_expression).to_equal("n + unknown(data_dependent)")  # oracle: the known part is kept next to the unknown part
expect(res.bound.status).to_equal(AnalysisResultStatus.Unknown)  # oracle: the bound is unknown
expect(res.bound.assumptions).to_equal(["comparison_is_constant"])  # oracle: the claimed assumptions are kept
expect(res.finding.unwrap().stable_occurrence_id).to_equal("std.sort:PERF-ANALYSIS-001:incomplete_model")  # oracle: this refusal has its own occurrence id
expect(res.finding.unwrap().message).to_equal("Library cost model for std.sort contains unresolved terms")  # oracle: the message names the symbol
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

- `REQ-019`
- `REQ-020`
- `REQ-012`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `77c9f3688f2a856a795f043842eb0adc8671557da40e112cbf35a1fca46c0e21`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `77c9f3688f2a856a795f043842eb0adc8671557da40e112cbf35a1fca46c0e21`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `77c9f3688f2a856a795f043842eb0adc8671557da40e112cbf35a1fca46c0e21`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **97/100**; effective score: **97/100**; blockers: **0**.

SSpec documentization score: 97/100
source: 01_unit/compiler/semantics/perf_cache_key_and_library_admission_spec.spl
mirror: doc/06_spec/01_unit/compiler/semantics/perf_cache_key_and_library_admission_spec.md (current)
findings: 1 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=85 coverage=100 maintainability=100
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
doc/06_spec/01_unit/compiler/semantics/perf_cache_key_and_library_admission_spec.md:1:1: warning SSDOC-EVD-003 [evidence] (-15): source captures are not rendered as manual evidence
  why: Retained evidence must be visible or linked from the professional manual.
  improve: Select a supported evidence display and regenerate.
<!-- sspec-maintain:scorecard:end -->
