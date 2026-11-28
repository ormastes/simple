# complexity_baseline_diff_unit_spec

> Unit specification of complexity baseline snapshots (`complexity_baseline_diff_v1.spl`):

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 19 | 19 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# complexity_baseline_diff_unit_spec

Unit specification of complexity baseline snapshots (`complexity_baseline_diff_v1.spl`):

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/semantics/complexity_baseline_diff_unit_spec.spl` |
| Updated | 2026-11-28 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Unit specification of complexity baseline snapshots (`complexity_baseline_diff_v1.spl`):
building an entry from a cost summary, SDN and JSON serialization, strict
parsing, and the differential classification that keeps a model or analyzer
upgrade from being reported as a source regression (scenario C16,
PERF-COST-002). Written for the owners of the performance gate in CI, who need
a baseline file that is malformed, forged or from another configuration to be
refused or classified honestly, never silently accepted.

## Operator workflow
Run `<seed> test test/01_unit/compiler/semantics/complexity_baseline_diff_unit_spec.spl`.
Each scenario starts from one valid snapshot, changes exactly one fact, and
observes the exact error code or delta kind, so a failure names the guard.

## Compatibility and limitations
Complements `resource_contract_and_baseline_spec.spl` (workflow story) and
`perf_static_compare_cli_spec.spl` (file and exit-code surface). The JSON entry
count guard at 16384 is not exercised through JSON: the smallest entry already
makes 16385 entries larger than the 1 MiB size limit that is checked first.

## Verification guidance and troubleshooting
Parser scenarios failing mean a malformed snapshot was accepted or a valid one
refused. Classification scenarios failing mean a change was attributed to the
wrong cause; the message text names the case.

## Scenarios

### baseline entry from a cost summary

#### takes the matching resource evidence, rendering the expression when no text was recorded

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Build entries from a summary with Work evidence for each rendering case
   - Expected: shown.bound_expression equals `n log n`
   - Expected: shown.max_degree equals `1)  # oracle: n times log n has degree one`
   - Expected: shown.log_power equals `1)  # oracle: n times log n carries one log factor`
   - Expected: shown.relation equals `BoundRelation.TightBound`
   - Expected: shown.status equals `AnalysisResultStatus.Partial`
   - Expected: shown.origin equals `BoundOrigin.ImportedContract`
   - Expected: shown.function_semantic_revision equals `sem-9`
   - Expected: shown.callee_summary_hashes equals `["d1"]`
   - Expected: shown.unresolved_terms equals `["u1"]`
   - Expected: shown.is_hot_path is true
   - Expected: rendered.bound_expression equals `"length(n) * log(length(n))")  # oracle: with no recorded text the expression... (full value in folded executable source)`
- Skip evidence for another resource and then fall back to an unknown entry
   - Expected: skipped.bound_expression equals `"w")  # oracle: the IoCalls row is skipped, the Work row is used`
   - Expected: absent.bound_expression equals `unknown`
   - Expected: absent.status equals `AnalysisResultStatus.Unknown)  # oracle: no evidence means unknown, not complete`
   - Expected: absent.max_degree equals `0)  # oracle: an absent bound is recorded as degree zero`
   - Expected: absent.relation equals `BoundRelation.UpperBound`


<details>
<summary>Executable SSpec</summary>

Runnable source: 25 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012
step("Build entries from a summary with Work evidence for each rendering case")
val shown = baseline_entry_from_summary_v1(bd_summary([bd_evidence(PerfResourceDimension.Work, "n log n")]), PerfResourceDimension.Work, true)
expect(shown.bound_expression).to_equal("n log n")
expect(shown.max_degree).to_equal(1)  # oracle: n times log n has degree one
expect(shown.log_power).to_equal(1)  # oracle: n times log n carries one log factor
expect(shown.relation).to_equal(BoundRelation.TightBound)
expect(shown.status).to_equal(AnalysisResultStatus.Partial)
expect(shown.origin).to_equal(BoundOrigin.ImportedContract)
expect(shown.function_semantic_revision).to_equal("sem-9")
expect(shown.callee_summary_hashes).to_equal(["d1"])
expect(shown.unresolved_terms).to_equal(["u1"])
expect(shown.is_hot_path).to_equal(true)
val rendered = baseline_entry_from_summary_v1(bd_summary([bd_evidence(PerfResourceDimension.Work, "")]), PerfResourceDimension.Work, false)
expect(rendered.bound_expression).to_equal("length(n) * log(length(n))")  # oracle: with no recorded text the expression is rendered
step("Skip evidence for another resource and then fall back to an unknown entry")
val skipped = baseline_entry_from_summary_v1(
    bd_summary([bd_evidence(PerfResourceDimension.IoCalls, "io"), bd_evidence(PerfResourceDimension.Work, "w")]),
    PerfResourceDimension.Work, false)
expect(skipped.bound_expression).to_equal("w")  # oracle: the IoCalls row is skipped, the Work row is used
val absent = baseline_entry_from_summary_v1(bd_summary([bd_evidence(PerfResourceDimension.IoCalls, "io")]), PerfResourceDimension.Work, false)
expect(absent.bound_expression).to_equal("unknown")
expect(absent.status).to_equal(AnalysisResultStatus.Unknown)  # oracle: no evidence means unknown, not complete
expect(absent.max_degree).to_equal(0)  # oracle: an absent bound is recorded as degree zero
expect(absent.relation).to_equal(BoundRelation.UpperBound)
```

</details>

### SDN baseline serialization

#### round-trips a snapshot, including escaped characters and an empty entry list

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Serialize a snapshot whose bound text needs every escape
   - Expected: parsed.entries[0].bound_expression equals `tricky.bound_expression)  # oracle: escapes survive the round trip`
- Serialize an escape at the very start and a plain text
   - Expected: parse_baseline_sdn_v1(serialize_baseline_sdn_v1(bd_snapshot([leading]))).unwrap().entries[0].bound_expression equals `"quoted" tail`
- Serialize no entries and every resource, relation, regime, status and origin spelling
   - Expected: parse_baseline_sdn_v1(serialize_baseline_sdn_v1(bd_snapshot([]))).unwrap().entries.len() equals `0)  # oracle: no entries in, none out`
   - Expected: parse_baseline_sdn_v1(serialize_baseline_sdn_v1(bd_snapshot([e]))).unwrap().entries[0].resource equals `resource)  # oracle: each of the nine resources has a name that parses back`
   - Expected: parse_baseline_sdn_v1(serialize_baseline_sdn_v1(bd_snapshot([e]))).unwrap().entries[0].relation equals `relation`
   - Expected: parse_baseline_sdn_v1(serialize_baseline_sdn_v1(bd_snapshot([e]))).unwrap().entries[0].regime equals `regime`
   - Expected: parse_baseline_sdn_v1(serialize_baseline_sdn_v1(bd_snapshot([e]))).unwrap().entries[0].status equals `status`
   - Expected: parse_baseline_sdn_v1(serialize_baseline_sdn_v1(bd_snapshot([e]))).unwrap().entries[0].origin equals `origin`


<details>
<summary>Executable SSpec</summary>

Runnable source: 36 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012
step("Serialize a snapshot whose bound text needs every escape")
var tricky = bd_entry("pkg.f")
tricky.bound_expression = "a\"b\\c\nd\re\tf"
val parsed = parse_baseline_sdn_v1(serialize_baseline_sdn_v1(bd_snapshot([tricky]))).unwrap()
expect(parsed.entries[0].bound_expression).to_equal(tricky.bound_expression)  # oracle: escapes survive the round trip
step("Serialize an escape at the very start and a plain text")
var leading = bd_entry("pkg.f")
leading.bound_expression = "\"quoted\" tail"
expect(parse_baseline_sdn_v1(serialize_baseline_sdn_v1(bd_snapshot([leading]))).unwrap().entries[0].bound_expression).to_equal("\"quoted\" tail")
expect(serialize_baseline_sdn_v1(bd_snapshot([bd_entry("pkg.f")]))).to_contain("bound_expression: \"O(n)\"")  # oracle: text without escapes is written verbatim
step("Serialize no entries and every resource, relation, regime, status and origin spelling")
expect(serialize_baseline_sdn_v1(bd_snapshot([]))).to_contain("entries: []")
expect(parse_baseline_sdn_v1(serialize_baseline_sdn_v1(bd_snapshot([]))).unwrap().entries.len()).to_equal(0)  # oracle: no entries in, none out
for resource in [PerfResourceDimension.Work, PerfResourceDimension.AllocCount, PerfResourceDimension.AllocBytesTotal,
        PerfResourceDimension.AuxPeakBytes, PerfResourceDimension.OutputBytes, PerfResourceDimension.IoCalls,
        PerfResourceDimension.IoBytes, PerfResourceDimension.LockOps, PerfResourceDimension.GpuTransferBytes]:
    var e = bd_entry("pkg.f")
    e.resource = resource
    expect(parse_baseline_sdn_v1(serialize_baseline_sdn_v1(bd_snapshot([e]))).unwrap().entries[0].resource).to_equal(resource)  # oracle: each of the nine resources has a name that parses back
for relation in [BoundRelation.UpperBound, BoundRelation.LowerBound, BoundRelation.Exact, BoundRelation.TightBound, BoundRelation.Estimate]:
    var e = bd_entry("pkg.f")
    e.relation = relation
    expect(parse_baseline_sdn_v1(serialize_baseline_sdn_v1(bd_snapshot([e]))).unwrap().entries[0].relation).to_equal(relation)
for regime in [BoundRegime.WorstCase, BoundRegime.Expected, BoundRegime.Amortized, BoundRegime.ExpectedAmortized]:
    var e = bd_entry("pkg.f")
    e.regime = regime
    expect(parse_baseline_sdn_v1(serialize_baseline_sdn_v1(bd_snapshot([e]))).unwrap().entries[0].regime).to_equal(regime)
for status in [AnalysisResultStatus.Complete, AnalysisResultStatus.Partial, AnalysisResultStatus.Unknown, AnalysisResultStatus.Cancelled]:
    var e = bd_entry("pkg.f")
    e.status = status
    expect(parse_baseline_sdn_v1(serialize_baseline_sdn_v1(bd_snapshot([e]))).unwrap().entries[0].status).to_equal(status)
for origin in [BoundOrigin.Inferred, BoundOrigin.ImportedContract, BoundOrigin.Measured, BoundOrigin.Heuristic]:
    var e = bd_entry("pkg.f")
    e.origin = origin
    expect(parse_baseline_sdn_v1(serialize_baseline_sdn_v1(bd_snapshot([e]))).unwrap().entries[0].origin).to_equal(origin)
```

</details>

#### refuses documents that are empty, oversized, malformed, duplicated or not a mapping

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Parse an empty, whitespace-only and oversized document
   - Expected: bd_sdn_error("") equals `perf-baseline-sdn-size-invalid`
   - Expected: bd_sdn_error("   \n") equals `"perf-baseline-sdn-size-invalid")  # oracle: whitespace carries no snapshot`
   - Expected: bd_sdn_error("#".repeat(1048577)) equals `"perf-baseline-sdn-size-invalid")  # oracle: one byte over the 1 MiB limit`
- Parse unterminated, duplicated-key and scalar documents
   - Expected: bd_sdn_error(bd_sdn() + "schema_version: 1\n") equals `"perf-baseline-sdn-duplicate-or-issue")  # oracle: a repeated key is an issue... (full value in folded executable source)`
   - Expected: bd_sdn_error("42") equals `perf-baseline-sdn-mapping-required`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012
step("Parse an empty, whitespace-only and oversized document")
expect(bd_sdn_error("")).to_equal("perf-baseline-sdn-size-invalid")
expect(bd_sdn_error("   \n")).to_equal("perf-baseline-sdn-size-invalid")  # oracle: whitespace carries no snapshot
expect(bd_sdn_error("#".repeat(1048577))).to_equal("perf-baseline-sdn-size-invalid")  # oracle: one byte over the 1 MiB limit
step("Parse unterminated, duplicated-key and scalar documents")
expect(bd_sdn_error("entries: [")).to_start_with("perf-baseline-sdn-invalid:")
expect(bd_sdn_error(bd_sdn() + "schema_version: 1\n")).to_equal("perf-baseline-sdn-duplicate-or-issue")  # oracle: a repeated key is an issue, never last-wins
expect(bd_sdn_error("42")).to_equal("perf-baseline-sdn-mapping-required")
```

</details>

#### refuses a root with the wrong field set, version, types or entry list

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Add a field, rename a field, and change the schema version and types
   - Expected: bd_sdn_error(bd_sdn() + "extra: 1\n") equals `perf-baseline-sdn-field-set-invalid`
   - Expected: bd_sdn_error(bd_sdn().replace("entries:", "rows:")) equals `perf-baseline-sdn-missing-field:entries`
   - Expected: bd_sdn_error(bd_sdn().replace("schema_version: 1", "schema_version: 2")) equals `perf-baseline-unsupported-schema:2`
   - Expected: bd_sdn_error(bd_sdn().replace("schema_version: 1", "schema_version: \"1\"")) equals `perf-baseline-sdn-int-required:schema_version`
   - Expected: bd_sdn_error(bd_sdn().replace("source_revision: \"rev-1\"", "source_revision: 5")) equals `perf-baseline-sdn-text-required:source_revision`
   - Expected: bd_sdn_error(bd_sdn().replace("analyzer_version: \"an-1\"", "analyzer_version: \"\"")) equals `"perf-baseline-sdn-empty-text:analyzer_version")  # oracle: a version may not... (full value in folded executable source)`
   - Expected: bd_sdn_error(bd_sdn().replace("model_version: \"model-1\"", "model_version: \" \"")) equals `perf-baseline-sdn-empty-text:model_version`
   - Expected: bd_sdn_error(bd_sdn().replace("source_revision: \"rev-1\"", "source_revision: \"\"")) equals `"accepted")  # oracle: an empty source revision is allowed`
   - Expected: bd_sdn_error(bd_sdn().replace("numeric_policy: \"checked\"", "numeric_policy: 3")) equals `perf-baseline-sdn-text-required:numeric_policy`
- Replace the entry list with a scalar and with 16385 placeholders
   - Expected: bd_sdn_error(bd_header() + "entries: 5\n") equals `perf-baseline-sdn-entries-must-be-array`
   - Expected: bd_sdn_error(bd_header() + "entries: [" + "1, ".repeat(16384) + "1]\n") equals `"perf-baseline-sdn-entries-limit-exceeded")  # oracle: 16384 commas plus one ... (full value in folded executable source)`
   - Expected: bd_sdn_error(bd_header() + "entries: [5]\n") equals `perf-baseline-sdn-mapping-required`


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012
step("Add a field, rename a field, and change the schema version and types")
expect(bd_sdn_error(bd_sdn() + "extra: 1\n")).to_equal("perf-baseline-sdn-field-set-invalid")
expect(bd_sdn_error(bd_sdn().replace("entries:", "rows:"))).to_equal("perf-baseline-sdn-missing-field:entries")
expect(bd_sdn_error(bd_sdn().replace("schema_version: 1", "schema_version: 2"))).to_equal("perf-baseline-unsupported-schema:2")
expect(bd_sdn_error(bd_sdn().replace("schema_version: 1", "schema_version: \"1\""))).to_equal("perf-baseline-sdn-int-required:schema_version")
expect(bd_sdn_error(bd_sdn().replace("source_revision: \"rev-1\"", "source_revision: 5"))).to_equal("perf-baseline-sdn-text-required:source_revision")
expect(bd_sdn_error(bd_sdn().replace("analyzer_version: \"an-1\"", "analyzer_version: \"\""))).to_equal("perf-baseline-sdn-empty-text:analyzer_version")  # oracle: a version may not be empty
expect(bd_sdn_error(bd_sdn().replace("model_version: \"model-1\"", "model_version: \" \""))).to_equal("perf-baseline-sdn-empty-text:model_version")
expect(bd_sdn_error(bd_sdn().replace("source_revision: \"rev-1\"", "source_revision: \"\""))).to_equal("accepted")  # oracle: an empty source revision is allowed
expect(bd_sdn_error(bd_sdn().replace("numeric_policy: \"checked\"", "numeric_policy: 3"))).to_equal("perf-baseline-sdn-text-required:numeric_policy")
step("Replace the entry list with a scalar and with 16385 placeholders")
expect(bd_sdn_error(bd_header() + "entries: 5\n")).to_equal("perf-baseline-sdn-entries-must-be-array")
expect(bd_sdn_error(bd_header() + "entries: [" + "1, ".repeat(16384) + "1]\n")).to_equal("perf-baseline-sdn-entries-limit-exceeded")  # oracle: 16384 commas plus one tail make 16385 entries
expect(bd_sdn_error(bd_header() + "entries: [5]\n")).to_equal("perf-baseline-sdn-mapping-required")
```

</details>

#### refuses an entry with the wrong field set, spellings, types or lists

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Drop, rename and retype entry fields
   - Expected: bd_sdn_error(sdn.replace("    log_power: 0\n", "")) equals `perf-baseline-sdn-field-set-invalid`
   - Expected: bd_sdn_error(sdn.replace("    log_power:", "    logpower:")) equals `perf-baseline-sdn-missing-field:log_power`
   - Expected: bd_sdn_error(sdn.replace("function_id: \"pkg.f\"", "function_id: \"\"")) equals `perf-baseline-sdn-empty-text:function_id`
   - Expected: bd_sdn_error(sdn.replace("function_id: \"pkg.f\"", "function_id: 7")) equals `perf-baseline-sdn-text-required:function_id`
   - Expected: bd_sdn_error(sdn.replace("resource: \"work\"", "resource: 7")) equals `perf-baseline-sdn-text-required:resource`
   - Expected: bd_sdn_error(sdn.replace("function_semantic_revision: \"sem-1\"", "function_semantic_revision: \"\"")) equals `"accepted")  # oracle: an empty semantic revision is allowed`
   - Expected: bd_sdn_error(sdn.replace("function_semantic_revision: \"sem-1\"", "function_semantic_revision: 1")) equals `perf-baseline-sdn-text-required:function_semantic_revision`
   - Expected: bd_sdn_error(sdn.replace("bound_expression: \"O(n)\"", "bound_expression: 1")) equals `perf-baseline-sdn-text-required:bound_expression`
   - Expected: bd_sdn_error(sdn.replace("max_degree: 1", "max_degree: \"1\"")) equals `perf-baseline-sdn-int-required:max_degree`
   - Expected: bd_sdn_error(sdn.replace("log_power: 0", "log_power: \"0\"")) equals `perf-baseline-sdn-int-required:log_power`
   - Expected: bd_sdn_error(sdn.replace("is_hot_path: false", "is_hot_path: 1")) equals `perf-baseline-sdn-bool-required:is_hot_path`
- Replace each enum column with an unknown spelling or a non-text value
   - Expected: bd_sdn_error(sdn.replace("resource: \"work\"", "resource: \"cpu\"")) equals `perf-baseline-invalid-resource:cpu`
   - Expected: bd_sdn_error(sdn.replace("relation: \"UpperBound\"", "relation: \"Upper\"")) equals `perf-baseline-invalid-relation:Upper`
   - Expected: bd_sdn_error(sdn.replace("relation: \"UpperBound\"", "relation: 1")) equals `perf-baseline-sdn-text-required:relation`
   - Expected: bd_sdn_error(sdn.replace("regime: \"WorstCase\"", "regime: \"Never\"")) equals `perf-baseline-invalid-regime:Never`
   - Expected: bd_sdn_error(sdn.replace("regime: \"WorstCase\"", "regime: 1")) equals `perf-baseline-sdn-text-required:regime`
   - Expected: bd_sdn_error(sdn.replace("status: \"Complete\"", "status: \"Done\"")) equals `perf-baseline-invalid-status:Done`
   - Expected: bd_sdn_error(sdn.replace("status: \"Complete\"", "status: 1")) equals `perf-baseline-sdn-text-required:status`
   - Expected: bd_sdn_error(sdn.replace("origin: \"Inferred\"", "origin: \"Guess\"")) equals `perf-baseline-invalid-origin:Guess`
   - Expected: bd_sdn_error(sdn.replace("origin: \"Inferred\"", "origin: 1")) equals `perf-baseline-sdn-text-required:origin`
- Replace each list with a scalar and with a list holding a number
   - Expected: bd_sdn_error(sdn.replace("callee_summary_hashes: [\"h1\", \"h2\"]", "callee_summary_hashes: 5")) equals `perf-baseline-sdn-list-required:callee_summary_hashes`
   - Expected: bd_sdn_error(sdn.replace("callee_summary_hashes: [\"h1\", \"h2\"]", "callee_summary_hashes: [5]")) equals `perf-baseline-sdn-list-element-must-be-text:callee_summary_hashes`
   - Expected: bd_sdn_error(sdn.replace("unresolved_terms: [\"x\"]", "unresolved_terms: 5")) equals `perf-baseline-sdn-list-required:unresolved_terms`


<details>
<summary>Executable SSpec</summary>

Runnable source: 28 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012
step("Drop, rename and retype entry fields")
val sdn = bd_sdn()
expect(bd_sdn_error(sdn.replace("    log_power: 0\n", ""))).to_equal("perf-baseline-sdn-field-set-invalid")
expect(bd_sdn_error(sdn.replace("    log_power:", "    logpower:"))).to_equal("perf-baseline-sdn-missing-field:log_power")
expect(bd_sdn_error(sdn.replace("function_id: \"pkg.f\"", "function_id: \"\""))).to_equal("perf-baseline-sdn-empty-text:function_id")
expect(bd_sdn_error(sdn.replace("function_id: \"pkg.f\"", "function_id: 7"))).to_equal("perf-baseline-sdn-text-required:function_id")
expect(bd_sdn_error(sdn.replace("resource: \"work\"", "resource: 7"))).to_equal("perf-baseline-sdn-text-required:resource")
expect(bd_sdn_error(sdn.replace("function_semantic_revision: \"sem-1\"", "function_semantic_revision: \"\""))).to_equal("accepted")  # oracle: an empty semantic revision is allowed
expect(bd_sdn_error(sdn.replace("function_semantic_revision: \"sem-1\"", "function_semantic_revision: 1"))).to_equal("perf-baseline-sdn-text-required:function_semantic_revision")
expect(bd_sdn_error(sdn.replace("bound_expression: \"O(n)\"", "bound_expression: 1"))).to_equal("perf-baseline-sdn-text-required:bound_expression")
expect(bd_sdn_error(sdn.replace("max_degree: 1", "max_degree: \"1\""))).to_equal("perf-baseline-sdn-int-required:max_degree")
expect(bd_sdn_error(sdn.replace("log_power: 0", "log_power: \"0\""))).to_equal("perf-baseline-sdn-int-required:log_power")
expect(bd_sdn_error(sdn.replace("is_hot_path: false", "is_hot_path: 1"))).to_equal("perf-baseline-sdn-bool-required:is_hot_path")
step("Replace each enum column with an unknown spelling or a non-text value")
expect(bd_sdn_error(sdn.replace("resource: \"work\"", "resource: \"cpu\""))).to_equal("perf-baseline-invalid-resource:cpu")
expect(bd_sdn_error(sdn.replace("relation: \"UpperBound\"", "relation: \"Upper\""))).to_equal("perf-baseline-invalid-relation:Upper")
expect(bd_sdn_error(sdn.replace("relation: \"UpperBound\"", "relation: 1"))).to_equal("perf-baseline-sdn-text-required:relation")
expect(bd_sdn_error(sdn.replace("regime: \"WorstCase\"", "regime: \"Never\""))).to_equal("perf-baseline-invalid-regime:Never")
expect(bd_sdn_error(sdn.replace("regime: \"WorstCase\"", "regime: 1"))).to_equal("perf-baseline-sdn-text-required:regime")
expect(bd_sdn_error(sdn.replace("status: \"Complete\"", "status: \"Done\""))).to_equal("perf-baseline-invalid-status:Done")
expect(bd_sdn_error(sdn.replace("status: \"Complete\"", "status: 1"))).to_equal("perf-baseline-sdn-text-required:status")
expect(bd_sdn_error(sdn.replace("origin: \"Inferred\"", "origin: \"Guess\""))).to_equal("perf-baseline-invalid-origin:Guess")
expect(bd_sdn_error(sdn.replace("origin: \"Inferred\"", "origin: 1"))).to_equal("perf-baseline-sdn-text-required:origin")
step("Replace each list with a scalar and with a list holding a number")
expect(bd_sdn_error(sdn.replace("callee_summary_hashes: [\"h1\", \"h2\"]", "callee_summary_hashes: 5"))).to_equal("perf-baseline-sdn-list-required:callee_summary_hashes")
expect(bd_sdn_error(sdn.replace("callee_summary_hashes: [\"h1\", \"h2\"]", "callee_summary_hashes: [5]"))).to_equal("perf-baseline-sdn-list-element-must-be-text:callee_summary_hashes")
expect(bd_sdn_error(sdn.replace("unresolved_terms: [\"x\"]", "unresolved_terms: 5"))).to_equal("perf-baseline-sdn-list-required:unresolved_terms")
```

</details>

### JSON baseline serialization

#### round-trips a snapshot and emits no whitespace between tokens

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Serialize and parse a snapshot with escapes, an empty list and no entries
   - Expected: parsed.entries.len() equals `2)  # oracle: two entries in, two entries out`
   - Expected: parsed.entries[0].bound_expression equals `tricky.bound_expression`
   - Expected: parsed.entries[0].callee_summary_hashes.len() equals `0)  # oracle: an empty list stays empty`
   - Expected: parsed.entries[0].is_hot_path is true
   - Expected: parsed.entries[1].callee_summary_hashes equals `["h1", "h2"]`
   - Expected: parsed.entries[1].is_hot_path is false
   - Expected: parse_baseline_json_v1(serialize_baseline_json_v1(bd_snapshot([]))).unwrap().entries.len() equals `0)  # oracle: no entries in, none out`


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012
step("Serialize and parse a snapshot with escapes, an empty list and no entries")
var tricky = bd_entry("pkg.f")
tricky.bound_expression = "a\"b\\c\nd"
tricky.callee_summary_hashes = []
tricky.is_hot_path = true
val parsed = parse_baseline_json_v1(serialize_baseline_json_v1(bd_snapshot([tricky, bd_entry("pkg.g")]))).unwrap()
expect(parsed.entries.len()).to_equal(2)  # oracle: two entries in, two entries out
expect(parsed.entries[0].bound_expression).to_equal(tricky.bound_expression)
expect(parsed.entries[0].callee_summary_hashes.len()).to_equal(0)  # oracle: an empty list stays empty
expect(parsed.entries[0].is_hot_path).to_equal(true)
expect(parsed.entries[1].callee_summary_hashes).to_equal(["h1", "h2"])
expect(parsed.entries[1].is_hot_path).to_equal(false)
expect(parse_baseline_json_v1(serialize_baseline_json_v1(bd_snapshot([]))).unwrap().entries.len()).to_equal(0)  # oracle: no entries in, none out
expect(bd_json()).to_contain("\"callee_summary_hashes\":[\"h1\",\"h2\"]")  # oracle: list separators carry no space
```

</details>

#### refuses documents that are empty, oversized, malformed or structurally wrong at the root

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Parse empty, oversized, invalid-token and wrongly opened documents
   - Expected: bd_json_error("") equals `perf-baseline-json-size-invalid`
   - Expected: bd_json_error(" ".repeat(1048578) + "{}") equals `perf-baseline-json-size-invalid`
   - Expected: bd_json_error("[1]") equals `perf-baseline-json-expected-LBRACE-got-LBRACKET`
   - Expected: bd_json_error("{}") equals `perf-baseline-json-empty-object`
   - Expected: bd_json_error("{") equals `"perf-baseline-json-unexpected-eof")  # oracle: the document ends right after... (full value in folded executable source)`
- Break the root key, separator and value structure
   - Expected: bd_json_error("{{1:2}}") equals `"perf-baseline-json-string-required")  # oracle: an object key must be a stri... (full value in folded executable source)`
   - Expected: bd_json_error("{\"schema_version\" 1}") equals `perf-baseline-json-expected-COLON-got-NUMBER`
   - Expected: bd_json_error("{\"schema_version\":") equals `perf-baseline-json-unexpected-eof`
   - Expected: bd_json_error(json.replace("\"schema_version\":1", "\"schema_version\":1,\"schema_version\":1")) equals `perf-baseline-json-duplicate-key:schema_version`
   - Expected: bd_json_error(json.replace("\"schema_version\":1", "\"bogus\":1")) equals `perf-baseline-json-unknown-key:bogus`
   - Expected: bd_json_error(json.replace("\"schema_version\":1", "\"schema_version\":\"1\"")) equals `perf-baseline-json-number-required`
   - Expected: bd_json_error(json.replace("\"schema_version\":1", "\"schema_version\":1.5")) equals `perf-baseline-json-int-invalid`
   - Expected: bd_json_error(json.replace("\"source_revision\":\"rev-1\"", "\"source_revision\":5")) equals `perf-baseline-json-string-required`
- Break the root terminator and trailing content
   - Expected: bd_json_error("{\"schema_version\":1") equals `perf-baseline-json-unterminated-root`
   - Expected: bd_json_error("{\"schema_version\":1 \"x\"") equals `perf-baseline-json-expected-comma-or-rbrace`
   - Expected: bd_json_error(json + "{}") equals `perf-baseline-json-trailing-tokens`
   - Expected: bd_json_error("{\"schema_version\":1}") equals `"perf-baseline-json-missing-required-fields")  # oracle: one of eight fields ... (full value in folded executable source)`
   - Expected: bd_json_error(json.replace("\"schema_version\":1", "\"schema_version\":3")) equals `perf-baseline-unsupported-schema:3`
   - Expected: bd_json_error(json.replace("\"analyzer_version\":\"an-1\"", "\"analyzer_version\":\" \"")) equals `perf-baseline-json-empty-version`
   - Expected: bd_json_error(json.replace("\"model_version\":\"model-1\"", "\"model_version\":\"\"")) equals `perf-baseline-json-empty-version`


<details>
<summary>Executable SSpec</summary>

Runnable source: 26 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012
step("Parse empty, oversized, invalid-token and wrongly opened documents")
expect(bd_json_error("")).to_equal("perf-baseline-json-size-invalid")
expect(bd_json_error(" ".repeat(1048578) + "{}")).to_equal("perf-baseline-json-size-invalid")
expect(bd_json_error("{@}")).to_start_with("perf-baseline-json-invalid-token:")
expect(bd_json_error("[1]")).to_equal("perf-baseline-json-expected-LBRACE-got-LBRACKET")
expect(bd_json_error("{}")).to_equal("perf-baseline-json-empty-object")
expect(bd_json_error("{")).to_equal("perf-baseline-json-unexpected-eof")  # oracle: the document ends right after the opening brace
step("Break the root key, separator and value structure")
val json = bd_json()
expect(bd_json_error("{{1:2}}")).to_equal("perf-baseline-json-string-required")  # oracle: an object key must be a string, a number is not
expect(bd_json_error("{\"schema_version\" 1}")).to_equal("perf-baseline-json-expected-COLON-got-NUMBER")
expect(bd_json_error("{\"schema_version\":")).to_equal("perf-baseline-json-unexpected-eof")
expect(bd_json_error(json.replace("\"schema_version\":1", "\"schema_version\":1,\"schema_version\":1"))).to_equal("perf-baseline-json-duplicate-key:schema_version")
expect(bd_json_error(json.replace("\"schema_version\":1", "\"bogus\":1"))).to_equal("perf-baseline-json-unknown-key:bogus")
expect(bd_json_error(json.replace("\"schema_version\":1", "\"schema_version\":\"1\""))).to_equal("perf-baseline-json-number-required")
expect(bd_json_error(json.replace("\"schema_version\":1", "\"schema_version\":1.5"))).to_equal("perf-baseline-json-int-invalid")
expect(bd_json_error(json.replace("\"source_revision\":\"rev-1\"", "\"source_revision\":5"))).to_equal("perf-baseline-json-string-required")
step("Break the root terminator and trailing content")
expect(bd_json_error("{\"schema_version\":1")).to_equal("perf-baseline-json-unterminated-root")
expect(bd_json_error("{\"schema_version\":1 \"x\"")).to_equal("perf-baseline-json-expected-comma-or-rbrace")
expect(bd_json_error(json + "{}")).to_equal("perf-baseline-json-trailing-tokens")
expect(bd_json_error("{\"schema_version\":1}")).to_equal("perf-baseline-json-missing-required-fields")  # oracle: one of eight fields present
expect(bd_json_error(json.replace("\"schema_version\":1", "\"schema_version\":3"))).to_equal("perf-baseline-unsupported-schema:3")
expect(bd_json_error(json.replace("\"analyzer_version\":\"an-1\"", "\"analyzer_version\":\" \""))).to_equal("perf-baseline-json-empty-version")
expect(bd_json_error(json.replace("\"model_version\":\"model-1\"", "\"model_version\":\"\""))).to_equal("perf-baseline-json-empty-version")
```

</details>

#### refuses an entry list or entry that is structurally wrong

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Break the entries list
   - Expected: bd_json_error(json.replace("\"entries\":[", "\"entries\":{")) equals `perf-baseline-json-expected-LBRACKET-got-LBRACE`
   - Expected: bd_json_error(json.replace("\"is_hot_path\":false}]}", "\"is_hot_path\":false}")) equals `perf-baseline-json-unterminated-entries`
   - Expected: bd_json_error(json.replace("\"is_hot_path\":false}]}", "\"is_hot_path\":false} 1]}")) equals `perf-baseline-json-expected-comma-or-rbracket`
- Break the entry object
   - Expected: bd_json_error(json.replace("\"entries\":[{", "\"entries\":[{}")) equals `perf-baseline-json-empty-entry`
   - Expected: bd_json_error(json.replace("\"entries\":[{\"function_id\"", "\"entries\":[{\"bogus\":1,\"function_id\"")) equals `perf-baseline-json-unknown-entry-key:bogus`
   - Expected: bd_json_error(json.replace("\"is_hot_path\":false}]}", "\"is_hot_path\":false")) equals `perf-baseline-json-unterminated-entry`
   - Expected: bd_json_error(json.replace("\"is_hot_path\":false}", "\"is_hot_path\":false 1}")) equals `perf-baseline-json-expected-comma-or-rbrace`
   - Expected: bd_json_error(json.replace("\"function_id\":\"pkg.f\",", "")) equals `"perf-baseline-json-entry-incomplete")  # oracle: twelve of the thirteen entr... (full value in folded executable source)`
   - Expected: bd_json_error(json.replace("\"function_id\":\"pkg.f\"", "\"function_id\":\" \"")) equals `perf-baseline-json-entry-incomplete`
   - Expected: bd_json_error(json.replace("\"entries\":[{\"function_id\":\"pkg.f\"", "\"entries\":[{\"function_id\":\"pkg.f\",\"function_id\":\"x\"")) equals `perf-baseline-json-duplicate-key:function_id`
- Retype entry fields
   - Expected: bd_json_error(json.replace("\"is_hot_path\":false", "\"is_hot_path\":1")) equals `perf-baseline-json-bool-required`
   - Expected: bd_json_error(json.replace("\"is_hot_path\":false", "\"is_hot_path\":")) equals `perf-baseline-json-bool-required`
   - Expected: bd_json_error(json.replace("\"max_degree\":1", "\"max_degree\":\"1\"")) equals `perf-baseline-json-number-required`
   - Expected: bd_json_error(json.replace("\"log_power\":0", "\"log_power\":\"0\"")) equals `perf-baseline-json-number-required`
   - Expected: bd_json_error(json.replace("\"function_id\":\"pkg.f\"", "\"function_id\":1")) equals `perf-baseline-json-string-required`
- Break the string arrays
   - Expected: bd_json_error(json.replace("[\"h1\",\"h2\"]", "5")) equals `perf-baseline-json-expected-LBRACKET-got-NUMBER`
   - Expected: bd_json_error(json.replace("[\"h1\",\"h2\"]", "[\"h1\"")) equals `"perf-baseline-json-expected-comma-or-rbracket")  # oracle: after h1 the next... (full value in folded executable source)`
   - Expected: bd_json_error(json.replace("[\"h1\",\"h2\"]", "[1]")) equals `perf-baseline-json-string-required`
   - Expected: bd_json_error(json.replace("[\"h1\",\"h2\"]", "[\"h1\" 5]")) equals `perf-baseline-json-expected-comma-or-rbracket`
   - Expected: bd_json_error("{\"entries\":[{\"callee_summary_hashes\":[\"a\"") equals `perf-baseline-json-unterminated-array`
- Use unknown enum spellings in an entry
   - Expected: bd_json_error(json.replace("\"resource\":\"work\"", "\"resource\":\"cpu\"")) equals `perf-baseline-invalid-resource:cpu`
   - Expected: bd_json_error(json.replace("\"relation\":\"UpperBound\"", "\"relation\":\"x\"")) equals `perf-baseline-invalid-relation:x`
   - Expected: bd_json_error(json.replace("\"regime\":\"WorstCase\"", "\"regime\":\"x\"")) equals `perf-baseline-invalid-regime:x`
   - Expected: bd_json_error(json.replace("\"status\":\"Complete\"", "\"status\":\"x\"")) equals `perf-baseline-invalid-status:x`
   - Expected: bd_json_error(json.replace("\"origin\":\"Inferred\"", "\"origin\":\"x\"")) equals `perf-baseline-invalid-origin:x`


<details>
<summary>Executable SSpec</summary>

Runnable source: 32 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012
step("Break the entries list")
val json = bd_json()
expect(bd_json_error(json.replace("\"entries\":[", "\"entries\":{"))).to_equal("perf-baseline-json-expected-LBRACKET-got-LBRACE")
expect(bd_json_error(json.replace("\"is_hot_path\":false}]}", "\"is_hot_path\":false}"))).to_equal("perf-baseline-json-unterminated-entries")
expect(bd_json_error(json.replace("\"is_hot_path\":false}]}", "\"is_hot_path\":false} 1]}"))).to_equal("perf-baseline-json-expected-comma-or-rbracket")
step("Break the entry object")
expect(bd_json_error(json.replace("\"entries\":[{", "\"entries\":[{}"))).to_equal("perf-baseline-json-empty-entry")
expect(bd_json_error(json.replace("\"entries\":[{\"function_id\"", "\"entries\":[{\"bogus\":1,\"function_id\""))).to_equal("perf-baseline-json-unknown-entry-key:bogus")
expect(bd_json_error(json.replace("\"is_hot_path\":false}]}", "\"is_hot_path\":false"))).to_equal("perf-baseline-json-unterminated-entry")
expect(bd_json_error(json.replace("\"is_hot_path\":false}", "\"is_hot_path\":false 1}"))).to_equal("perf-baseline-json-expected-comma-or-rbrace")
expect(bd_json_error(json.replace("\"function_id\":\"pkg.f\",", ""))).to_equal("perf-baseline-json-entry-incomplete")  # oracle: twelve of the thirteen entry keys
expect(bd_json_error(json.replace("\"function_id\":\"pkg.f\"", "\"function_id\":\" \""))).to_equal("perf-baseline-json-entry-incomplete")
expect(bd_json_error(json.replace("\"entries\":[{\"function_id\":\"pkg.f\"", "\"entries\":[{\"function_id\":\"pkg.f\",\"function_id\":\"x\""))).to_equal("perf-baseline-json-duplicate-key:function_id")
step("Retype entry fields")
expect(bd_json_error(json.replace("\"is_hot_path\":false", "\"is_hot_path\":1"))).to_equal("perf-baseline-json-bool-required")
expect(bd_json_error(json.replace("\"is_hot_path\":false", "\"is_hot_path\":"))).to_equal("perf-baseline-json-bool-required")
expect(bd_json_error(json.replace("\"max_degree\":1", "\"max_degree\":\"1\""))).to_equal("perf-baseline-json-number-required")
expect(bd_json_error(json.replace("\"log_power\":0", "\"log_power\":\"0\""))).to_equal("perf-baseline-json-number-required")
expect(bd_json_error(json.replace("\"function_id\":\"pkg.f\"", "\"function_id\":1"))).to_equal("perf-baseline-json-string-required")
step("Break the string arrays")
expect(bd_json_error(json.replace("[\"h1\",\"h2\"]", "5"))).to_equal("perf-baseline-json-expected-LBRACKET-got-NUMBER")
expect(bd_json_error(json.replace("[\"h1\",\"h2\"]", "[\"h1\""))).to_equal("perf-baseline-json-expected-comma-or-rbracket")  # oracle: after h1 the next token is the comma of the entry, so the array never closes properly
expect(bd_json_error(json.replace("[\"h1\",\"h2\"]", "[1]"))).to_equal("perf-baseline-json-string-required")
expect(bd_json_error(json.replace("[\"h1\",\"h2\"]", "[\"h1\" 5]"))).to_equal("perf-baseline-json-expected-comma-or-rbracket")
expect(bd_json_error("{\"entries\":[{\"callee_summary_hashes\":[\"a\"")).to_equal("perf-baseline-json-unterminated-array")
step("Use unknown enum spellings in an entry")
expect(bd_json_error(json.replace("\"resource\":\"work\"", "\"resource\":\"cpu\""))).to_equal("perf-baseline-invalid-resource:cpu")
expect(bd_json_error(json.replace("\"relation\":\"UpperBound\"", "\"relation\":\"x\""))).to_equal("perf-baseline-invalid-relation:x")
expect(bd_json_error(json.replace("\"regime\":\"WorstCase\"", "\"regime\":\"x\""))).to_equal("perf-baseline-invalid-regime:x")
expect(bd_json_error(json.replace("\"status\":\"Complete\"", "\"status\":\"x\""))).to_equal("perf-baseline-invalid-status:x")
expect(bd_json_error(json.replace("\"origin\":\"Inferred\"", "\"origin\":\"x\""))).to_equal("perf-baseline-invalid-origin:x")
```

</details>

### format detection

#### routes by path suffix or opening brace and defaults to SDN

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Parse JSON text, SDN text and a .json path hint over SDN text
   - Expected: parse_baseline_auto_v1(bd_json(), "snapshot.txt").is_ok() is true
   - Expected: parse_baseline_auto_v1(bd_sdn(), "snapshot.sdn").is_ok() is true
   - Expected: parse_baseline_auto_v1(bd_sdn(), "snapshot.json").is_err() is true
   - Expected: parse_baseline_auto_v1("  " + bd_json(), "x").is_ok() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012
step("Parse JSON text, SDN text and a .json path hint over SDN text")
expect(parse_baseline_auto_v1(bd_json(), "snapshot.txt").is_ok()).to_equal(true)  # oracle: text opening with a brace is JSON whatever the path says
expect(parse_baseline_auto_v1(bd_sdn(), "snapshot.sdn").is_ok()).to_equal(true)
expect(parse_baseline_auto_v1(bd_sdn(), "snapshot.json").is_err()).to_equal(true)  # oracle: a .json hint forces the JSON parser, which rejects SDN text
expect(parse_baseline_auto_v1("  " + bd_json(), "x").is_ok()).to_equal(true)  # oracle: leading whitespace is ignored when sniffing
```

</details>

### differential classification

#### classifies a change of configuration before anything else

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Change the numeric policy, then the target, with an otherwise identical snapshot
   - Expected: bd_kind(base, numeric) equals `ConfigChange`
   - Expected: bd_kind(base, target) equals `ConfigChange`
   - Expected: bd_kind(base, analyzer_too) equals `"ConfigChange")  # oracle: configuration wins over an analyzer change`
   - Expected: report.config_change_count equals `1)  # oracle: one function changed configuration`


<details>
<summary>Executable SSpec</summary>

Runnable source: 16 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012
step("Change the numeric policy, then the target, with an otherwise identical snapshot")
val base = bd_snapshot([bd_entry("pkg.f")])
var numeric = bd_snapshot([bd_entry("pkg.f")])
numeric.numeric_policy = "wrapping"
expect(bd_kind(base, numeric)).to_equal("ConfigChange")
var target = bd_snapshot([bd_entry("pkg.f")])
target.target_config = "arm64"
expect(bd_kind(base, target)).to_equal("ConfigChange")
var analyzer_too = bd_snapshot([bd_entry("pkg.f")])
analyzer_too.target_config = "arm64"
analyzer_too.analyzer_version = "an-2"
expect(bd_kind(base, analyzer_too)).to_equal("ConfigChange")  # oracle: configuration wins over an analyzer change
val report = compare_complexity_baselines_v1(base, numeric)
expect(report.config_change_count).to_equal(1)  # oracle: one function changed configuration
expect(report.deltas[0].message).to_contain("not directly comparable")
```

</details>

#### attributes an analyzer or model change to the model unless the source also changed

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Upgrade the analyzer, then the model, on unchanged function and callee revisions
   - Expected: quiet.deltas[0].kind equals `BaselineDeltaKindV1.ModelOrAnalyzerChange`
   - Expected: quiet.model_change_count equals `1)  # oracle: one function changed model`
   - Expected: quiet.warnings.len() equals `0)  # oracle: C16 forbids a PERF-COST-002 warning on a model upgrade`
   - Expected: bd_kind(base, model) equals `ModelOrAnalyzerChange`
- Upgrade the analyzer while the function revision changed, then while only a callee changed
   - Expected: compare_complexity_baselines_v1(base, bd_snapshot([moved])).deltas.len() equals `1)  # oracle: one function compared, one delta`
   - Expected: callee_delta.root_dependency_changed is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 27 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012
step("Upgrade the analyzer, then the model, on unchanged function and callee revisions")
val base = bd_snapshot([bd_entry("pkg.f")])
var analyzer = bd_snapshot([bd_entry("pkg.f")])
analyzer.analyzer_version = "an-2"
var model = bd_snapshot([bd_entry("pkg.f")])
model.model_version = "model-2"
val quiet = compare_complexity_baselines_v1(base, analyzer)
expect(quiet.deltas[0].kind).to_equal(BaselineDeltaKindV1.ModelOrAnalyzerChange)
expect(quiet.deltas[0].message).to_contain("unchanged function and callee revisions")
expect(quiet.model_change_count).to_equal(1)  # oracle: one function changed model
expect(quiet.warnings.len()).to_equal(0)  # oracle: C16 forbids a PERF-COST-002 warning on a model upgrade
expect(bd_kind(base, model)).to_equal("ModelOrAnalyzerChange")
step("Upgrade the analyzer while the function revision changed, then while only a callee changed")
var moved = bd_entry("pkg.f")
moved.function_semantic_revision = "sem-2"
expect(compare_complexity_baselines_v1(base, bd_snapshot([moved])).deltas.len()).to_equal(1)  # oracle: one function compared, one delta
var both = bd_snapshot([moved])
both.analyzer_version = "an-2"
expect(compare_complexity_baselines_v1(base, both).deltas[0].message).to_contain("rebaseline under matching model")
var callee = bd_entry("pkg.f")
callee.callee_summary_hashes = ["h1", "other"]
var callee_snapshot = bd_snapshot([callee])
callee_snapshot.model_version = "model-2"
val callee_delta = compare_complexity_baselines_v1(base, callee_snapshot).deltas[0]
expect(callee_delta.message).to_contain("rebaseline under matching model")  # oracle: a changed callee hash counts as a source change
expect(callee_delta.root_dependency_changed).to_equal(true)
```

</details>

#### reports coverage changes for status, regime, relation and unresolved terms

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Make the baseline or current status incomplete, change the regime, relation and unresolved terms
   - Expected: bd_kind(bd_snapshot([partial_base]), base) equals `"CoverageChange")  # oracle: the baseline was incomplete`
   - Expected: bd_kind(base, bd_snapshot([partial_base])) equals `"CoverageChange")  # oracle: the current analysis is incomplete`
   - Expected: bd_kind(base, bd_snapshot([regime])) equals `CoverageChange`
   - Expected: bd_kind(base, bd_snapshot([relation])) equals `"CoverageChange")  # oracle: same bound, different evidence relation`
   - Expected: bd_kind(base, bd_snapshot([terms])) equals `"CoverageChange")  # oracle: a different number of unresolved terms`
   - Expected: bd_kind(base, bd_snapshot([other_terms])) equals `"CoverageChange")  # oracle: same count, different term`


<details>
<summary>Executable SSpec</summary>

Runnable source: 19 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012
step("Make the baseline or current status incomplete, change the regime, relation and unresolved terms")
val base = bd_snapshot([bd_entry("pkg.f")])
var partial_base = bd_entry("pkg.f")
partial_base.status = AnalysisResultStatus.Partial
expect(bd_kind(bd_snapshot([partial_base]), base)).to_equal("CoverageChange")  # oracle: the baseline was incomplete
expect(bd_kind(base, bd_snapshot([partial_base]))).to_equal("CoverageChange")  # oracle: the current analysis is incomplete
var regime = bd_entry("pkg.f")
regime.regime = BoundRegime.Expected
expect(bd_kind(base, bd_snapshot([regime]))).to_equal("CoverageChange")
var relation = bd_entry("pkg.f")
relation.relation = BoundRelation.Exact
expect(bd_kind(base, bd_snapshot([relation]))).to_equal("CoverageChange")  # oracle: same bound, different evidence relation
var terms = bd_entry("pkg.f")
terms.unresolved_terms = ["x", "y"]
expect(bd_kind(base, bd_snapshot([terms]))).to_equal("CoverageChange")  # oracle: a different number of unresolved terms
var other_terms = bd_entry("pkg.f")
other_terms.unresolved_terms = ["z"]
expect(bd_kind(base, bd_snapshot([other_terms]))).to_equal("CoverageChange")  # oracle: same count, different term
```

</details>

#### reports a source regression only when source or callees changed and the bound grew

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Grow the degree after a source change
   - Expected: regression.deltas[0].kind equals `BaselineDeltaKindV1.SourceRegression`
   - Expected: regression.deltas[0].rule_code equals `PERF-COST-002`
   - Expected: regression.source_regression_count equals `1)  # oracle: exactly the one grown function regressed`
   - Expected: regression.warnings.len() equals `1)  # oracle: the one regression is the one warning`
- Grow only the log power after a callee change
   - Expected: bd_kind(base, bd_snapshot([logged])) equals `SourceRegression`
- Grow the bound with no revision change
   - Expected: representation.deltas[0].kind equals `BaselineDeltaKindV1.ModelOrAnalyzerChange)  # oracle: no source change means ... (full value in folded executable source)`
   - Expected: representation.deltas[0].root_dependency_changed is false
- Shrink the degree, then the log power
   - Expected: bd_kind(base, bd_snapshot([better])) equals `Improved`
   - Expected: bd_kind(bd_snapshot([base_logged]), base) equals `Improved`
   - Expected: compare_complexity_baselines_v1(bd_snapshot([base_logged]), base).improved_count equals `1)  # oracle: the single function lost its log factor`


<details>
<summary>Executable SSpec</summary>

Runnable source: 33 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012
step("Grow the degree after a source change")
val base = bd_snapshot([bd_entry("pkg.f")])
var grown = bd_entry("pkg.f")
grown.max_degree = 2
grown.bound_expression = "O(n^2)"
grown.function_semantic_revision = "sem-2"
val regression = compare_complexity_baselines_v1(base, bd_snapshot([grown]))
expect(regression.deltas[0].kind).to_equal(BaselineDeltaKindV1.SourceRegression)
expect(regression.deltas[0].rule_code).to_equal("PERF-COST-002")
expect(regression.source_regression_count).to_equal(1)  # oracle: exactly the one grown function regressed
expect(regression.warnings.len()).to_equal(1)  # oracle: the one regression is the one warning
expect(regression.deltas[0].message).to_contain("increased from O(n) to O(n^2)")
step("Grow only the log power after a callee change")
var logged = bd_entry("pkg.f")
logged.log_power = 1
logged.callee_summary_hashes = ["h1", "h3"]
expect(bd_kind(base, bd_snapshot([logged]))).to_equal("SourceRegression")
step("Grow the bound with no revision change")
var silent = bd_entry("pkg.f")
silent.max_degree = 2
val representation = compare_complexity_baselines_v1(base, bd_snapshot([silent]))
expect(representation.deltas[0].kind).to_equal(BaselineDeltaKindV1.ModelOrAnalyzerChange)  # oracle: no source change means the representation changed, not the code
expect(representation.deltas[0].message).to_contain("without function or callee revision change")
expect(representation.deltas[0].root_dependency_changed).to_equal(false)
step("Shrink the degree, then the log power")
var better = bd_entry("pkg.f")
better.max_degree = 0
expect(bd_kind(base, bd_snapshot([better]))).to_equal("Improved")
var base_logged = bd_entry("pkg.f")
base_logged.log_power = 1
expect(bd_kind(bd_snapshot([base_logged]), base)).to_equal("Improved")
expect(compare_complexity_baselines_v1(bd_snapshot([base_logged]), base).improved_count).to_equal(1)  # oracle: the single function lost its log factor
```

</details>

#### reports an unchanged entry and the hot-path flag of either side

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Compare identical snapshots, then flag one side hot
   - Expected: same.deltas[0].kind equals `BaselineDeltaKindV1.Unchanged`
   - Expected: same.unchanged_count equals `1)  # oracle: one function, unchanged`
   - Expected: same.deltas[0].is_hot_path is false
   - Expected: compare_complexity_baselines_v1(base, bd_snapshot([hot])).deltas[0].is_hot_path is true
   - Expected: compare_complexity_baselines_v1(bd_snapshot([hot]), base).deltas[0].is_hot_path is true
- Compare callee lists of different length and of different content
   - Expected: compare_complexity_baselines_v1(base, bd_snapshot([shorter])).deltas[0].root_dependency_changed is true
   - Expected: compare_complexity_baselines_v1(base, bd_snapshot([swapped])).deltas[0].root_dependency_changed is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 19 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012
step("Compare identical snapshots, then flag one side hot")
val base = bd_snapshot([bd_entry("pkg.f")])
val same = compare_complexity_baselines_v1(base, base)
expect(same.deltas[0].kind).to_equal(BaselineDeltaKindV1.Unchanged)
expect(same.unchanged_count).to_equal(1)  # oracle: one function, unchanged
expect(same.deltas[0].is_hot_path).to_equal(false)
expect(same.deltas[0].message).to_contain("unchanged at O(n)")
var hot = bd_entry("pkg.f")
hot.is_hot_path = true
expect(compare_complexity_baselines_v1(base, bd_snapshot([hot])).deltas[0].is_hot_path).to_equal(true)  # oracle: hot on either side makes the delta hot
expect(compare_complexity_baselines_v1(bd_snapshot([hot]), base).deltas[0].is_hot_path).to_equal(true)
step("Compare callee lists of different length and of different content")
var shorter = bd_entry("pkg.f")
shorter.callee_summary_hashes = ["h1"]
expect(compare_complexity_baselines_v1(base, bd_snapshot([shorter])).deltas[0].root_dependency_changed).to_equal(true)  # oracle: a missing callee hash is a dependency change
var swapped = bd_entry("pkg.f")
swapped.callee_summary_hashes = ["h2", "h1"]
expect(compare_complexity_baselines_v1(base, bd_snapshot([swapped])).deltas[0].root_dependency_changed).to_equal(true)  # oracle: order of callee hashes is part of identity
```

</details>

#### reports added and removed entries and matches on function and resource together

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Add a function, remove a function, and change only the resource of one
   - Expected: report.deltas.len() equals `3)  # oracle: one unchanged, one added, one removed`
   - Expected: report.unchanged_count equals `1)  # oracle: pkg.f is the only entry present on both sides`
   - Expected: report.coverage_change_count equals `2)  # oracle: the added and the removed entry`
   - Expected: report.deltas[1].previous_bound equals `absent`
   - Expected: report.deltas[2].current_bound equals `absent`
   - Expected: mismatched.coverage_change_count equals `2)  # oracle: the Work row vanished and an IoCalls row appeared`
   - Expected: mismatched.unchanged_count equals `0)  # oracle: no entry matches on both function and resource`


<details>
<summary>Executable SSpec</summary>

Runnable source: 17 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012
step("Add a function, remove a function, and change only the resource of one")
val base = bd_snapshot([bd_entry("pkg.f"), bd_entry("pkg.gone")])
val current = bd_snapshot([bd_entry("pkg.f"), bd_entry("pkg.new")])
val report = compare_complexity_baselines_v1(base, current)
expect(report.deltas.len()).to_equal(3)  # oracle: one unchanged, one added, one removed
expect(report.unchanged_count).to_equal(1)  # oracle: pkg.f is the only entry present on both sides
expect(report.coverage_change_count).to_equal(2)  # oracle: the added and the removed entry
expect(report.deltas[1].previous_bound).to_equal("absent")
expect(report.deltas[1].message).to_contain("New analyzed function")
expect(report.deltas[2].current_bound).to_equal("absent")
expect(report.deltas[2].message).to_contain("absent from current snapshot")
var io = bd_entry("pkg.f")
io.resource = PerfResourceDimension.IoCalls
val mismatched = compare_complexity_baselines_v1(bd_snapshot([bd_entry("pkg.f")]), bd_snapshot([io]))
expect(mismatched.coverage_change_count).to_equal(2)  # oracle: the Work row vanished and an IoCalls row appeared
expect(mismatched.unchanged_count).to_equal(0)  # oracle: no entry matches on both function and resource
```

</details>

### diff report formatting

#### formats an empty report in every format

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Format a report with no deltas


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012
step("Format a report with no deltas")
val empty = compare_complexity_baselines_v1(bd_snapshot([]), bd_snapshot([]))
expect(format_diff_report_sdn_v1(empty)).to_contain("deltas: []")
expect(format_diff_report_json_v1(empty)).to_contain("\"deltas\":[]")
expect(format_diff_report_text_v1(empty)).to_contain("Complexity Baseline Comparison (rev-1 -> rev-1)")
```

</details>

#### formats regression and plain deltas with and without a rule code

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Format a report holding one regression and one improvement
   - Expected: report.source_regression_count equals `1)  # oracle: pkg.f grew after a source change`
   - Expected: report.improved_count equals `1)  # oracle: pkg.g shrank`


<details>
<summary>Executable SSpec</summary>

Runnable source: 24 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012
step("Format a report holding one regression and one improvement")
var grown = bd_entry("pkg.f")
grown.max_degree = 2
grown.function_semantic_revision = "sem-2"
var better = bd_entry("pkg.g")
var base_g = bd_entry("pkg.g")
base_g.max_degree = 2
val base = bd_snapshot([bd_entry("pkg.f"), base_g])
val current = bd_snapshot([grown, better])
val report = compare_complexity_baselines_v1(base, current)
expect(report.source_regression_count).to_equal(1)  # oracle: pkg.f grew after a source change
expect(report.improved_count).to_equal(1)  # oracle: pkg.g shrank
val sdn = format_diff_report_sdn_v1(report)
expect(sdn).to_contain("rule_code: \"PERF-COST-002\"")
expect(sdn).to_contain("source_regression_count: 1")
expect(sdn).to_contain("category: \"improved\"")
val json = format_diff_report_json_v1(report)
expect(json).to_contain("\"rule_code\":\"PERF-COST-002\"")
expect(json).to_contain("\"category\":\"improved\"")
val text = format_diff_report_text_v1(report)
expect(text).to_contain("PERF-COST-002 [source_regression] pkg.f (work)")  # oracle: a rule code prefixes the category
expect(text).to_contain("[improved] pkg.g (work)")  # oracle: a delta without a rule code shows only the category
expect(text).to_contain("source_regression=1")
```

</details>

### truncated JSON baselines

#### reports unexpected end of input at every reader

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Cut the document after a key, a colon, an array opener, an entry opener and each value kind
   - Expected: bd_json_error(cut) equals `"perf-baseline-json-unexpected-eof")  # oracle: every cut leaves a reader wai... (full value in folded executable source)`
- Cut an entry after its first complete value
   - Expected: bd_json_error("{\"entries\":[{\"function_id\":\"a\"") equals `perf-baseline-json-unterminated-entry`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012
step("Cut the document after a key, a colon, an array opener, an entry opener and each value kind")
val cuts = ["{\"schema_version\"", "{\"source_revision\":", "{\"entries\":", "{\"entries\":[",
    "{\"entries\":[{", "{\"entries\":[{\"is_hot_path\":", "{\"entries\":[{\"callee_summary_hashes\":",
    "{\"entries\":[{\"callee_summary_hashes\":[", "{\"entries\":[{\"max_degree\":", "{\"entries\":[{\"function_id\""]
for cut in cuts:
    expect(bd_json_error(cut)).to_equal("perf-baseline-json-unexpected-eof")  # oracle: every cut leaves a reader waiting for a token that never comes
step("Cut an entry after its first complete value")
expect(bd_json_error("{\"entries\":[{\"function_id\":\"a\"")).to_equal("perf-baseline-json-unterminated-entry")
```

</details>

### SDN escapes at the end of text

#### keeps an escape that is the last character of a bound expression

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Round-trip a bound expression whose final character needs escaping
   - Expected: parsed.entries[0].bound_expression equals `"ends with "")  # oracle: nothing follows the final escape, so no trailing se... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012
step("Round-trip a bound expression whose final character needs escaping")
var tail = bd_entry("pkg.f")
tail.bound_expression = "ends with \""
val parsed = parse_baseline_sdn_v1(serialize_baseline_sdn_v1(bd_snapshot([tail]))).unwrap()
expect(parsed.entries[0].bound_expression).to_equal("ends with \"")  # oracle: nothing follows the final escape, so no trailing segment is appended
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 19 |
| Active scenarios | 19 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-012`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `b58b977032ee800c4cdab73769674ad98eec1390294feca6b8973038240f9816`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `b58b977032ee800c4cdab73769674ad98eec1390294feca6b8973038240f9816`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `b58b977032ee800c4cdab73769674ad98eec1390294feca6b8973038240f9816`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **98/100**; effective score: **98/100**; blockers: **0**.

SSpec documentization score: 98/100
source: 01_unit/compiler/semantics/complexity_baseline_diff_unit_spec.spl
mirror: doc/06_spec/01_unit/compiler/semantics/complexity_baseline_diff_unit_spec.md (current)
findings: 1 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=100 coverage=100 maintainability=80
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
doc/06_spec/01_unit/compiler/semantics/complexity_baseline_diff_unit_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
