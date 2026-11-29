# perf_analysis_rule_unit_spec

> Executable spec of the perf lint rule owner

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 22 | 22 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# perf_analysis_rule_unit_spec

Executable spec of the perf lint rule owner

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/lint/perf_analysis_rule_unit_spec.spl` |
| Updated | 2026-11-28 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Executable spec of the perf lint rule owner
`src/compiler/90.tools/lint/rules/perf_analysis_rule.spl`, for the maintainers
of the perf lint rule and of `lint --profile=perf*`. It pins how one call to
`collect_perf_profile_findings_v1` turns real source text into findings: the
parse-failure preflight, the `.collect().map(` materialization check, the map
idiom with its typed-HIR safety check, the repeated linear scan, the findings
kept from the HIR pipeline, extra finding providers and the per-file snapshot
store. It also pins the lint entry `run_admitted_perf_analysis_lints_v1`
(which profile and config admit the analysis, and the severity and evidence of
each emitted diagnostic), the `--explain` text and JSON, and the parser for
`git status --porcelain` used by `--changed`.
## Operator workflow
Run: <seed> run test/01_unit/compiler/lint/perf_analysis_rule_unit_spec.spl
Each scenario hands real Simple source text to the analysis, the same parse
and HIR lowering the linter runs. The `pa_*_src` helpers hold that source; a
comment above each helper gives the line numbers the scenarios check.
Scenarios that analyse source clear the per-file snapshot store first, and the
provider scenarios clear the provider list when they finish.
## Compatibility and limitations
The map idiom and the repeated-scan check read the file line by line. They do
not know about strings, so lines inside a docstring are scanned like code. The
text-shape scenario uses a docstring on purpose to reach shapes that do not
parse as code, and the HIR-site scenario uses a function docstring whose text
differs from the function's real loop; both describe current behaviour, not
desired behaviour. The HIR pipeline is called without contracts and without a
deep analyzer plugin, so it never reports PERF-CONTRACT findings and never
marks a coverage note as coming from a deep plugin. The snapshot store keeps
at most 64 files and is emptied when a 65th file arrives.
## Verification guidance and troubleshooting
A PERF-ANALYSIS-001 where a map idiom was expected means the fixture stopped
parsing. A PERF-STYLE-001 where PERF-FIX-001 was expected means a safety fact
from the HIR site check was dropped. A missing PERF-CONTRACT-002 diagnostic in
the admission scenarios means the provider was not registered or the explicit
rule level was not seen. A reused count above zero after the 65-file scenario
means the snapshot store no longer evicts. A changed `--explain` line count
means a rule's evidence or safe-fix list changed.

## Scenarios

### tier gating by perf profile

#### maps each perf profile to the deepest tier it runs

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Ask for the maximum tier of perf-fast, perf and perf-deep
   - Expected: max_tier_for_perf_profile_v1(PerfLintProfile.PerfFast).name() equals `T1`
   - Expected: max_tier_for_perf_profile_v1(PerfLintProfile.Perf).name() equals `T2`
   - Expected: max_tier_for_perf_profile_v1(PerfLintProfile.PerfDeep).name() equals `T3`


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-8-3
step("Ask for the maximum tier of perf-fast, perf and perf-deep")
expect(max_tier_for_perf_profile_v1(PerfLintProfile.PerfFast).name()).to_equal("T1")
expect(max_tier_for_perf_profile_v1(PerfLintProfile.Perf).name()).to_equal("T2")
expect(max_tier_for_perf_profile_v1(PerfLintProfile.PerfDeep).name()).to_equal("T3")
```

</details>

#### reports the repeated scan only from the perf profile up

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Analyse a records.contains(k) lookup inside a loop over keys under perf-fast
   - Expected: pa_codes(fast) does not contain `PERF-COST-001`
- Analyse the same source under perf
   - Expected: cost.? is true
   - Expected: pa_find(std_run, "PERF-ALG-001@pa_scan.spl#lookup/4").? is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-C03
step("Analyse a records.contains(k) lookup inside a loop over keys under perf-fast")
clear_perf_module_snapshots_v1()
val fast = collect_perf_profile_findings_v1("pa_scan.spl", pa_scan_src(), PerfLintProfile.PerfFast)
expect(pa_codes(fast).contains("PERF-COST-001")).to_equal(false)
step("Analyse the same source under perf")
clear_perf_module_snapshots_v1()
val std_run = collect_perf_profile_findings_v1("pa_scan.spl", pa_scan_src(), PerfLintProfile.Perf)
val cost = pa_find(std_run, "PERF-COST-001@pa_scan.spl#lookup/4")
expect(cost.?).to_equal(true)
expect(cost.unwrap().message).to_contain("length(keys) * length(records)")
expect(pa_find(std_run, "PERF-ALG-001@pa_scan.spl#lookup/4").?).to_equal(true)
```

</details>

### parse-failure preflight

#### returns one partial coverage note and nothing else when the source does not parse

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Analyse a function header with an unclosed parameter list
   - Expected: findings.len() equals `1)  # oracle: the preflight returns before any other check runs`
   - Expected: note.rule_code equals `PERF-ANALYSIS-001`
   - Expected: note.stable_occurrence_id equals `PERF-ANALYSIS-001@pa_broken.spl#module/0`
   - Expected: note.evidence.unwrap().rendered_expression equals `unknown(parse_failure)`
   - Expected: note.fix_candidates.len() equals `0)  # oracle: fixes are disabled on parse failure`


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-I05
step("Analyse a function header with an unclosed parameter list")
clear_perf_module_snapshots_v1()
val findings = collect_perf_profile_findings_v1("pa_broken.spl", "fn broken(:\n    1\n", PerfLintProfile.Perf)
expect(findings.len()).to_equal(1)  # oracle: the preflight returns before any other check runs
val note = findings[0]
expect(note.rule_code).to_equal("PERF-ANALYSIS-001")
expect(note.stable_occurrence_id).to_equal("PERF-ANALYSIS-001@pa_broken.spl#module/0")
expect(note.evidence.unwrap().rendered_expression).to_equal("unknown(parse_failure)")
expect(note.fix_candidates.len()).to_equal(0)  # oracle: fixes are disabled on parse failure
```

</details>

### line scanner shapes, materialization chains and module statements

#### accepts only the map shapes that have a fresh builder, a for-in header and one push

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Analyse a file whose module docstring lists rejected and accepted loop shapes
   - Expected: pa_idiom_ids_in(findings, "<module>") equals `[`
   - Expected: pa_codes(findings) does not contain `PERF-COST-001`
   - Expected: pa_codes(findings) does not contain `PERF-ANALYSIS-001`


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-6-1
step("Analyse a file whose module docstring lists rejected and accepted loop shapes")
clear_perf_module_snapshots_v1()
val findings = collect_perf_profile_findings_v1("pa_shapes.spl", pa_shapes_src(), PerfLintProfile.Perf)
expect(pa_idiom_ids_in(findings, "<module>")).to_equal([
    "PERF-FIX-001:<module>:31",
    "PERF-FIX-001:<module>:35"
])
expect(pa_codes(findings).contains("PERF-COST-001")).to_equal(false)
expect(pa_codes(findings).contains("PERF-ANALYSIS-001")).to_equal(false)
```

</details>

<details>
<summary>Advanced: offers a verified rewrite for a map loop that ends the file</summary>

#### offers a verified rewrite for a map loop that ends the file

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Read the finding for pa_tail, whose push is the last line without a newline
   - Expected: tail.? is true
   - Expected: tail.unwrap().fix_candidates[0].applicability == PerfFixApplicability.VerifiedSafe is true
   - Expected: tail.unwrap().fix_candidates[0].replacement_preview equals `var out: [i64] = items.iter().map(\\x: x).collect()`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-S01
step("Read the finding for pa_tail, whose push is the last line without a newline")
clear_perf_module_snapshots_v1()
val findings = collect_perf_profile_findings_v1("pa_shapes.spl", pa_shapes_src(), PerfLintProfile.Perf)
val tail = pa_find(findings, "PERF-STYLE-001:pa_tail:72")
expect(tail.?).to_equal(true)
expect(tail.unwrap().fix_candidates[0].applicability == PerfFixApplicability.VerifiedSafe).to_equal(true)
expect(tail.unwrap().fix_candidates[0].replacement_preview).to_equal("var out: [i64] = items.iter().map(\\x: x).collect()")
```

</details>


</details>

#### flags every .collect() that feeds another adapter, including docstring text

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Collect the PERF-ALLOC-001 findings of the shapes file
   - Expected: pa_alloc_lines(findings) equals `[60, 61, 69])  # oracle: the two docstring lines and line 69 of chain`
   - Expected: in_chain.evidence.unwrap().rendered_expression equals `1_intermediate_buffer`
   - Expected: in_chain.primary_span.col equals `14)  # oracle: `.collect()` starts at byte 13 of `    xs.iter().collect().map... (full value in folded executable source)`
   - Expected: pa_find(findings, "PERF-ALLOC-001@pa_shapes.spl#shown_method/61").? is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-5-2
step("Collect the PERF-ALLOC-001 findings of the shapes file")
clear_perf_module_snapshots_v1()
val findings = collect_perf_profile_findings_v1("pa_shapes.spl", pa_shapes_src(), PerfLintProfile.Perf)
expect(pa_alloc_lines(findings)).to_equal([60, 61, 69])  # oracle: the two docstring lines and line 69 of chain
val in_chain = pa_find(findings, "PERF-ALLOC-001@pa_shapes.spl#chain/69").unwrap()
expect(in_chain.evidence.unwrap().rendered_expression).to_equal("1_intermediate_buffer")
expect(in_chain.primary_span.col).to_equal(14)  # oracle: `.collect()` starts at byte 13 of `    xs.iter().collect().map(f)`
expect(pa_find(findings, "PERF-ALLOC-001@pa_shapes.spl#shown_method/61").?).to_equal(true)
```

</details>

#### analyses module statements as a synthesized main and skips extern functions

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Analyse the shapes file, which has top-level statements and one extern function
   - Expected: recomputed does not contain `pa_external`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-C07
step("Analyse the shapes file, which has top-level statements and one extern function")
clear_perf_module_snapshots_v1()
val _findings = collect_perf_profile_findings_v1("pa_shapes.spl", pa_shapes_src(), PerfLintProfile.Perf)
val recomputed = perf_last_module_recomputed_ids_v1()
expect(recomputed).to_contain("main")
expect(recomputed).to_contain("chain")
expect(recomputed.contains("pa_external")).to_equal(false)
```

</details>

### map idiom safety obligations from the typed-HIR site

<details>
<summary>Advanced: refuses the rewrite when the HIR loop iterates its own builder</summary>

#### refuses the rewrite when the HIR loop iterates its own builder

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Analyse alias_input, whose real loop is `for x in out:`
- Read the finding for the docstring copy, whose text iterates items


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-S03
step("Analyse alias_input, whose real loop is `for x in out:`")
clear_perf_module_snapshots_v1()
val findings = collect_perf_profile_findings_v1("pa_sites.spl", pa_sites_src(), PerfLintProfile.Perf)
expect(pa_find(findings, "PERF-FIX-001:alias_input:7").unwrap().message).to_contain("(S03)")
step("Read the finding for the docstring copy, whose text iterates items")
expect(pa_find(findings, "PERF-FIX-001:alias_input:3").unwrap().message).to_contain("(S03)")
```

</details>


</details>

#### refuses the rewrite when the HIR push argument reads the builder

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Analyse reads_builder, whose real loop pushes out.len()


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-S04
step("Analyse reads_builder, whose real loop pushes out.len()")
clear_perf_module_snapshots_v1()
val findings = collect_perf_profile_findings_v1("pa_sites.spl", pa_sites_src(), PerfLintProfile.Perf)
expect(pa_find(findings, "PERF-FIX-001:reads_builder:14").unwrap().message).to_contain("(S04)")
```

</details>

<details>
<summary>Advanced: treats the builder as not fresh when the HIR loop is no push or the builder starts non-empty</summary>

#### treats the builder as not fresh when the HIR loop is no push or the builder starts non-empty

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Analyse body_not_push, whose real loop calls print, and seeded_builder, whose builder starts as [0]
   - Expected: pa_find(findings, "PERF-FIX-001:body_not_push:29").? is false
   - Expected: pa_find(findings, "PERF-FIX-001:seeded_builder:40").? is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-S06
step("Analyse body_not_push, whose real loop calls print, and seeded_builder, whose builder starts as [0]")
clear_perf_module_snapshots_v1()
val findings = collect_perf_profile_findings_v1("pa_sites.spl", pa_sites_src(), PerfLintProfile.Perf)
expect(pa_find(findings, "PERF-FIX-001:body_not_push:25").unwrap().message).to_contain("builder is not a fresh local allocation (S06)")
expect(pa_find(findings, "PERF-FIX-001:seeded_builder:36").unwrap().message).to_contain("builder is not a fresh local allocation (S06)")
expect(pa_find(findings, "PERF-FIX-001:body_not_push:29").?).to_equal(false)
expect(pa_find(findings, "PERF-FIX-001:seeded_builder:40").?).to_equal(false)
```

</details>


</details>

### findings kept from the HIR pipeline

#### keeps the lazy-view allocation finding and drops the lazy-view cost finding

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Analyse views, which enumerates one lazy view twice, under perf-fast
   - Expected: pa_codes_for(findings, "views") does not contain `PERF-COST-001`


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-C11
step("Analyse views, which enumerates one lazy view twice, under perf-fast")
clear_perf_module_snapshots_v1()
val findings = collect_perf_profile_findings_v1("pa_pipeline.spl", pa_pipeline_src(), PerfLintProfile.PerfFast)
expect(pa_codes_for(findings, "views")).to_contain("PERF-ALLOC-001")
expect(pa_codes_for(findings, "views").contains("PERF-COST-001")).to_equal(false)
```

</details>

### per-file snapshot store

#### empties the store when a 65th file is analysed

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Analyse pa_cache_0.spl to pa_cache_64.spl once each under perf
- Analyse the last file again
   - Expected: perf_last_module_reused_ids_v1().len() equals `1)  # oracle: pa_cache_64 was stored after the store was emptied`
- Analyse the first file again
   - Expected: perf_last_module_reused_ids_v1().len() equals `0)  # oracle: pa_cache_0 was dropped when the 65th file arrived`


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-12-2
step("Analyse pa_cache_0.spl to pa_cache_64.spl once each under perf")
clear_perf_module_snapshots_v1()
var i = 0
while i < 65:
    val _f = collect_perf_profile_findings_v1("pa_cache_" + i.to_text() + ".spl", pa_tiny_src(), PerfLintProfile.Perf)
    i = i + 1
step("Analyse the last file again")
val _last = collect_perf_profile_findings_v1("pa_cache_64.spl", pa_tiny_src(), PerfLintProfile.Perf)
expect(perf_last_module_reused_ids_v1().len()).to_equal(1)  # oracle: pa_cache_64 was stored after the store was emptied
step("Analyse the first file again")
val _first = collect_perf_profile_findings_v1("pa_cache_0.spl", pa_tiny_src(), PerfLintProfile.Perf)
expect(perf_last_module_reused_ids_v1().len()).to_equal(0)  # oracle: pa_cache_0 was dropped when the 65th file arrived
```

</details>

### registered finding providers

#### adds provider findings up to the profile's tier

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Register a provider and analyse a small file under perf
- Analyse it again under perf-deep, then remove the provider
   - Expected: std_run does not contain `PERF-COST-002`
   - Expected: after does not contain `PERF-COST-002`


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-8-1
step("Register a provider and analyse a small file under perf")
clear_perf_module_snapshots_v1()
register_perf_finding_provider_v1(pa_provider)
val std_run = pa_codes(collect_perf_profile_findings_v1("pa_prov.spl", pa_tiny_src(), PerfLintProfile.Perf))
step("Analyse it again under perf-deep, then remove the provider")
val deep_run = pa_codes(collect_perf_profile_findings_v1("pa_prov.spl", pa_tiny_src(), PerfLintProfile.PerfDeep))
clear_perf_finding_providers_v1()
expect(std_run).to_contain("PERF-CONTRACT-002")
expect(std_run).to_contain("COLL001")
expect(std_run.contains("PERF-COST-002")).to_equal(false)
expect(deep_run).to_contain("PERF-COST-002")
val after = pa_codes(collect_perf_profile_findings_v1("pa_prov.spl", pa_tiny_src(), PerfLintProfile.PerfDeep))
expect(after.contains("PERF-COST-002")).to_equal(false)
```

</details>

### admission of the perf analysis by profile and config

#### runs nothing for a config with no perf profile and no perf rule level

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Lint the repeated-scan source with a default config
   - Expected: results.len() equals `0)  # oracle: no profile and no explicit perf level selects no analysis`


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-I10
step("Lint the repeated-scan source with a default config")
clear_perf_module_snapshots_v1()
val results = run_admitted_perf_analysis_lints_v1(LintConfig.new(), "pa_scan.spl", pa_scan_src())
expect(results.len()).to_equal(0)  # oracle: no profile and no explicit perf level selects no analysis
```

</details>

#### runs the perf profile when a perf rule level is set explicitly

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Set perf_repeated_scan_cost to warn on a default config and lint the scan source


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-11-3
step("Set perf_repeated_scan_cost to warn on a default config and lint the scan source")
clear_perf_module_snapshots_v1()
var config = LintConfig.new()
config.set_level("perf_repeated_scan_cost", LintLevel.Warn)
val codes = pa_result_codes(run_admitted_perf_analysis_lints_v1(config, "pa_scan.spl", pa_scan_src()))
expect(codes).to_contain("PERF-COST-001")
```

</details>

#### runs nothing when every perf rule is switched off

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Set all nine perf rules to allow and lint the scan source
   - Expected: results.len() equals `0)  # oracle: no perf rule is admitted, so the analysis is skipped`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-11-3
step("Set all nine perf rules to allow and lint the scan source")
clear_perf_module_snapshots_v1()
var config = LintConfig.new()
for name in lint_perf_rule_names():
    config.set_level(name, LintLevel.Allow)
val results = run_admitted_perf_analysis_lints_v1(config, "pa_scan.spl", pa_scan_src())
expect(results.len()).to_equal(0)  # oracle: no perf rule is admitted, so the analysis is skipped
```

</details>

#### ignores files that are not Simple source

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Lint the scan source under the perf profile with a .txt path
   - Expected: results.len() equals `0)  # oracle: only paths ending in .spl are analysed`


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-11-3
step("Lint the scan source under the perf profile with a .txt path")
var config = LintConfig.new()
lint_apply_perf_profile(config, PerfLintProfile.Perf)
val results = run_admitted_perf_analysis_lints_v1(config, "pa_notes.txt", pa_scan_src())
expect(results.len()).to_equal(0)  # oracle: only paths ending in .spl are analysed
```

</details>

### severity and evidence of emitted diagnostics

#### takes a contract finding's level from the config and marks it typed-proven

- Register the provider, set perf_resource_contract_unproved to deny and lint a small file
   - Artifact capture: after_step
   - Evidence: artifact verified by 6 expected checks
   - Expected: contract.lint.level == LintLevel.Deny is true
   - Expected: contract.lint.evidence_tier == LintEvidenceTier.TypedProven is true
   - Expected: contract.lint.evidence equals `["tier=T1"]`
   - Expected: contract.lint.fix_hint.? is false
   - Expected: contract.line equals `1)  # oracle: a provider span on line 0 is printed on line 1`
   - Expected: contract.column equals `0)  # oracle: a provider span column 0 stays 0`
- Read the diagnostics whose codes map to no perf rule
   - Expected: unknown.lint.level == LintLevel.Warn is true
   - Expected: unknown.lint.evidence_tier == LintEvidenceTier.ParsedStructural is true
   - Expected: unknown.column equals `3)  # oracle: pa_provider gives PERF-EXT-001 column 3`
   - Expected: pa_result_for(results, "COLL001").? is true
   - Expected: pa_result_for(results, "PERF-COST-002").? is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 22 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-9-2
step("Register the provider, set perf_resource_contract_unproved to deny and lint a small file")
clear_perf_module_snapshots_v1()
register_perf_finding_provider_v1(pa_provider)
var config = LintConfig.new()
config.set_level("perf_resource_contract_unproved", LintLevel.Deny)
val results = run_admitted_perf_analysis_lints_v1(config, "pa_admit.spl", pa_tiny_src())
clear_perf_finding_providers_v1()
val contract = pa_result_for(results, "PERF-CONTRACT-002").unwrap()
expect(contract.lint.level == LintLevel.Deny).to_equal(true)
expect(contract.lint.evidence_tier == LintEvidenceTier.TypedProven).to_equal(true)
expect(contract.lint.evidence).to_equal(["tier=T1"])
expect(contract.lint.fix_hint.?).to_equal(false)
expect(contract.line).to_equal(1)  # oracle: a provider span on line 0 is printed on line 1
expect(contract.column).to_equal(0)  # oracle: a provider span column 0 stays 0
step("Read the diagnostics whose codes map to no perf rule")
val unknown = pa_result_for(results, "PERF-EXT-001").unwrap()
expect(unknown.lint.level == LintLevel.Warn).to_equal(true)
expect(unknown.lint.evidence_tier == LintEvidenceTier.ParsedStructural).to_equal(true)
expect(unknown.column).to_equal(3)  # oracle: pa_provider gives PERF-EXT-001 column 3
expect(pa_result_for(results, "COLL001").?).to_equal(true)
expect(pa_result_for(results, "PERF-COST-002").?).to_equal(false)
```

</details>

#### drops a provider finding whose own perf rule is switched off

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Register the provider, allow perf_resource_contract_unproved, warn on perf_repeated_scan_cost and lint
   - Expected: codes does not contain `PERF-CONTRACT-002`


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-9-2
step("Register the provider, allow perf_resource_contract_unproved, warn on perf_repeated_scan_cost and lint")
clear_perf_module_snapshots_v1()
register_perf_finding_provider_v1(pa_provider)
var config = LintConfig.new()
config.set_level("perf_resource_contract_unproved", LintLevel.Allow)
config.set_level("perf_repeated_scan_cost", LintLevel.Warn)
val codes = pa_result_codes(run_admitted_perf_analysis_lints_v1(config, "pa_admit.spl", pa_tiny_src()))
clear_perf_finding_providers_v1()
expect(codes.contains("PERF-CONTRACT-002")).to_equal(false)
expect(codes).to_contain("PERF-EXT-001")
```

</details>

### --explain text and JSON

#### finds a rule by its config name or by a lower-case code with spaces

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Look up perf_repeated_scan_cost, then ' perf-alloc-001 ', then an unknown code
   - Expected: perf_rule_explanation_v1("perf_repeated_scan_cost").unwrap().rule_code equals `PERF-COST-001`
   - Expected: perf_rule_explanation_v1(" perf-alloc-001 ").unwrap().config_name equals `perf_avoidable_materialization`
   - Expected: perf_rule_explanation_v1("PERF-NOPE-001").? is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-11-3
step("Look up perf_repeated_scan_cost, then ' perf-alloc-001 ', then an unknown code")
expect(perf_rule_explanation_v1("perf_repeated_scan_cost").unwrap().rule_code).to_equal("PERF-COST-001")
expect(perf_rule_explanation_v1(" perf-alloc-001 ").unwrap().config_name).to_equal("perf_avoidable_materialization")
expect(perf_rule_explanation_v1("PERF-NOPE-001").?).to_equal(false)
```

</details>

#### renders the explanation as text lines and as one JSON object

- Format the PERF-COST-001 explanation as text and as JSON
   - Text capture: after_step
   - Evidence: text output verified by 2 expected checks
   - Expected: lines.len() equals `10)  # oracle: 6 header lines, 2 evidence items, the safe-fix header and 1 co... (full value in folded executable source)`
   - Expected: lines[1] equals `Analysis Tier: T2 (LintCostTier: High)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-11-3
step("Format the PERF-COST-001 explanation as text and as JSON")
val exp = perf_rule_explanation_v1("PERF-COST-001").unwrap()
val lines = format_perf_rule_explanation_text_v1(exp).split("\n")
expect(lines.len()).to_equal(10)  # oracle: 6 header lines, 2 evidence items, the safe-fix header and 1 condition
expect(lines[1]).to_equal("Analysis Tier: T2 (LintCostTier: High)")
val json = format_perf_rule_explanation_json_v1(exp)
expect(json).to_contain("\"name\":\"perf_repeated_scan_cost\"")
expect(json).to_contain("\"tier\":\"T2\"")
```

</details>

### git porcelain parsing for --changed

#### keeps changed .spl paths once, sorted, and skips deleted entries

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Parse porcelain output with CRLF, deletions, quoting, backslashes and a repeat
   - Expected: parse_git_status_changed_spl_files_v1(porcelain) equals `[`


<details>
<summary>Executable SSpec</summary>

Runnable source: 20 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-11-3
step("Parse porcelain output with CRLF, deletions, quoting, backslashes and a repeat")
val porcelain = [
    " M src/a.spl\r",
    "D  src/gone.spl",
    "DD src/both_gone.spl",
    " D src/wt_gone.spl",
    "?? \"src/with space.spl\"",
    "?? \"src/open_quote.spl",
    "?? \"",
    " M src\\win\\c.spl",
    " M src/a.spl",
    "ab"
].join("\n")
expect(parse_git_status_changed_spl_files_v1(porcelain)).to_equal([
    "\"src/open_quote.spl",
    "src/a.spl",
    "src/win/c.spl",
    "src/with space.spl"
])
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 22 |
| Active scenarios | 22 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-PA-8-3`
- `REQ-PA-C03`
- `REQ-PA-I05`
- `REQ-PA-6-1`
- `REQ-PA-S01`
- `REQ-PA-5-2`
- `REQ-PA-C07`
- `REQ-PA-S03`
- `REQ-PA-S04`
- `REQ-PA-S06`
- `REQ-PA-C11`
- `REQ-PA-12-2`
- `REQ-PA-8-1`
- `REQ-PA-I10`
- `REQ-PA-11-3`
- `REQ-PA-9-2`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `f3d6d52b19f9ce429d2cfdba48450ac74944b120cbb34ec151897c76470e4489`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `f3d6d52b19f9ce429d2cfdba48450ac74944b120cbb34ec151897c76470e4489`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `f3d6d52b19f9ce429d2cfdba48450ac74944b120cbb34ec151897c76470e4489`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **98/100**; effective score: **98/100**; blockers: **0**.

SSpec documentization score: 98/100
source: 01_unit/compiler/lint/perf_analysis_rule_unit_spec.spl
mirror: doc/06_spec/01_unit/compiler/lint/perf_analysis_rule_unit_spec.md (current)
findings: 1 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=100 coverage=100 maintainability=80
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
doc/06_spec/01_unit/compiler/lint/perf_analysis_rule_unit_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
