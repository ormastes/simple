# perf_analysis_rule_unit_spec

> Executable spec of the perf lint rule owner

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 34 | 34 | 0 | 0 |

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
| Updated | 2026-11-30 |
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
`git status --porcelain` used by `--changed`. It also pins that docstrings and
`#` comments are never read as code, and the per-function identity text that
decides when a stored summary is reused.
## Operator workflow
Run: <seed> run test/01_unit/compiler/lint/perf_analysis_rule_unit_spec.spl
Each scenario hands real Simple source text to the analysis, the same parse
and HIR lowering the linter runs. The `pa_*_src` helpers hold that source;
each one parses as Simple, and a comment above each helper gives the line
numbers the scenarios check. A few fixture lines parse but would not type
check, such as `out.push(xout + outer + out)`; the analysis only needs a parse.
Scenarios that analyse source clear the per-file snapshot store first, and the
provider scenarios clear the provider list when they finish.
## Compatibility and limitations
The text checks read the lines returned by `perf_scan_code_lines_v1`, where
docstring lines and whole-line comments are empty. The typed-HIR site check
finds a builder and loop pair by the builder and loop-variable names and the
line of the `for`, so a second loop on a shadowed builder of the same name is
judged on its own; one inside an `if` arm is not visited and is refused as an
unknown effect. The HIR pipeline gets the contracts parsed from `@cost(...)`
lines; the lint entry passes no deep analyzer plugin, and the deep-plugin
scenario passes one through `collect_perf_profile_findings_with_hook_v1`.
The snapshot store keeps at most 64 files and is emptied when a 65th
file arrives.
## Verification guidance and troubleshooting
A PERF-ANALYSIS-001 where a map idiom was expected means the fixture stopped
parsing. Any finding from `pa_prose_src` means docstring or comment text is
being scanned as code again. A PERF-STYLE-001 where PERF-FIX-001 was expected
means a safety fact from the HIR site check was dropped. A missing PERF-CONTRACT-002 diagnostic in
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
   - Expected: pa_cost_ids(std_run) equals `["lookup:PERF-COST-001"])  # oracle: the typed-HIR finding replaces the line-... (full value in folded executable source)`
   - Expected: pa_find(std_run, "PERF-ALG-001@pa_scan.spl#lookup/4").? is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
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
val cost = pa_find(std_run, "lookup:PERF-COST-001")
expect(cost.?).to_equal(true)
expect(cost.unwrap().message).to_contain("O(keys.length*records.length)")
expect(pa_cost_ids(std_run)).to_equal(["lookup:PERF-COST-001"])  # oracle: the typed-HIR finding replaces the line-scan one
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

### docstrings and comments are not code

<details>
<summary>Advanced: reports nothing for loop shapes written in docstrings and comments, and reports them as code</summary>

#### reports nothing for loop shapes written in docstrings and comments, and reports them as code

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Analyse a file that has the map loop, the repeated lookup and the chain only in docstrings and comments
   - Expected: pa_codes(prose) equals `[]`
- Analyse the same three shapes written as code
   - Expected: pa_idiom_ids_in(code, "as_code") equals `["PERF-STYLE-001:as_code:2"]`
   - Expected: pa_find(code, "as_code:PERF-COST-001").? is true
   - Expected: pa_find(code, "PERF-ALG-001@pa_code.spl#as_code/6").? is true
   - Expected: pa_alloc_lines(code) equals `[8])  # oracle: line 8 of pa_code_src holds the chain`


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-6-1
step("Analyse a file that has the map loop, the repeated lookup and the chain only in docstrings and comments")
clear_perf_module_snapshots_v1()
val prose = collect_perf_profile_findings_v1("pa_prose.spl", pa_prose_src(), PerfLintProfile.Perf)
expect(pa_codes(prose)).to_equal([])
step("Analyse the same three shapes written as code")
clear_perf_module_snapshots_v1()
val code = collect_perf_profile_findings_v1("pa_code.spl", pa_code_src(), PerfLintProfile.Perf)
expect(pa_idiom_ids_in(code, "as_code")).to_equal(["PERF-STYLE-001:as_code:2"])
expect(pa_find(code, "as_code:PERF-COST-001").?).to_equal(true)
expect(pa_find(code, "PERF-ALG-001@pa_code.spl#as_code/6").?).to_equal(true)
expect(pa_alloc_lines(code)).to_equal([8])  # oracle: line 8 of pa_code_src holds the chain
```

</details>


</details>

#### keeps one entry per source line and empties only docstring and comment lines

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Split the prose file into scan lines
   - Expected: lines.len() equals `pa_prose_src().split("\n").len()`
   - Expected: pa_kept_line_numbers(lines) equals `[12, 25])  # oracle: the function header and the `items` body line`
   - Expected: lines[24] equals `    items`
- Split the code file, which has no docstring and no comment
   - Expected: perf_scan_code_lines_v1(pa_code_src()) equals `pa_code_src().split("\n")`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-6-1
step("Split the prose file into scan lines")
val lines = perf_scan_code_lines_v1(pa_prose_src())
expect(lines.len()).to_equal(pa_prose_src().split("\n").len())
expect(pa_kept_line_numbers(lines)).to_equal([12, 25])  # oracle: the function header and the `items` body line
expect(lines[24]).to_equal("    items")
step("Split the code file, which has no docstring and no comment")
expect(perf_scan_code_lines_v1(pa_code_src())).to_equal(pa_code_src().split("\n"))
```

</details>

#### blanks code-like text before a closing triple quote and names a function declared without parentheses

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Split a file whose docstring closes on a line that also holds a chain
   - Expected: pa_kept_line_numbers(perf_scan_code_lines_v1(pa_close_src())) equals `[4, 5, 6])  # oracle: only the code of pa_np`
- Analyse it and read the allocation findings
   - Expected: pa_alloc_lines(findings) equals `[6])  # oracle: the docstring chain on line 2 is not reported`
   - Expected: pa_find(findings, "PERF-ALLOC-001@pa_close.spl#pa_np/6").? is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-6-1
step("Split a file whose docstring closes on a line that also holds a chain")
expect(pa_kept_line_numbers(perf_scan_code_lines_v1(pa_close_src()))).to_equal([4, 5, 6])  # oracle: only the code of pa_np
step("Analyse it and read the allocation findings")
clear_perf_module_snapshots_v1()
val findings = collect_perf_profile_findings_v1("pa_close.spl", pa_close_src(), PerfLintProfile.Perf)
expect(pa_alloc_lines(findings)).to_equal([6])  # oracle: the docstring chain on line 2 is not reported
expect(pa_find(findings, "PERF-ALLOC-001@pa_close.spl#pa_np/6").?).to_equal(true)
```

</details>

### function identity text for summary reuse

#### uses the function's own trimmed slice, or the whole file for the module-level function

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Take the identity of a span that covers one padded function line
   - Expected: perf_function_identity_text_v1(content, Span.new(6, 28, 2, 1)) equals `fn a() -> i64: 1`
- Take the identity of an empty span, as the function built from top-level statements has
   - Expected: perf_function_identity_text_v1(content, Span.new(0, 0, 1, 1)) equals `content`
- Compare two files that differ only in a top-level statement
   - Expected: perf_function_identity_text_v1(edited, Span.new(0, 0, 1, 1)) == perf_function_identity_text_v1(content, Span.new(0, 0, 1, 1)) is false
   - Expected: perf_function_identity_text_v1(edited, Span.new(6, 28, 2, 1)) equals `fn a() -> i64: 1`


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-I04
step("Take the identity of a span that covers one padded function line")
val content = "x = 1\n   fn a() -> i64: 1   \nprint(2)\n"
expect(perf_function_identity_text_v1(content, Span.new(6, 28, 2, 1))).to_equal("fn a() -> i64: 1")
step("Take the identity of an empty span, as the function built from top-level statements has")
expect(perf_function_identity_text_v1(content, Span.new(0, 0, 1, 1))).to_equal(content)
step("Compare two files that differ only in a top-level statement")
val edited = "x = 1\n   fn a() -> i64: 1   \nprint(3)\n"
expect(perf_function_identity_text_v1(edited, Span.new(0, 0, 1, 1)) == perf_function_identity_text_v1(content, Span.new(0, 0, 1, 1))).to_equal(false)
expect(perf_function_identity_text_v1(edited, Span.new(6, 28, 2, 1))).to_equal("fn a() -> i64: 1")
```

</details>

#### recomputes main and reuses an unchanged function after a top-level edit

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Analyse a file with function g and the top-level statement print(PA_LIMIT)
- Change only the top-level statement to print(PA_LIMIT + 1) and analyse again
   - Expected: perf_last_module_recomputed_ids_v1() equals `["main"]`
   - Expected: perf_last_module_reused_ids_v1() equals `["g"]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-I04
step("Analyse a file with function g and the top-level statement print(PA_LIMIT)")
clear_perf_module_snapshots_v1()
val _first = collect_perf_profile_findings_v1("pa_top.spl", pa_top_src("print(PA_LIMIT)"), PerfLintProfile.Perf)
expect(perf_last_module_recomputed_ids_v1()).to_contain("main")
step("Change only the top-level statement to print(PA_LIMIT + 1) and analyse again")
val _second = collect_perf_profile_findings_v1("pa_top.spl", pa_top_src("print(PA_LIMIT + 1)"), PerfLintProfile.Perf)
expect(perf_last_module_recomputed_ids_v1()).to_equal(["main"])
expect(perf_last_module_reused_ids_v1()).to_equal(["g"])
```

</details>

### line scanner shapes, materialization chains and module statements

#### accepts only the map shapes that have a fresh builder, a for-in header and one push

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Analyse a file whose function shapes holds rejected and accepted loop shapes
   - Expected: pa_idiom_ids_in(findings, "shapes") equals `[`
   - Expected: pa_codes(findings) does not contain `PERF-COST-001`
   - Expected: pa_codes(findings) does not contain `PERF-ANALYSIS-001`
- Read the map loop inside the top-level if block, which no typed function holds
   - Expected: pa_idiom_ids_in(findings, "<module>") equals `["PERF-FIX-001:<module>:4"]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-6-1
step("Analyse a file whose function shapes holds rejected and accepted loop shapes")
clear_perf_module_snapshots_v1()
val findings = collect_perf_profile_findings_v1("pa_shapes.spl", pa_shapes_src(), PerfLintProfile.Perf)
expect(pa_idiom_ids_in(findings, "shapes")).to_equal([
    "PERF-FIX-001:shapes:41",
    "PERF-STYLE-001:shapes:44"
])
expect(pa_find(findings, "PERF-FIX-001:shapes:41").unwrap().message).to_contain("(S04)")
expect(pa_codes(findings).contains("PERF-COST-001")).to_equal(false)
expect(pa_codes(findings).contains("PERF-ANALYSIS-001")).to_equal(false)
step("Read the map loop inside the top-level if block, which no typed function holds")
expect(pa_idiom_ids_in(findings, "<module>")).to_equal(["PERF-FIX-001:<module>:4"])
expect(pa_find(findings, "PERF-FIX-001:<module>:4").unwrap().message).to_contain("(S06)")
```

</details>

<details>
<summary>Advanced: offers a verified rewrite for a map loop that ends the file, and only a reviewed one in nogc functions</summary>

#### offers a verified rewrite for a map loop that ends the file, and only a reviewed one in nogc functions

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Read the finding for pa_tail, whose push is the last line without a newline
   - Expected: tail.? is true
   - Expected: tail.unwrap().fix_candidates[0].applicability == PerfFixApplicability.VerifiedSafe is true
   - Expected: tail.unwrap().fix_candidates[0].replacement_preview equals `var out: [i64] = items.iter().map(\\x: x).collect()`
- Read the same loop in kept_nogc (@nogc(strict) then @inline) and in plain_nogc (@nogc)
   - Expected: strict_nogc.fix_candidates[0].applicability == PerfFixApplicability.ReviewRequired is true
   - Expected: plain_nogc.fix_candidates[0].applicability == PerfFixApplicability.ReviewRequired is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-S01
step("Read the finding for pa_tail, whose push is the last line without a newline")
clear_perf_module_snapshots_v1()
val findings = collect_perf_profile_findings_v1("pa_shapes.spl", pa_shapes_src(), PerfLintProfile.Perf)
val tail = pa_find(findings, "PERF-STYLE-001:pa_tail:83")
expect(tail.?).to_equal(true)
expect(tail.unwrap().fix_candidates[0].applicability == PerfFixApplicability.VerifiedSafe).to_equal(true)
expect(tail.unwrap().fix_candidates[0].replacement_preview).to_equal("var out: [i64] = items.iter().map(\\x: x).collect()")
step("Read the same loop in kept_nogc (@nogc(strict) then @inline) and in plain_nogc (@nogc)")
val strict_nogc = pa_find(findings, "PERF-STYLE-001:kept_nogc:70").unwrap()
expect(strict_nogc.fix_candidates[0].applicability == PerfFixApplicability.ReviewRequired).to_equal(true)
expect(strict_nogc.message).to_contain("Resource review")
val plain_nogc = pa_find(findings, "PERF-STYLE-001:plain_nogc:77").unwrap()
expect(plain_nogc.fix_candidates[0].applicability == PerfFixApplicability.ReviewRequired).to_equal(true)
```

</details>


</details>

#### flags every .collect() in code that feeds another adapter

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Collect the PERF-ALLOC-001 findings of the shapes file
   - Expected: pa_alloc_lines(findings) equals `[8, 55, 63])  # oracle: the top-level print, chain and shown_method`
   - Expected: in_chain.evidence.unwrap().rendered_expression equals `1_intermediate_buffer`
   - Expected: in_chain.primary_span.col equals `14)  # oracle: `.collect()` starts at byte 13 of `    xs.iter().collect().map... (full value in folded executable source)`
   - Expected: pa_find(findings, "PERF-ALLOC-001@pa_shapes.spl#<module>/8").? is true
   - Expected: pa_find(findings, "PERF-ALLOC-001@pa_shapes.spl#shown_method/63").? is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-5-2
step("Collect the PERF-ALLOC-001 findings of the shapes file")
clear_perf_module_snapshots_v1()
val findings = collect_perf_profile_findings_v1("pa_shapes.spl", pa_shapes_src(), PerfLintProfile.Perf)
expect(pa_alloc_lines(findings)).to_equal([8, 55, 63])  # oracle: the top-level print, chain and shown_method
val in_chain = pa_find(findings, "PERF-ALLOC-001@pa_shapes.spl#chain/55").unwrap()
expect(in_chain.evidence.unwrap().rendered_expression).to_equal("1_intermediate_buffer")
expect(in_chain.primary_span.col).to_equal(14)  # oracle: `.collect()` starts at byte 13 of `    xs.iter().collect().map(f)`
expect(pa_find(findings, "PERF-ALLOC-001@pa_shapes.spl#<module>/8").?).to_equal(true)
expect(pa_find(findings, "PERF-ALLOC-001@pa_shapes.spl#shown_method/63").?).to_equal(true)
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

### repeated linear lookup inside a traversal

<details>
<summary>Advanced: reports only lookups on a typed array that is not the loop variable</summary>

#### reports only lookups on a typed array that is not the loop variable

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Analyse lookups, whose loop over keys mixes linear lookups with receivers the check rejects
   - Expected: pa_cost_ids(findings) equals `["lookups:PERF-COST-001"])  # oracle: one typed-HIR finding for the function`
   - Expected: pa_alg_ids(findings) equals `[`


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-C03
step("Analyse lookups, whose loop over keys mixes linear lookups with receivers the check rejects")
clear_perf_module_snapshots_v1()
val findings = collect_perf_profile_findings_v1("pa_lookups.spl", pa_lookups_src(), PerfLintProfile.Perf)
expect(pa_cost_ids(findings)).to_equal(["lookups:PERF-COST-001"])  # oracle: one typed-HIR finding for the function
expect(pa_alg_ids(findings)).to_equal([
    "PERF-ALG-001@pa_lookups.spl#lookups/13",
    "PERF-ALG-001@pa_lookups.spl#lookups/19",
    "PERF-ALG-001@pa_lookups.spl#lookups/20"
])
```

</details>


</details>

### map idiom safety obligations from the typed-HIR site

<details>
<summary>Advanced: refuses the rewrite when the HIR loop iterates its own builder</summary>

#### refuses the rewrite when the HIR loop iterates its own builder

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Analyse alias_input, whose first loop is `for x in out:`
- Read the finding for the inner loop on a shadowed `out`: the site check finds no pair on its line, so it is refused as unknown


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-S03
step("Analyse alias_input, whose first loop is `for x in out:`")
clear_perf_module_snapshots_v1()
val findings = collect_perf_profile_findings_v1("pa_sites.spl", pa_sites_src(), PerfLintProfile.Perf)
expect(pa_find(findings, "PERF-FIX-001:alias_input:2").unwrap().message).to_contain("(S03)")
step("Read the finding for the inner loop on a shadowed `out`: the site check finds no pair on its line, so it is refused as unknown")
expect(pa_find(findings, "PERF-FIX-001:alias_input:6").unwrap().message).to_contain("unknown callback runtime effect blocks safe conversion (S11)")
```

</details>


</details>

#### refuses the rewrite when the HIR push argument reads the builder

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Analyse reads_builder, whose first loop pushes out.len()
   - Expected: pa_find(findings, "PERF-FIX-001:reads_builder:16").unwrap().message does not contain `(S04)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-S04
step("Analyse reads_builder, whose first loop pushes out.len()")
clear_perf_module_snapshots_v1()
val findings = collect_perf_profile_findings_v1("pa_sites.spl", pa_sites_src(), PerfLintProfile.Perf)
expect(pa_find(findings, "PERF-FIX-001:reads_builder:12").unwrap().message).to_contain("(S04)")
expect(pa_find(findings, "PERF-FIX-001:reads_builder:16").unwrap().message).to_contain("(S11)")
expect(pa_find(findings, "PERF-FIX-001:reads_builder:16").unwrap().message.contains("(S04)")).to_equal(false)
```

</details>

<details>
<summary>Advanced: treats the builder as not fresh when the HIR loop is no push or the builder starts non-empty</summary>

#### treats the builder as not fresh when the HIR loop is no push or the builder starts non-empty

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Analyse body_not_push, whose first loop calls print, and seeded_builder, whose first builder starts as [0]
   - Expected: pa_find(findings, "PERF-FIX-001:body_not_push:22").? is false
   - Expected: pa_find(findings, "PERF-FIX-001:seeded_builder:32").? is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-S06
step("Analyse body_not_push, whose first loop calls print, and seeded_builder, whose first builder starts as [0]")
clear_perf_module_snapshots_v1()
val findings = collect_perf_profile_findings_v1("pa_sites.spl", pa_sites_src(), PerfLintProfile.Perf)
expect(pa_find(findings, "PERF-FIX-001:body_not_push:26").unwrap().message).to_contain("builder is not a fresh local allocation (S06)")
expect(pa_find(findings, "PERF-FIX-001:seeded_builder:36").unwrap().message).to_contain("builder is not a fresh local allocation (S06)")
expect(pa_find(findings, "PERF-FIX-001:body_not_push:22").?).to_equal(false)
expect(pa_find(findings, "PERF-FIX-001:seeded_builder:32").?).to_equal(false)
```

</details>


</details>

<details>
<summary>Advanced: refuses the rewrite when the typed-HIR loop body is not a positional push</summary>

#### refuses the rewrite when the typed-HIR loop body is not a positional push

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Analyse named, whose map loop pushes with a named argument, under perf-fast
   - Expected: fix.? is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-S06
step("Analyse named, whose map loop pushes with a named argument, under perf-fast")
clear_perf_module_snapshots_v1()
val findings = collect_perf_profile_findings_v1("pa_named.spl", pa_named_src(), PerfLintProfile.PerfFast)
val fix = pa_find(findings, "PERF-FIX-001:named:2")
expect(fix.?).to_equal(true)
expect(fix.unwrap().message).to_contain("(S06)")
expect(fix.unwrap().message).to_contain("unknown callback runtime effect blocks safe conversion (S11)")
```

</details>


</details>

<details>
<summary>Advanced: judges a second loop on a shadowed builder by its own loop, never by the first pair</summary>

#### judges a second loop on a shadowed builder by its own loop, never by the first pair

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Analyse same_block and in_arm, each a clean loop then a shadowed builder pushing side(x)
   - Expected: pa_find(findings, "PERF-STYLE-001:same_block:9").? is false
   - Expected: pa_find(findings, "PERF-STYLE-001:in_arm:19").? is false
- Read the first, clean loop of each function
   - Expected: pa_find(findings, "PERF-FIX-001:in_arm:15").? is false
   - Expected: pa_find(findings, "PERF-STYLE-001:in_arm:15").? is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-S11
step("Analyse same_block and in_arm, each a clean loop then a shadowed builder pushing side(x)")
clear_perf_module_snapshots_v1()
val findings = collect_perf_profile_findings_v1("pa_shadow.spl", pa_shadow_src(), PerfLintProfile.Perf)
expect(pa_idiom_ids_in(findings, "same_block")).to_contain("PERF-FIX-001:same_block:9")
expect(pa_idiom_ids_in(findings, "in_arm")).to_contain("PERF-FIX-001:in_arm:19")
expect(pa_find(findings, "PERF-STYLE-001:same_block:9").?).to_equal(false)
expect(pa_find(findings, "PERF-STYLE-001:in_arm:19").?).to_equal(false)
expect(pa_find(findings, "PERF-FIX-001:same_block:9").unwrap().message).to_contain("(S11)")
expect(pa_find(findings, "PERF-FIX-001:in_arm:19").unwrap().message).to_contain("(S11)")
step("Read the first, clean loop of each function")
expect(pa_find(findings, "PERF-FIX-001:in_arm:15").?).to_equal(false)
expect(pa_find(findings, "PERF-STYLE-001:in_arm:15").?).to_equal(true)
```

</details>


</details>

### findings kept from the HIR pipeline

#### keeps the deep plugin's coverage note only when a deep plugin ran

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Analyse the tiny file under perf-deep with a plugin whose step costs more than the 25 ms budget
- Analyse it again with no plugin
   - Expected: pa_codes(without) does not contain `PERF-ANALYSIS-001`


<details>
<summary>Executable SSpec</summary>

Runnable source: 20 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-I06
val cfg = default_perf_summarizer_config_v1()
val plugin = DeepAnalyzerPluginV1(
    plugin_id: "pa_slow_v1",
    packaging: DeepPluginPackagingKindV1.StaticLinked,
    analyzer_version: cfg.analyzer_version,
    model_version: cfg.model_version,
    supported_config_fingerprint: cfg.configuration_fingerprint,
    implementation_identity: "pa-impl-1",
    solver_kind: DeepSolverKindV1.DifferenceConstraintLoopBound,
    simulated_step_cost_ms: 50
)
step("Analyse the tiny file under perf-deep with a plugin whose step costs more than the 25 ms budget")
clear_perf_module_snapshots_v1()
val with_plugin = collect_perf_profile_findings_with_hook_v1("pa_deep.spl", pa_tiny_src(), PerfLintProfile.PerfDeep, Some(plugin))
expect(pa_codes(with_plugin)).to_contain("PERF-ANALYSIS-001")
step("Analyse it again with no plugin")
clear_perf_module_snapshots_v1()
val without = collect_perf_profile_findings_with_hook_v1("pa_deep.spl", pa_tiny_src(), PerfLintProfile.PerfDeep, None)
expect(pa_codes(without).contains("PERF-ANALYSIS-001")).to_equal(false)
```

</details>

#### passes the @cost contracts of each function to its pipeline run

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Analyse functions declaring constant, quadratic, n log n, linear, unparsed and max_degree bounds
   - Expected: contract_ids equals `[`


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-C09
step("Analyse functions declaring constant, quadratic, n log n, linear, unparsed and max_degree bounds")
clear_perf_module_snapshots_v1()
val findings = collect_perf_profile_findings_v1("pa_cost.spl", pa_cost_src(), PerfLintProfile.Perf)
var contract_ids: [text] = []
for f in findings:
    if f.rule_code.starts_with("PERF-CONTRACT-"):
        contract_ids.push(f.stable_occurrence_id)
expect(contract_ids).to_equal([
    "PERF-CONTRACT-002@pa_cost.spl#c_const",
    "PERF-CONTRACT-002@pa_cost.spl#c_lin"
])
expect(pa_find(findings, "PERF-CONTRACT-002@pa_cost.spl#c_lin").unwrap().message).to_contain("io_calls")
```

</details>

#### reads every bound spelling and keeps the line-scan cost finding only where the typed HIR has none

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Analyse functions declaring 1, constant, O(n*n), quadratic, O(n*log(n)), nlogn, O(n) and an unquoted @cost
   - Expected: contract_ids equals `[]`
- The lookup over a call result is reported by the line scan; the typed-HIR one is not repeated
   - Expected: pa_cost_ids(findings) equals `["t2:PERF-COST-001", "PERF-COST-001@pa_cost2.spl#t1/24"]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-C09
step("Analyse functions declaring 1, constant, O(n*n), quadratic, O(n*log(n)), nlogn, O(n) and an unquoted @cost")
clear_perf_module_snapshots_v1()
val findings = collect_perf_profile_findings_v1("pa_cost2.spl", pa_cost2_src(), PerfLintProfile.Perf)
var contract_ids: [text] = []
for f in findings:
    if f.rule_code.starts_with("PERF-CONTRACT-"):
        contract_ids.push(f.stable_occurrence_id)
expect(contract_ids).to_equal([])
step("The lookup over a call result is reported by the line scan; the typed-HIR one is not repeated")
expect(pa_cost_ids(findings)).to_equal(["t2:PERF-COST-001", "PERF-COST-001@pa_cost2.spl#t1/24"])
```

</details>

#### gives every finding a non-empty occurrence id

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Analyse every fixture under perf-deep and look for an empty stable_occurrence_id
   - Expected: total > 0 is true
   - Expected: empty equals `0)  # oracle: the rule de-duplicates by this id, so no producer may leave it ... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 17 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-C03
step("Analyse every fixture under perf-deep and look for an empty stable_occurrence_id")
val fixtures = [
    pa_scan_src(), pa_tiny_src(), pa_shapes_src(), pa_lookups_src(), pa_sites_src(), pa_prose_src(),
    pa_code_src(), pa_shadow_src(), pa_close_src(), pa_cost_src(), pa_cost2_src(), pa_named_src(),
    pa_pipeline_src(), pa_top_src("print(PA_LIMIT)")
]
var total = 0
var empty = 0
for src in fixtures:
    clear_perf_module_snapshots_v1()
    for f in collect_perf_profile_findings_v1("pa_ids.spl", src, PerfLintProfile.PerfDeep):
        total = total + 1
        if f.stable_occurrence_id == "":
            empty = empty + 1
expect(total > 0).to_equal(true)
expect(empty).to_equal(0)  # oracle: the rule de-duplicates by this id, so no producer may leave it empty
```

</details>

#### keeps both the lazy-view allocation and cost findings

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Analyse views, which enumerates one lazy view twice, under perf-fast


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
expect(pa_codes_for(findings, "views")).to_contain("PERF-COST-001")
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
| Total scenarios | 34 |
| Active scenarios | 34 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>
