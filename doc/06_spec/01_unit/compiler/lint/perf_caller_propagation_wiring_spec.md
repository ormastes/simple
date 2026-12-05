# perf_caller_propagation_wiring_spec

> Executable spec of the caller-propagation wiring in `lint --profile=perf`, for

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 28 | 28 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# perf_caller_propagation_wiring_spec

Executable spec of the caller-propagation wiring in `lint --profile=perf`, for

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/lint/perf_caller_propagation_wiring_spec.spl` |
| Updated | 2026-11-30 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Executable spec of the caller-propagation wiring in `lint --profile=perf`, for
the maintainers of `src/compiler/35.semantics/perf` and of the perf lint rule.
It pins four behaviours: a linear helper called inside a loop is reported at
the caller as `PERF-COST-001` with its cause chain; a second analysis of the
same file reuses every function the edit did not touch; a perf profile adds
findings to the default run instead of replacing them; and `PERF-STYLE-001` is
a hint, not a warning.
## Operator workflow
Run: <seed> run test/01_unit/compiler/lint/perf_caller_propagation_wiring_spec.spl
Each scenario feeds real Simple source text through the same parse, HIR
lowering and analysis the linter runs. The `pw_*` helpers hold that source.
The plan's own example (`count_matches` called from `count_for_all`) is the
main fixture; the reuse scenarios analyse it twice under one file path.
## Compatibility and limitations
Reuse is held in memory for the life of the process. The command-line linter
analyses one file per process, so reuse cannot be observed across two CLI
runs; it is observed here by calling the analysis twice. The lint-time HIR
does not resolve `result.push(...)`, so the reported bound keeps an
`unknown(unresolved_method_push)` term next to the `keys.length*records.length`
term. Functions that share a name inside one file take no part in propagation.
## Verification guidance and troubleshooting
A missing `PERF-COST-001` means the call was not lowered to a callee node or
the callee's bound was not substituted. A `PERF-COST-001` in the
unmodeled-argument scenario means a callee parameter name leaked into the
caller. A wrong reused or recomputed list means the per-function identity or
the callee-digest invalidation changed. A `warning[PERF-STYLE-001]` label
means the hint flag was dropped on the way to the printed line.

## Scenarios

### caller cost propagation in the perf lint profile

<details>
<summary>Advanced: reports the helper scan repeated by the caller loop, with its cause chain</summary>

#### reports the helper scan repeated by the caller loop, with its cause chain

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Analyse count_matches called from count_for_all under the perf profile
   - Expected: cost_opt.? is true
- Read the cause chain from the related locations
   - Expected: pw_cause_line(cost, "outer_traversal") equals `10)  # oracle: `for key in keys:` is line 10 of the fixture`
   - Expected: pw_cause_line(cost, "amplified_call") equals `11)  # oracle: the count_matches call is line 11`
   - Expected: pw_cause_line(cost, "outer_loop") equals `3)  # oracle: the helper's own loop is line 3`
   - Expected: pw_cause_line(cost, "function_summary") equals `1)  # oracle: the helper is declared on line 1`
   - Expected: pw_codes_for(findings, "count_matches") does not contain `PERF-COST-001`


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-C07
step("Analyse count_matches called from count_for_all under the perf profile")
clear_perf_module_snapshots_v1()
val findings = collect_perf_profile_findings_v1("pw_flagship.spl", pw_flagship_src(), PerfLintProfile.Perf)
val cost_opt = pw_cost_finding(findings)
expect(cost_opt.?).to_equal(true)
val cost = cost_opt.unwrap()
expect(cost.message).to_contain("keys.length*records.length")
step("Read the cause chain from the related locations")
expect(pw_cause_line(cost, "outer_traversal")).to_equal(10)  # oracle: `for key in keys:` is line 10 of the fixture
expect(pw_cause_line(cost, "amplified_call")).to_equal(11)  # oracle: the count_matches call is line 11
expect(pw_cause_line(cost, "outer_loop")).to_equal(3)  # oracle: the helper's own loop is line 3
expect(pw_cause_line(cost, "function_summary")).to_equal(1)  # oracle: the helper is declared on line 1
expect(pw_codes_for(findings, "count_matches").contains("PERF-COST-001")).to_equal(false)
```

</details>


</details>

#### does not run caller propagation under the fast profile

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Analyse the same source under perf-fast
   - Expected: pw_cost_finding(findings).? is false
   - Expected: perf_last_module_recomputed_ids_v1().len() equals `0)  # oracle: T1 never builds the module call graph`


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-C07
step("Analyse the same source under perf-fast")
clear_perf_module_snapshots_v1()
val findings = collect_perf_profile_findings_v1("pw_flagship.spl", pw_flagship_src(), PerfLintProfile.PerfFast)
expect(pw_cost_finding(findings).?).to_equal(false)
expect(perf_last_module_recomputed_ids_v1().len()).to_equal(0)  # oracle: T1 never builds the module call graph
```

</details>

#### gives no confirmed finding when the argument size is not modeled

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Call the helper with a field access while the caller has its own records parameter
   - Expected: pw_codes_for(findings, "caller") does not contain `PERF-COST-001`
   - Expected: bound does not contain `records.length`


<details>
<summary>Executable SSpec</summary>

Runnable source: 20 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-C07
step("Call the helper with a field access while the caller has its own records parameter")
val src = [
    "struct Box:",
    "    items: [i64]",
    "",
    pw_helper_src(),
    "fn caller(keys: [i64], records: [i64], box: Box) -> i64:",
    "    var total = 0",
    "    for key in keys:",
    "        total = total + count_matches(box.items, key)",
    "    total",
    ""
].join("\n")
clear_perf_module_snapshots_v1()
val findings = collect_perf_profile_findings_v1("pw_leak.spl", src, PerfLintProfile.Perf)
expect(pw_codes_for(findings, "caller").contains("PERF-COST-001")).to_equal(false)
val bound = pw_work_bound(pw_propagate(src, default_perf_summarizer_config_v1(), None), "caller")
expect(bound).to_contain("unknown(unmodeled_collection_expr)")
expect(bound.contains("records.length")).to_equal(false)
```

</details>

### reuse of unchanged function summaries on a second analysis

#### computes every function on the first analysis of a file

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Analyse a file that has no stored snapshot
   - Expected: perf_last_module_reused_ids_v1().len() equals `0)  # oracle: nothing is stored before the first run`
   - Expected: perf_last_module_recomputed_ids_v1().len() equals `3)  # oracle: the fixture declares three functions`


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-I04
step("Analyse a file that has no stored snapshot")
clear_perf_module_snapshots_v1()
val _first = collect_perf_profile_findings_v1("pw_reuse.spl", pw_flagship_src(), PerfLintProfile.Perf)
expect(perf_last_module_reused_ids_v1().len()).to_equal(0)  # oracle: nothing is stored before the first run
expect(perf_last_module_recomputed_ids_v1().len()).to_equal(3)  # oracle: the fixture declares three functions
```

</details>

#### reuses the helper and the caller when an unrelated function is edited

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Analyse, change only the body of unrelated, analyse again
   - Expected: perf_last_module_recomputed_ids_v1() equals `["unrelated"]`
   - Expected: pw_cost_finding(second).? is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-I04
step("Analyse, change only the body of unrelated, analyse again")
clear_perf_module_snapshots_v1()
val _first = collect_perf_profile_findings_v1("pw_reuse.spl", pw_flagship_src(), PerfLintProfile.Perf)
val edited = pw_helper_src() + "\n" + pw_caller_src() + "\n" + pw_unrelated_src("2")
val second = collect_perf_profile_findings_v1("pw_reuse.spl", edited, PerfLintProfile.Perf)
expect(perf_last_module_recomputed_ids_v1()).to_equal(["unrelated"])
expect(perf_last_module_reused_ids_v1()).to_contain("count_matches")
expect(perf_last_module_reused_ids_v1()).to_contain("count_for_all")
expect(pw_cost_finding(second).?).to_equal(true)
```

</details>

#### recomputes the caller when the helper's cost changes

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Analyse, replace the helper's loop with constant work, analyse again
   - Expected: perf_last_module_reused_ids_v1() equals `["unrelated"]`
   - Expected: pw_cost_finding(second).? is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-I04
step("Analyse, replace the helper's loop with constant work, analyse again")
clear_perf_module_snapshots_v1()
val _first = collect_perf_profile_findings_v1("pw_reuse.spl", pw_flagship_src(), PerfLintProfile.Perf)
val edited = pw_constant_helper_src() + "\n" + pw_caller_src() + "\n" + pw_unrelated_src("1")
val second = collect_perf_profile_findings_v1("pw_reuse.spl", edited, PerfLintProfile.Perf)
expect(perf_last_module_recomputed_ids_v1()).to_contain("count_matches")
expect(perf_last_module_recomputed_ids_v1()).to_contain("count_for_all")
expect(perf_last_module_reused_ids_v1()).to_equal(["unrelated"])
expect(pw_cost_finding(second).?).to_equal(false)
```

</details>

#### recomputes the caller when its callee is deleted

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Analyse, delete the helper, analyse again
   - Expected: perf_last_module_reused_ids_v1() equals `["unrelated"]`
   - Expected: pw_cost_finding(second).? is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-I04
step("Analyse, delete the helper, analyse again")
clear_perf_module_snapshots_v1()
val _first = collect_perf_profile_findings_v1("pw_gone.spl", pw_flagship_src(), PerfLintProfile.Perf)
val edited = pw_caller_src() + "\n" + pw_unrelated_src("1")
val second = collect_perf_profile_findings_v1("pw_gone.spl", edited, PerfLintProfile.Perf)
expect(perf_last_module_recomputed_ids_v1()).to_contain("count_for_all")
expect(perf_last_module_reused_ids_v1()).to_equal(["unrelated"])
expect(pw_cost_finding(second).?).to_equal(false)
```

</details>

#### recomputes every function when a struct field or an alias changes

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Analyse the flagship file under a struct and an alias, change the field type, analyse again
   - Expected: perf_last_module_reused_ids_v1() equals `[]`
- Change only the alias target and analyse again
   - Expected: perf_last_module_reused_ids_v1() equals `[]`
- Analyse the same text once more: nothing changed, so everything is reused


<details>
<summary>Executable SSpec</summary>

Runnable source: 17 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-I04
step("Analyse the flagship file under a struct and an alias, change the field type, analyse again")
clear_perf_module_snapshots_v1()
val decls_a = "struct Box:\n    items: [i64]\n\nalias Ids = [i64]\n\n"
val decls_b = "struct Box:\n    items: [text]\n\nalias Ids = [i64]\n\n"
val decls_c = "struct Box:\n    items: [text]\n\nalias Ids = [text]\n\n"
val _first = collect_perf_profile_findings_v1("pw_decl.spl", decls_a + pw_flagship_src(), PerfLintProfile.Perf)
val _second = collect_perf_profile_findings_v1("pw_decl.spl", decls_b + pw_flagship_src(), PerfLintProfile.Perf)
expect(perf_last_module_recomputed_ids_v1()).to_contain("count_for_all")
expect(perf_last_module_reused_ids_v1()).to_equal([])
step("Change only the alias target and analyse again")
val _third = collect_perf_profile_findings_v1("pw_decl.spl", decls_c + pw_flagship_src(), PerfLintProfile.Perf)
expect(perf_last_module_recomputed_ids_v1()).to_contain("count_for_all")
expect(perf_last_module_reused_ids_v1()).to_equal([])
step("Analyse the same text once more: nothing changed, so everything is reused")
val _fourth = collect_perf_profile_findings_v1("pw_decl.spl", decls_c + pw_flagship_src(), PerfLintProfile.Perf)
expect(perf_last_module_reused_ids_v1()).to_contain("count_for_all")
```

</details>

#### moves the reported lines when text is inserted above reused functions

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Analyse, insert two comment lines at the top of the file, analyse again
   - Expected: perf_last_module_reused_ids_v1().len() equals `3)  # oracle: no function text changed`
   - Expected: cost.primary_span.line equals `10)  # oracle: count_for_all moved from line 8 to line 10`
   - Expected: pw_cause_line(cost, "amplified_call") equals `13)  # oracle: the call moved from line 11 to line 13`
   - Expected: pw_cause_line(cost, "outer_loop") equals `5)  # oracle: the helper loop moved from line 3 to line 5`


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-I04
step("Analyse, insert two comment lines at the top of the file, analyse again")
clear_perf_module_snapshots_v1()
val _first = collect_perf_profile_findings_v1("pw_reuse.spl", pw_flagship_src(), PerfLintProfile.Perf)
val shifted_src = "# note one\n# note two\n" + pw_flagship_src()
val second = collect_perf_profile_findings_v1("pw_reuse.spl", shifted_src, PerfLintProfile.Perf)
expect(perf_last_module_reused_ids_v1().len()).to_equal(3)  # oracle: no function text changed
val cost = pw_cost_finding(second).unwrap()
expect(cost.primary_span.line).to_equal(10)  # oracle: count_for_all moved from line 8 to line 10
expect(pw_cause_line(cost, "amplified_call")).to_equal(13)  # oracle: the call moved from line 11 to line 13
expect(pw_cause_line(cost, "outer_loop")).to_equal(5)  # oracle: the helper loop moved from line 3 to line 5
```

</details>

#### recomputes everything when the function identity cannot be formed

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Run propagation twice with an empty analyzer version
   - Expected: second.reused_ids.len() equals `0)  # oracle: an invalid key never matches a stored key`
   - Expected: second.recomputed_ids.len() equals `3)  # oracle: all three functions are evaluated again`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-I03
step("Run propagation twice with an empty analyzer version")
var config = default_perf_summarizer_config_v1()
config.analyzer_version = ""
val first = pw_propagate(pw_flagship_src(), config, None)
val second = pw_propagate(pw_flagship_src(), config, Some(first.snapshot))
expect(second.reused_ids.len()).to_equal(0)  # oracle: an invalid key never matches a stored key
expect(second.recomputed_ids.len()).to_equal(3)  # oracle: all three functions are evaluated again
```

</details>

#### invalidates stored summaries when the analysis model version changes

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Run propagation, then run it again with another model version
   - Expected: second.reused_ids.len() equals `0)  # oracle: the model version is part of every function key`


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-I03
step("Run propagation, then run it again with another model version")
val first = pw_propagate(pw_flagship_src(), default_perf_summarizer_config_v1(), None)
var next_config = default_perf_summarizer_config_v1()
next_config.model_version = "perf-model-v2"
val second = pw_propagate(pw_flagship_src(), next_config, Some(first.snapshot))
expect(second.reused_ids.len()).to_equal(0)  # oracle: the model version is part of every function key
```

</details>

### call shapes lowered for caller propagation

#### binds a named argument to the formal it names

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Call the helper with its arguments named and reordered
   - Expected: bound does not contain `records.length`


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-C07
step("Call the helper with its arguments named and reordered")
val src = pw_helper_src() + "\n" + [
    "fn named_caller(keys: [i64], rows: [i64]) -> i64:",
    "    var total = 0",
    "    for key in keys:",
    "        total = total + count_matches(key: key, records: rows)",
    "    total",
    ""
].join("\n")
val bound = pw_work_bound(pw_propagate(src, default_perf_summarizer_config_v1(), None), "named_caller")
expect(bound).to_contain("rows.length")
expect(bound.contains("records.length")).to_equal(false)
```

</details>

#### charges a call made in an if condition and in a return value

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Call the helper from a loop's if condition and from a return inside a loop


<details>
<summary>Executable SSpec</summary>

Runnable source: 19 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-C07
step("Call the helper from a loop's if condition and from a return inside a loop")
val src = pw_helper_src() + "\n" + [
    "fn cond_caller(keys: [i64], rows: [i64]) -> i64:",
    "    var hits = 0",
    "    for key in keys:",
    "        if count_matches(rows, key) > 0:",
    "            hits = hits + 1",
    "    hits",
    "",
    "fn return_caller(keys: [i64], rows: [i64]) -> i64:",
    "    for key in keys:",
    "        return count_matches(rows, key)",
    "    0",
    ""
].join("\n")
val result = pw_propagate(src, default_perf_summarizer_config_v1(), None)
expect(pw_work_bound(result, "cond_caller")).to_contain("rows.length")
expect(pw_work_bound(result, "return_caller")).to_contain("rows.length")
```

</details>

#### charges a call nested in another call's argument

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Pass one helper call as the argument of another function call


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-C07
step("Pass one helper call as the argument of another function call")
val src = pw_helper_src() + "\n" + [
    "fn bump(n: i64) -> i64:",
    "    n + 1",
    "",
    "fn nested_caller(keys: [i64], rows: [i64]) -> i64:",
    "    var total = 0",
    "    for key in keys:",
    "        total = bump(count_matches(rows, key))",
    "    total",
    ""
].join("\n")
val bound = pw_work_bound(pw_propagate(src, default_perf_summarizer_config_v1(), None), "nested_caller")
expect(bound).to_contain("rows.length")
```

</details>

#### marks an argument the call does not supply as unknown

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Call a helper that has a defaulted collection parameter without passing it
   - Expected: bound does not contain `records.length`


<details>
<summary>Executable SSpec</summary>

Runnable source: 20 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-C07
step("Call a helper that has a defaulted collection parameter without passing it")
val src = [
    "fn scan_default(key: i64, records: [i64] = []) -> i64:",
    "    var count = 0",
    "    for record in records:",
    "        if record == key:",
    "            count = count + 1",
    "    count",
    "",
    "fn default_caller(keys: [i64], records: [i64]) -> i64:",
    "    var total = 0",
    "    for key in keys:",
    "        total = total + scan_default(key)",
    "    total",
    ""
].join("\n")
val bound = pw_work_bound(pw_propagate(src, default_perf_summarizer_config_v1(), None), "default_caller")
expect(bound).to_contain("unknown(unbound_argument_records)")
expect(bound.contains("records.length")).to_equal(false)
```

</details>

#### reports a recursive function as unknown instead of a bound

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Analyse a function that calls itself
   - Expected: result.snapshot.propagation.recursive_sccs.len() equals `1)  # oracle: walk is the only cycle`


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-C14
step("Analyse a function that calls itself")
val src = [
    "fn walk(items: [i64], depth: i64) -> i64:",
    "    if depth > 0:",
    "        return walk(items, depth - 1)",
    "    0",
    ""
].join("\n")
val result = pw_propagate(src, default_perf_summarizer_config_v1(), None)
expect(result.snapshot.propagation.recursive_sccs.len()).to_equal(1)  # oracle: walk is the only cycle
expect(pw_work_bound(result, "walk")).to_contain("unknown(recursive_scc)")
```

</details>

#### leaves functions that share a name out of propagation

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Submit the same function twice next to a unique one
   - Expected: result.snapshot.propagation.summaries.contains_key("count_matches") is false
   - Expected: result.snapshot.propagation.summaries.contains_key("unrelated") is true
   - Expected: pw_work_bound(result, "count_for_all") does not contain `records.length`


<details>
<summary>Executable SSpec</summary>

Runnable source: 17 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-C07
step("Submit the same function twice next to a unique one")
val fns = pw_module_functions("pw_module.spl", pw_flagship_src())
var doubled: [HirPerfModuleFunctionV1] = []
for mf in fns:
    doubled.push(mf)
    if mf.function.name == "count_matches":
        doubled.push(mf)
val result = run_hir_perf_module_propagation_v1(HirPerfModuleRequestV1(
    file: "pw_module.spl", functions: doubled,
    registry: default_perf_lint_registry_v1(), known_symbols: {}, context_text: "",
    library_implementation_identity: "stdlib-perf-v1",
    summarizer_config: default_perf_summarizer_config_v1(),
    analysis_profile: "T2", previous: None))
expect(result.snapshot.propagation.summaries.contains_key("count_matches")).to_equal(false)
expect(result.snapshot.propagation.summaries.contains_key("unrelated")).to_equal(true)
expect(pw_work_bound(result, "count_for_all").contains("records.length")).to_equal(false)
```

</details>

### perf profile output next to the default lint

#### prints the style finding as a hint and the cost finding as a warning

- Lint a map-shaped loop and the helper call under the perf profile
   - Artifact capture: after_step
   - Evidence: artifact verified by 2 expected checks
   - Expected: r.lint.is_hint is true
   - Expected: r.lint.is_hint is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 27 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-9-2
step("Lint a map-shaped loop and the helper call under the perf profile")
val src = pw_flagship_src() + "\n" + [
    "fn double_all(items: [i64]) -> [i64]:",
    "    var doubled: [i64] = []",
    "    for item in items:",
    "        doubled.push(item * 2)",
    "    doubled",
    ""
].join("\n")
clear_perf_module_snapshots_v1()
val linter = Linter.new(false)
lint_apply_perf_profile(linter.config, PerfLintProfile.Perf)
var style_line = ""
var cost_line = ""
var cost_evidence: [text] = []
for r in lint_cli_source(linter, "pw_hint.spl", src):
    if r.lint.code == "PERF-STYLE-001":
        style_line = r.format()
        expect(r.lint.is_hint).to_equal(true)
    if r.lint.code == "PERF-COST-001":
        cost_line = r.format()
        cost_evidence = r.lint.evidence
        expect(r.lint.is_hint).to_equal(false)
expect(style_line).to_contain("hint[PERF-STYLE-001]")
expect(cost_line).to_contain("warning[PERF-COST-001]")
expect(cost_evidence).to_contain("cause=amplified_call@11: per-iteration linear scan in count_matches")
```

</details>

#### keeps the default rules switched on under perf and perf-deep

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Apply each perf profile to a default configuration
   - Expected: default_level == LintLevel.Allow is false
   - Expected: perf.config.get_level("collection_performance") == default_level is true
   - Expected: deep.config.get_level("collection_performance") == default_level is true
   - Expected: perf.config.get_level("perf_repeated_scan_cost") == LintLevel.Warn is true
   - Expected: perf.config.get_level("perf_fix_blocked_precondition") == LintLevel.Allow is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-11-3
step("Apply each perf profile to a default configuration")
val base = Linter.new(false)
val default_level = base.config.get_level("collection_performance")
val perf = Linter.new(false)
lint_apply_perf_profile(perf.config, PerfLintProfile.Perf)
val deep = Linter.new(false)
lint_apply_perf_profile(deep.config, PerfLintProfile.PerfDeep)
expect(default_level == LintLevel.Allow).to_equal(false)
expect(perf.config.get_level("collection_performance") == default_level).to_equal(true)
expect(deep.config.get_level("collection_performance") == default_level).to_equal(true)
expect(perf.config.get_level("perf_repeated_scan_cost") == LintLevel.Warn).to_equal(true)
expect(perf.config.get_level("perf_fix_blocked_precondition") == LintLevel.Allow).to_equal(true)
```

</details>

#### prints the default collection findings together with the perf findings

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Lint a loop that concatenates an array and a string under the perf profile


<details>
<summary>Executable SSpec</summary>

Runnable source: 21 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-11-3
step("Lint a loop that concatenates an array and a string under the perf profile")
val src = [
    "fn build(items: [i64]) -> [i64]:",
    "    var out: [i64] = []",
    "    var s = \"\"",
    "    for x in items:",
    "        out = out + [x]",
    "        s = s + \"a\"",
    "    out",
    ""
].join("\n") + "\n" + pw_flagship_src()
clear_perf_module_snapshots_v1()
val linter = Linter.new(false)
lint_apply_perf_profile(linter.config, PerfLintProfile.Perf)
var codes: [text] = []
for r in lint_cli_source(linter, "pw_additive.spl", src):
    codes.push(r.lint.code)
expect(codes).to_contain("COLL001")
expect(codes).to_contain("COLL006")
expect(codes).to_contain("PERF-COST-001")
```

</details>

#### turns the compositional perf rules off under the fast profile

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Apply perf-fast to a default configuration
   - Expected: fast.config.get_level("perf_repeated_scan_cost") == LintLevel.Allow is true
   - Expected: fast.config.get_level("perf_loop_idiom_style") == LintLevel.Warn is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-11-3
step("Apply perf-fast to a default configuration")
val fast = Linter.new(false)
lint_apply_perf_profile(fast.config, PerfLintProfile.PerfFast)
expect(fast.config.get_level("perf_repeated_scan_cost") == LintLevel.Allow).to_equal(true)
expect(fast.config.get_level("perf_loop_idiom_style") == LintLevel.Warn).to_equal(true)
```

</details>

### remaining lowering shapes for caller propagation

<details>
<summary>Advanced: lowers fixed loops, else branches, callbacks and a bare return</summary>

#### lowers fixed loops, else branches, callbacks and a bare return

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Analyse functions that use a literal loop, if and else, a callback parameter and a bare return
   - Expected: shapes.callback_cost_parameters equals `["f"]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 26 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-C07
step("Analyse functions that use a literal loop, if and else, a callback parameter and a bare return")
val src = [
    "fn shapes(items: [i64], flag: bool, f: fn(i64) -> i64) -> i64:",
    "    var total = 0",
    "    for i in [1, 2, 3]:",
    "        total = total + i",
    "    if flag:",
    "        total = total + 1",
    "    else:",
    "        total = total - 1",
    "    for item in items:",
    "        total = total + f(item)",
    "    total",
    "",
    "fn stop_early(items: [i64], flag: bool):",
    "    for item in items:",
    "        if flag:",
    "            return",
    ""
].join("\n")
val result = pw_propagate(src, default_perf_summarizer_config_v1(), None)
expect(pw_work_bound(result, "shapes")).to_contain("items.length")
expect(pw_work_bound(result, "stop_early")).to_contain("items.length")
val shapes = result.snapshot.propagation.summaries["shapes"]
expect(shapes.callback_cost_parameters).to_equal(["f"])
```

</details>


</details>

#### ignores arguments beyond the parameter list of the helper

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Call the two-parameter helper with three arguments


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-C07
step("Call the two-parameter helper with three arguments")
val src = pw_helper_src() + "\n" + [
    "fn extra_caller(keys: [i64], rows: [i64]) -> i64:",
    "    var total = 0",
    "    for key in keys:",
    "        total = total + count_matches(rows, key, 1)",
    "    total",
    ""
].join("\n")
val bound = pw_work_bound(pw_propagate(src, default_perf_summarizer_config_v1(), None), "extra_caller")
expect(bound).to_contain("rows.length")
```

</details>

#### keeps a call a unit step when one function is summarized alone

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Summarize each caller on its own, with no helper summaries
   - Expected: bound.rendered_expression does not contain `rows.length`


<details>
<summary>Executable SSpec</summary>

Runnable source: 24 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-C07
step("Summarize each caller on its own, with no helper summaries")
val src = pw_helper_src() + "\n" + [
    "fn cond_caller(keys: [i64], rows: [i64]) -> i64:",
    "    var hits = 0",
    "    for key in keys:",
    "        if count_matches(rows, key) > 0:",
    "            hits = hits + 1",
    "    hits",
    "",
    "fn return_caller(keys: [i64], rows: [i64]) -> i64:",
    "    for key in keys:",
    "        return count_matches(rows, key)",
    "    0",
    ""
].join("\n")
for mf in pw_module_functions("pw_module.spl", src):
    if mf.function.name != "count_matches":
        val alone = summarize_hir_function_v1(
            mf.function, "pw_module.spl", "rev-alone", default_perf_lint_registry_v1(),
            {}, default_perf_summarizer_config_v1())
        val bound = find_resource_bound_v1(alone.summary, PerfResourceDimension.Work).unwrap()
        expect(bound.rendered_expression).to_contain("keys.length")
        expect(bound.rendered_expression.contains("rows.length")).to_equal(false)
```

</details>

#### treats a function added since the last analysis as new

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Analyse two functions, then analyse again with a third one appended
   - Expected: perf_last_module_recomputed_ids_v1() equals `["unrelated"]`
   - Expected: perf_last_module_reused_ids_v1().len() equals `2)  # oracle: the helper and the caller are unchanged`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-I04
step("Analyse two functions, then analyse again with a third one appended")
clear_perf_module_snapshots_v1()
val two = pw_helper_src() + "\n" + pw_caller_src()
val _first = collect_perf_profile_findings_v1("pw_added.spl", two, PerfLintProfile.Perf)
val _second = collect_perf_profile_findings_v1("pw_added.spl", two + "\n" + pw_unrelated_src("1"), PerfLintProfile.Perf)
expect(perf_last_module_recomputed_ids_v1()).to_equal(["unrelated"])
expect(perf_last_module_reused_ids_v1().len()).to_equal(2)  # oracle: the helper and the caller are unchanged
```

</details>

#### moves the lines of a caller that is declared before its helper

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Analyse caller-then-helper source, insert one comment line on top, analyse again
   - Expected: cost.primary_span.line equals `2)  # oracle: the caller moved from line 1 to line 2`
   - Expected: pw_cause_line(cost, "outer_loop") equals `10)  # oracle: the helper loop moved from line 9 to line 10`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-I04
step("Analyse caller-then-helper source, insert one comment line on top, analyse again")
clear_perf_module_snapshots_v1()
val src = pw_caller_src() + "\n" + pw_helper_src()
val _first = collect_perf_profile_findings_v1("pw_order.spl", src, PerfLintProfile.Perf)
val second = collect_perf_profile_findings_v1("pw_order.spl", "# note\n" + src, PerfLintProfile.Perf)
val cost = pw_cost_finding(second).unwrap()
expect(cost.primary_span.line).to_equal(2)  # oracle: the caller moved from line 1 to line 2
expect(pw_cause_line(cost, "outer_loop")).to_equal(10)  # oracle: the helper loop moved from line 9 to line 10
```

</details>

#### charges a helper call that is the condition of a plain if

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Build an if whose condition calls the helper, with an else block
- Build an if whose condition is a plain variable, without an else block
   - Expected: pw_bound_with_body(plain, default_perf_lint_registry_v1()) does not contain `pool.length`
- Summarize the function with the helper-call condition alone
   - Expected: bound.rendered_expression does not contain `pool.length`


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-C07
step("Build an if whose condition calls the helper, with an else block")
val with_else = pw_node(HirExprKind.If(pw_helper_call(), pw_empty_block(), Some(pw_empty_block())), pw_int_type())
expect(pw_bound_with_body(with_else, default_perf_lint_registry_v1())).to_contain("pool.length")
step("Build an if whose condition is a plain variable, without an else block")
val plain = pw_node(HirExprKind.If(pw_var(904, "flag", pw_int_type()), pw_empty_block(), None), pw_int_type())
expect(pw_bound_with_body(plain, default_perf_lint_registry_v1()).contains("pool.length")).to_equal(false)
step("Summarize the function with the helper-call condition alone")
for mf in pw_functions_with_body(with_else):
    if mf.function.name == "unrelated":
        val alone = summarize_hir_function_v1(
            mf.function, "pw_module.spl", "rev-alone", default_perf_lint_registry_v1(),
            {}, default_perf_summarizer_config_v1())
        val bound = find_resource_bound_v1(alone.summary, PerfResourceDimension.Work).unwrap()
        expect(bound.rendered_expression.contains("pool.length")).to_equal(false)
```

</details>

#### charges a registered linear method by its receiver and rejects a mismatched one

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Resolve Array.contains against a matching registry row
- Resolve it against a row that declares two arguments
- Resolve it on a receiver that is not an array
- Resolve it against a registry that has no row for the method: the array fallback charges the receiver
- Resolve it against a registry that holds an invalid row: the same fallback applies


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-C07
step("Resolve Array.contains against a matching registry row")
expect(pw_bound_with_body(pw_contains_call(pw_array_type()), pw_registry(300, 1))).to_contain("pool.length")
step("Resolve it against a row that declares two arguments")
expect(pw_bound_with_body(pw_contains_call(pw_array_type()), pw_registry(300, 2))).to_contain("unknown(method_contract_mismatch_contains)")
step("Resolve it on a receiver that is not an array")
expect(pw_bound_with_body(pw_contains_call(pw_int_type()), pw_registry(300, 1))).to_contain("unknown(method_contract_mismatch_contains)")
step("Resolve it against a registry that has no row for the method: the array fallback charges the receiver")
expect(pw_bound_with_body(pw_contains_call(pw_array_type()), pw_registry(301, 1))).to_contain("pool.length")
step("Resolve it against a registry that holds an invalid row: the same fallback applies")
expect(pw_bound_with_body(pw_contains_call(pw_array_type()), pw_registry(-1, 1))).to_contain("pool.length")
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 28 |
| Active scenarios | 28 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>
