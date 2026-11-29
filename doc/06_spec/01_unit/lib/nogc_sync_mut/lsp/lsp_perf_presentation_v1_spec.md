# LSP performance presentation: capability negotiation, kind mapping, hover and provenance

> The editor-facing half of the performance analysis. A client announces what it

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 24 | 24 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# LSP performance presentation: capability negotiation, kind mapping, hover and provenance

The editor-facing half of the performance analysis. A client announces what it

## At a Glance

| Field | Value |
|-------|-------|
| Category | Standard Library |
| Status | Active |
| Source | `test/01_unit/lib/nogc_sync_mut/lsp/lsp_perf_presentation_v1_spec.spl` |
| Updated | 2026-11-28 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience

The editor-facing half of the performance analysis. A client announces what it
can do in `initialize`; the server must read that honestly, fall back to safe
defaults when the announcement is missing or broken, and never promise a
deferred `edit` the client cannot resolve. The same module maps PERF rule codes
onto LSP code-action kinds, renders the symbolic cost hover as Markdown inside
a Hover JSON object, and renders the caller-to-callee chain as
`relatedInformation` with 0-based positions.

Audience: LSP maintainers and anyone debugging why an editor shows (or hides)
a performance quick fix. Each scenario states the input and the exact output.

## Scenarios

### negotiating client codeAction capabilities

#### falls back to safe defaults for an empty or unparsable initialize body

- empty body, then a body that is not JSON
   - Expected: caps_text(lsp_negotiate_client_code_action_caps_v1("   ")) equals `SAFE`
   - Expected: caps_text(lsp_negotiate_client_code_action_caps_v1("not json {")) equals `SAFE`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PERF-LSP-001
step("empty body, then a body that is not JSON")
expect(caps_text(lsp_negotiate_client_code_action_caps_v1("   "))).to_equal(SAFE)
expect(caps_text(lsp_negotiate_client_code_action_caps_v1("not json {"))).to_equal(SAFE)
```

</details>

#### reads resolveSupport given as a plain boolean

<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val body = caps_json("\{\"resolveSupport\":true,\"disabledSupport\":false\}", "\{\"workspaceEdit\":\{\"documentChanges\":false\}\}")
expect(caps_text(lsp_negotiate_client_code_action_caps_v1(body))).to_equal("resolve=true disabled=false docchanges=false")
```

</details>

#### enables resolve only when the properties list names edit

<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val with_edit = caps_json("\{\"resolveSupport\":\{\"properties\":[\"command\",\"edit\"]\}\}", "\{\}")
val without = caps_json("\{\"resolveSupport\":\{\"properties\":[\"command\"]\}\}", "\{\}")
expect(lsp_negotiate_client_code_action_caps_v1(with_edit).resolve_support).to_equal(true)
expect(lsp_negotiate_client_code_action_caps_v1(without).resolve_support).to_equal(false)
```

</details>

#### keeps defaults when the client states nothing about codeAction or workspace

<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val no_ca = "\{\"params\":\{\"capabilities\":\{\"textDocument\":\{\"hover\":\{\}\}\}\}\}"
expect(caps_text(lsp_negotiate_client_code_action_caps_v1(no_ca))).to_equal(SAFE)
val no_flags = caps_json("\{\"codeActionLiteralSupport\":\{\}\}", "\{\"workspaceEdit\":\{\}\}")
expect(caps_text(lsp_negotiate_client_code_action_caps_v1(no_flags))).to_equal(SAFE)
```

</details>

#### accepts capabilities at the document root when there is no params wrapper

<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val body = "\{\"capabilities\":\{\"textDocument\":\{\"codeAction\":\{\"resolveSupport\":true\}\}\}\}"
expect(lsp_negotiate_client_code_action_caps_v1(body).resolve_support).to_equal(true)
```

</details>

### per-client capability store

#### returns defaults for an unknown client and treats a blank id as the default client

- a blank id and the id default are the same client
   - Expected: caps_text(lsp_get_client_code_action_caps_for_client_v1("default")) equals `resolve=true disabled=false docchanges=false`


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
lsp_clear_client_code_action_caps_for_client_v1("ghost")
expect(caps_text(lsp_get_client_code_action_caps_for_client_v1("ghost"))).to_equal(SAFE)
step("a blank id and the id default are the same client")
lsp_set_client_code_action_caps_for_client_v1("   ", caps(true, false, false))
expect(caps_text(lsp_get_client_code_action_caps_for_client_v1("default"))).to_equal("resolve=true disabled=false docchanges=false")
lsp_clear_client_code_action_caps_for_client_v1("default")
```

</details>

#### replaces an entry for the same client and clears only that client

<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
lsp_set_client_code_action_caps_for_client_v1("a", caps(true, true, true))
lsp_set_client_code_action_caps_for_client_v1("b", caps(true, false, true))
lsp_set_client_code_action_caps_for_client_v1("a", caps(false, true, true))
expect(lsp_get_client_code_action_caps_for_client_v1("a").resolve_support).to_equal(false)
lsp_clear_client_code_action_caps_for_client_v1("a")
expect(lsp_get_client_code_action_caps_for_client_v1("b").disabled_support).to_equal(false)
lsp_clear_client_code_action_caps_for_client_v1("b")
```

</details>

#### evicts the oldest client once 64 are stored

- store 66 distinct clients; the first two are gone, the last remains
   - Expected: lsp_get_client_code_action_caps_for_client_v1("c0").resolve_support is false
   - Expected: lsp_get_client_code_action_caps_for_client_v1("c1").resolve_support is false
   - Expected: lsp_get_client_code_action_caps_for_client_v1("c65").resolve_support is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("store 66 distinct clients; the first two are gone, the last remains")
for i in 0..66:
    lsp_set_client_code_action_caps_for_client_v1("c{i}", caps(true, true, true))
expect(lsp_get_client_code_action_caps_for_client_v1("c0").resolve_support).to_equal(false)
expect(lsp_get_client_code_action_caps_for_client_v1("c1").resolve_support).to_equal(false)
expect(lsp_get_client_code_action_caps_for_client_v1("c65").resolve_support).to_equal(true)
for i in 0..66:
    lsp_clear_client_code_action_caps_for_client_v1("c{i}")
```

</details>

### code action kind mapping

#### maps style-only, PERF-STYLE-001 and refactor.rewrite fixes to refactor.rewrite

<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
expect(lsp_perf_code_action_kind_v1("PERF-COST-001", "quickfix", true)).to_equal("refactor.rewrite")
expect(lsp_perf_code_action_kind_v1("PERF-STYLE-001", "quickfix", false)).to_equal("refactor.rewrite")
expect(lsp_perf_code_action_kind_v1("PERF-X", "refactor.rewrite", false)).to_equal("refactor.rewrite")
```

</details>

#### maps a PERF refactor to refactor.rewrite and any other refactor to refactor

<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
expect(lsp_perf_code_action_kind_v1("PERF-FIX-001", "Refactor", false)).to_equal("refactor.rewrite")
expect(lsp_perf_code_action_kind_v1("PERF-FIX-001", "refactor", false)).to_equal("refactor.rewrite")
expect(lsp_perf_code_action_kind_v1("COLL001", "refactor", false)).to_equal("refactor")
```

</details>

#### defaults to quickfix

<details>
<summary>Executable SSpec</summary>

Runnable source: 1 line folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
expect(lsp_perf_code_action_kind_v1("COLL001", "Edit", false)).to_equal("quickfix")
```

</details>

### cost hover

#### renders an anonymous function with unknown cost when status or expression is missing

<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val md = lsp_format_perf_cost_hover_markdown_v1(summary("", "", ""))
expect(md).to_equal("### Performance Cost Summary: `<anonymous>`\n- **Modeled work:** unknown (status: Unknown, model: `default`)")
```

</details>

#### renders defaults for relation and regime when an expression is known

<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val md = lsp_format_perf_cost_hover_markdown_v1(summary("scan", "n * m", "Known"))
expect(md).to_equal("### Performance Cost Summary: `scan`\n- **Modeled work:** `n * m` (UpperBound, WorstCase, status: Known, model: `default`)")
```

</details>

#### keeps every size, contribution and assumption in order

<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
var s = summary("scan", "n * m", "Known")
s.resource = "time"
s.relation = "Exact"
s.regime = "Average"
s.model_id = "unit-cost"
s.sizes = [LspPerfSizeBindingV1(symbol: "n", definition: "items.len()"), LspPerfSizeBindingV1(symbol: "m", definition: "keys.len()")]
s.contributions = ["loop A: n", "loop B: m"]
s.assumptions = ["no aliasing", "sorted input"]
val lines = lsp_format_perf_cost_hover_markdown_v1(s).split("\n")
expect(lines.len()).to_equal(5)
expect(lines[1]).to_equal("- **Sizes:** n = items.len(), m = keys.len()")
expect(lines[2]).to_equal("- **Modeled time:** `n * m` (Exact, Average, status: Known, model: `unit-cost`)")
expect(lines[3]).to_equal("- **Contributions:** loop A: n; loop B: m")
expect(lines[4]).to_equal("- **Assumptions:** no aliasing; sorted input")
```

</details>

#### wraps the Markdown in an LSP Hover object with escaped newlines

<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val json = lsp_render_perf_cost_hover_json_v1(summary("f", "n", "Known"))
expect(json.starts_with("\{\"contents\":\{\"kind\":\"markdown\",\"value\":\"### Performance Cost Summary: `f`\\n")).to_equal(true)
expect(json.ends_with("\"\}\}")).to_equal(true)
```

</details>

### hover registry

#### finds a registered summary only for the same client, uri and line

<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
lsp_perf_hover_register_for_client_v1("h", "file:///a.spl", 3, summary("f", "n", "Known"))
expect(lsp_perf_hover_lookup_for_client_v1("h", "file:///a.spl", 3).is_some()).to_equal(true)
expect(lsp_perf_hover_lookup_for_client_v1("h", "file:///a.spl", 4).is_none()).to_equal(true)
expect(lsp_perf_hover_lookup_for_client_v1("h", "file:///b.spl", 3).is_none()).to_equal(true)
expect(lsp_perf_hover_lookup_for_client_v1("other", "file:///a.spl", 3).is_none()).to_equal(true)
lsp_perf_hover_clear_for_client_v1("h", "file:///a.spl")
```

</details>

#### replaces the entry on re-registration and clears per uri

<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
lsp_perf_hover_register_for_client_v1("h", "file:///a.spl", 1, summary("old", "n", "Known"))
lsp_perf_hover_register_for_client_v1("h", "file:///a.spl", 1, summary("new", "n", "Known"))
lsp_perf_hover_register_for_client_v1("h", "file:///b.spl", 1, summary("keep", "n", "Known"))
expect(lsp_perf_hover_lookup_for_client_v1("h", "file:///a.spl", 1).unwrap().function_id).to_equal("new")
lsp_perf_hover_clear_for_client_v1("h", "file:///a.spl")
expect(lsp_perf_hover_lookup_for_client_v1("h", "file:///a.spl", 1).is_none()).to_equal(true)
expect(lsp_perf_hover_lookup_for_client_v1("h", "file:///b.spl", 1).is_some()).to_equal(true)
lsp_perf_hover_clear_for_client_v1("h", "file:///b.spl")
```

</details>

#### evicts the oldest entry once 128 are stored

- register 130 lines; lines 0 and 1 are evicted, line 129 remains
   - Expected: lsp_perf_hover_lookup_for_client_v1("big", "file:///z.spl", 0).is_none() is true
   - Expected: lsp_perf_hover_lookup_for_client_v1("big", "file:///z.spl", 1).is_none() is true
   - Expected: lsp_perf_hover_lookup_for_client_v1("big", "file:///z.spl", 129).is_some() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("register 130 lines; lines 0 and 1 are evicted, line 129 remains")
for i in 0..130:
    lsp_perf_hover_register_for_client_v1("big", "file:///z.spl", i, summary("f", "n", "Known"))
expect(lsp_perf_hover_lookup_for_client_v1("big", "file:///z.spl", 0).is_none()).to_equal(true)
expect(lsp_perf_hover_lookup_for_client_v1("big", "file:///z.spl", 1).is_none()).to_equal(true)
expect(lsp_perf_hover_lookup_for_client_v1("big", "file:///z.spl", 129).is_some()).to_equal(true)
lsp_perf_hover_clear_for_client_v1("big", "file:///z.spl")
```

</details>

### provenance as relatedInformation

#### converts 1-based spans to 0-based ranges and labels each step with its role

<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val chain = [LspPerfProvenanceSpanV1(node_id: "n1", role: "caller", file: "src/a.spl", line: 10, col: 5,
    end_line: 12, end_col: 9, summary_line: "calls scan")]
expect(lsp_render_perf_related_information_json_v1(chain)).to_equal(
    "[\{\"location\":\{\"uri\":\"file:///src/a.spl\",\"range\":\{\"start\":\{\"line\":9,\"character\":4\},\"end\":\{\"line\":11,\"character\":8\}\}\},\"message\":\"[caller] calls scan\"\}]")
```

</details>

#### defaults a missing span to line 0 column 0 with a one-column range and keeps ready URIs

- line 0 / col 0 mean unknown; a file:// uri and a rooted path are not re-prefixed wrongly


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("line 0 / col 0 mean unknown; a file:// uri and a rooted path are not re-prefixed wrongly")
val chain = [LspPerfProvenanceSpanV1(node_id: "n", role: "", file: "file:///x.spl", line: 0, col: 0, end_line: 0, end_col: 0, summary_line: "s"),
    LspPerfProvenanceSpanV1(node_id: "m", role: "callee", file: "/abs/y.spl", line: 2, col: 1, end_line: 0, end_col: 0, summary_line: "t")]
val json = lsp_render_perf_related_information_json_v1(chain)
expect(json).to_contain("\"uri\":\"file:///x.spl\",\"range\":\{\"start\":\{\"line\":0,\"character\":0\},\"end\":\{\"line\":0,\"character\":1\}\}\},\"message\":\"s\"")
expect(json).to_contain("\"uri\":\"file:///abs/y.spl\",\"range\":\{\"start\":\{\"line\":1,\"character\":0\},\"end\":\{\"line\":1,\"character\":1\}\}\},\"message\":\"[callee] t\"")
```

</details>

#### turns Windows backslashes into a URI path and renders an empty chain as []

<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val chain = [LspPerfProvenanceSpanV1(node_id: "n", role: "r", file: "C:\\dev\\a.spl", line: 1, col: 1, end_line: 1, end_col: 2, summary_line: "w")]
expect(lsp_render_perf_related_information_json_v1(chain)).to_contain("\"uri\":\"file:///C:/dev/a.spl\"")
expect(lsp_render_perf_related_information_json_v1([])).to_equal("[]")
```

</details>

### isolation and partial inputs

#### reads workspace capabilities from a client that sends no textDocument section

<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val body = "\{\"params\":\{\"capabilities\":\{\"workspace\":\{\"workspaceEdit\":\{\"documentChanges\":false\}\}\}\}\}"
expect(caps_text(lsp_negotiate_client_code_action_caps_v1(body))).to_equal("resolve=false disabled=true docchanges=false")
```

</details>

#### reports unknown cost for a known status when the expression is blank

<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val md = lsp_format_perf_cost_hover_markdown_v1(summary("g", "  ", "Known"))
expect(md).to_contain("**Modeled work:** unknown (status: Known, model: `default`)")
```

</details>

#### keeps another client's hover for the same uri and line on register and on clear

<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
lsp_perf_hover_register_for_client_v1("p", "file:///s.spl", 7, summary("p-fn", "n", "Known"))
lsp_perf_hover_register_for_client_v1("q", "file:///s.spl", 7, summary("q-fn", "n", "Known"))
expect(lsp_perf_hover_lookup_for_client_v1("p", "file:///s.spl", 7).unwrap().function_id).to_equal("p-fn")
lsp_perf_hover_clear_for_client_v1("q", "file:///s.spl")
expect(lsp_perf_hover_lookup_for_client_v1("q", "file:///s.spl", 7).is_none()).to_equal(true)
expect(lsp_perf_hover_lookup_for_client_v1("p", "file:///s.spl", 7).is_some()).to_equal(true)
lsp_perf_hover_clear_for_client_v1("p", "file:///s.spl")
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 24 |
| Active scenarios | 24 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-PERF-LSP-001`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `30e66961e7db5367ea5da0b434835d34455656fc8fbaf7b8c1e9796f7f327981`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `30e66961e7db5367ea5da0b434835d34455656fc8fbaf7b8c1e9796f7f327981`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `30e66961e7db5367ea5da0b434835d34455656fc8fbaf7b8c1e9796f7f327981`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **82/100**; effective score: **82/100**; blockers: **0**.

SSpec documentization score: 82/100
source: 01_unit/lib/nogc_sync_mut/lsp/lsp_perf_presentation_v1_spec.spl
mirror: doc/06_spec/01_unit/lib/nogc_sync_mut/lsp/lsp_perf_presentation_v1_spec.md (current)
findings: 12 blockers: 0
  narrative=100 structure=60 oracle=90
  traceability=100 evidence=70 coverage=100 maintainability=45
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
01_unit/lib/nogc_sync_mut/lsp/lsp_perf_presentation_v1_spec.spl:1:1: advice SSDOC-MNT-001 [maintainability] (-15): multiple scenarios form a flat, unfolded presentation
  why: Long flat dumps obscure the primary workflow.
  improve: Group secondary detail and keep the primary workflow visible.
01_unit/lib/nogc_sync_mut/lsp/lsp_perf_presentation_v1_spec.spl:1:1: advice SSDOC-MNT-007 [maintainability] (-10): research, plan, architecture, or design metadata links are incomplete
  why: Reviewers need selected lifecycle evidence, not inferred project state.
  improve: Link the selected lifecycle artifacts or configure a reasoned scope suppression.
01_unit/lib/nogc_sync_mut/lsp/lsp_perf_presentation_v1_spec.spl:1:1: advice SSDOC-ORA-003 [oracle] (-10): 1 unexplained numeric expected value(s)
  why: Reviewers need to know why a magic expected value is authoritative.
  improve: Name the authoritative expected value or add a '# oracle:' explanation.
01_unit/lib/nogc_sync_mut/lsp/lsp_perf_presentation_v1_spec.spl:38:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'falls back to safe defaults for an empty or unparsable initialize body' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/lib/nogc_sync_mut/lsp/lsp_perf_presentation_v1_spec.spl:44:1: warning SSDOC-BEH-001 [structure] (-10): scenario 'reads resolveSupport given as a plain boolean' has no visible step flow
  why: Ordered visible actions make the manual operable.
  improve: Add ordered step("...") calls for meaningful actions.
01_unit/lib/nogc_sync_mut/lsp/lsp_perf_presentation_v1_spec.spl:48:1: warning SSDOC-BEH-001 [structure] (-10): scenario 'enables resolve only when the properties list names edit' has no visible step flow
  why: Ordered visible actions make the manual operable.
  improve: Add ordered step("...") calls for meaningful actions.
01_unit/lib/nogc_sync_mut/lsp/lsp_perf_presentation_v1_spec.spl:54:1: warning SSDOC-BEH-001 [structure] (-10): scenario 'keeps defaults when the client states nothing about codeAction or workspace' has no visible step flow
  why: Ordered visible actions make the manual operable.
  improve: Add ordered step("...") calls for meaningful actions.
01_unit/lib/nogc_sync_mut/lsp/lsp_perf_presentation_v1_spec.spl:60:1: warning SSDOC-BEH-001 [structure] (-10): scenario 'accepts capabilities at the document root when there is no params wrapper' has no visible step flow
  why: Ordered visible actions make the manual operable.
  improve: Add ordered step("...") calls for meaningful actions.
01_unit/lib/nogc_sync_mut/lsp/lsp_perf_presentation_v1_spec.spl:65:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'returns defaults for an unknown client and treats a blank id as the default client' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/lib/nogc_sync_mut/lsp/lsp_perf_presentation_v1_spec.spl:82:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'evicts the oldest client once 64 are stored' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
doc/06_spec/01_unit/lib/nogc_sync_mut/lsp/lsp_perf_presentation_v1_spec.md:1:1: advice SSDOC-MNT-005 [maintainability] (-10): generated manual lacks verification or troubleshooting guidance
  why: Operators need recovery and evidence interpretation guidance.
  improve: Author verification and recovery facts in SSpec and regenerate.
doc/06_spec/01_unit/lib/nogc_sync_mut/lsp/lsp_perf_presentation_v1_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, primary workflow, evidence, unsupported/limitations, recovery/troubleshooting
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
