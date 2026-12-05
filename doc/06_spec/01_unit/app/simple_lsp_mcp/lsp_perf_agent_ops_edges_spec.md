# MCP performance agent operations: refusals, stale guards and dispatch edges

> The sibling parity spec walks the happy path of the eight agent operations.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 57 | 57 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# MCP performance agent operations: refusals, stale guards and dispatch edges

The sibling parity spec walks the happy path of the eight agent operations.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Source | `test/01_unit/app/simple_lsp_mcp/lsp_perf_agent_ops_edges_spec.spl` |
| Updated | 2026-11-28 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience

The sibling parity spec walks the happy path of the eight agent operations.
This spec pins the other half of the contract: what an agent is told when it
asks for something unknown, something stale, something blocked, or something
that needs a human. The rule being protected is that no operation ever edits
on a guess. A fix applies only when the snapshot hash, the semantic
fingerprint, the span text and the review gate all agree, and every refusal
names its reason in a stable `status`.

Audience: maintainers of the `simple_lsp_mcp` tool surface and agent authors
who must branch on `status`. Each scenario registers its own snapshot, so the
module-level stores are reset first and the order of scenarios does not matter.

## Scenarios

### registering snapshots

#### refuses a body that is not an admitted batch and stores nothing

- garbage JSON is not a DiagnosticBatchV1
   - Expected: lsp_perf_agent_register_snapshot_v1(FILE, 1, SRC, "", SEM, "not a batch") is false
   - Expected: status_of(explain_diagnostic("D-STYLE")) equals `not_found`


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PERF-MCP-001
lsp_perf_agent_reset_v1()
step("garbage JSON is not a DiagnosticBatchV1")
expect(lsp_perf_agent_register_snapshot_v1(FILE, 1, SRC, "", SEM, "not a batch")).to_equal(false)
expect(status_of(explain_diagnostic("D-STYLE"))).to_equal("not_found")
```

</details>

#### derives the snapshot hash from the source when none is given and replaces the same file

<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
lsp_perf_agent_reset_v1()
val snap = lsp_snapshot_hash_for_text_v1(SRC)
expect(lsp_perf_agent_register_snapshot_v1(FILE, 1, SRC, "", SEM, standard_batch(snap))).to_equal(true)
expect(lsp_perf_agent_register_snapshot_v1(FILE, 2, SRC, snap, SEM, standard_batch(snap))).to_equal(true)
expect(preview_fix("A-SAFE")).to_contain("\"action_id\":\"A-SAFE\"")
expect(list_fix_candidates(FILE)).to_contain("\"expected_version\":2")
```

</details>

#### keeps only the 64 most recent files

<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
lsp_perf_agent_reset_v1()
val h = lsp_snapshot_hash_for_text_v1(SRC)
for i in 0..66:
    expect(lsp_perf_agent_register_snapshot_v1("f{i}.spl", 1, SRC, h, SEM, batch_for("f{i}.spl", h, []))).to_equal(true)
val snap = lsp_snapshot_hash_for_text_v1(SRC)
expect(lsp_perf_agent_register_snapshot_v1(FILE, 1, SRC, snap, SEM, standard_batch(snap))).to_equal(true)
expect(status_of(explain_diagnostic("D-STYLE"))).to_equal("ok")
```

</details>

### CLI parity rows

#### projects rule, normalized severity and applicability for each diagnostic

<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val json = "\{\"diagnostics\":[" +
    "\{\"code\":\"R1\",\"severity\":\"1\",\"fixes\":[\{\"applicability\":\"VerifiedSafe\",\"confidence\":\"safe\",\"disabled_reason\":null\}]\}," +
    "\{\"diagnostic\":\{\"rule\":\"R2\",\"severity\":\"Warn\"\}\}," +
    "\{\"code\":\"R3\",\"severity\":\"Information\",\"fixes\":[]\}," +
    "\{\"code\":\"R4\",\"severity\":\"help\"\}," +
    "\{\"code\":\"R5\",\"severity\":\"weird\",\"fixes\":[\{\"applicability\":\"ReviewRequired\",\"disabled_reason\":\"blocked\"\}]\}]\}"
val rows = lsp_perf_cli_batch_parity_rows_v1(json)
expect(rows.len()).to_equal(5)
expect(rows[0]).to_equal("R1|error|VerifiedSafe")
expect(rows[1]).to_equal("R2|warning|Unavailable")
expect(rows[2]).to_equal("R3|info|Unavailable")
expect(rows[3]).to_equal("R4|hint|Unavailable")
expect(rows[4]).to_equal("R5|error|Unavailable")
```

</details>

#### keeps an escaped quote and a brace inside a string from ending the object

- the message holds an escaped quote followed by a closing brace; the code after it must still be read
   - Expected: rows.len() equals `1`
   - Expected: rows[0] equals `R9|warning|Unavailable`


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("the message holds an escaped quote followed by a closing brace; the code after it must still be read")
val json = "\{\"diagnostics\":[\{\"message\":\"x\\\"\}y\\\\\",\"code\":\"R9\",\"severity\":\"warn\"\}]\}"
val rows = lsp_perf_cli_batch_parity_rows_v1(json)
expect(rows.len()).to_equal(1)
expect(rows[0]).to_equal("R9|warning|Unavailable")
```

</details>

#### returns no rows when the diagnostics field is missing or not an array

<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
expect(lsp_perf_cli_batch_parity_rows_v1("\{\"other\":1\}").len()).to_equal(0)
expect(lsp_perf_cli_batch_parity_rows_v1("\{\"diagnostics\":\{\}\}").len()).to_equal(0)
```

</details>

### explain_diagnostic

#### explains by diagnostic id with cost and its fix candidates, and by rule code

<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
fresh()
val by_id = explain_diagnostic("D-COST")
expect(by_id).to_contain("\"rule\":\"PERF-COST-001\"")
expect(by_id).to_contain("\"expression\":\"n*m\"")
expect(by_id).to_contain("\"action_id\":\"A-REVIEW\"")
expect(explain_diagnostic("PERF-COST-001")).to_contain("\"diagnostic_id\":\"D-COST\"")
```

</details>

#### omits cost for a diagnostic without one and shows a blocked fix's reason

<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
fresh()
expect(explain_diagnostic("D-STYLE")).to_contain("Equivalent collection refactor available")
expect(explain_diagnostic("D-BLOCK")).to_contain("\"disabled_reason\":\"S03 aliasing\"")
```

</details>

#### gives a rationale for a known rule with no diagnostic, and not_found otherwise

<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
lsp_perf_agent_reset_v1()
for rule in ["PERF-STYLE-001", "PERF-COST-001", "PERF-COST-002", "PERF-ALLOC-001", "PERF-ALG-001",
        "PERF-CONTRACT-001", "PERF-CONTRACT-002", "PERF-ANALYSIS-001", "PERF-FIX-001"]:
    expect(status_of(explain_diagnostic(rule))).to_equal("ok")
expect(explain_diagnostic("PERF-UNKNOWN-9")).to_contain("Diagnostic emitted by canonical Simple check/lint batch.")
expect(status_of(explain_diagnostic("nope"))).to_equal("not_found")
```

</details>

### cost summary and contributions

#### returns the summary for a symbol and accepts the semantic revision or the snapshot hash

<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val snap = fresh()
expect(status_of(get_cost_summary("count_for_all", ""))).to_equal("Complete")
expect(status_of(get_cost_summary("count_for_all", SEM))).to_equal("Complete")
expect(status_of(get_cost_summary("count_for_all", snap))).to_equal("Complete")
```

</details>

#### reports a stale revision with the active one

<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
fresh()
val stale = get_cost_summary("count_for_all", "old-rev")
expect(status_of(stale)).to_equal("stale_revision")
expect(stale).to_contain("\"active_revision\":\"sem-v1\"")
expect(status_of(get_cost_contributions("count_for_all", "old-rev"))).to_equal("stale_revision")
```

</details>

#### uses the live fingerprint after a callee change

<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
fresh()
lsp_perf_agent_set_semantic_fingerprint_v1(FILE, "sem-v2")
expect(status_of(get_cost_summary("count_for_all", SEM))).to_equal("stale_revision")
expect(get_cost_summary("count_for_all", "sem-v2")).to_contain("\"semantic_revision\":\"sem-v2\"")
```

</details>

#### says Unknown or not_found for a missing or empty symbol

<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
fresh()
expect(status_of(get_cost_summary("ghost", ""))).to_equal("Unknown")
expect(status_of(get_cost_summary("", ""))).to_equal("Unknown")
val none = get_cost_contributions("ghost", "")
expect(status_of(none)).to_equal("not_found")
expect(none).to_contain("\"contributions\":[]")
```

</details>

#### lists the cause chain for a symbol

<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
fresh()
val ok = get_cost_contributions("count_for_all", SEM)
expect(status_of(ok)).to_equal("ok")
expect(ok).to_contain("outer loop")
expect(ok).to_contain("\"total_cost\"")
```

</details>

### listing candidates

#### lists every ranked fix of a registered file, blocked ones included

<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
fresh()
val all = list_fix_candidates(FILE)
expect(all).to_contain("A-SAFE")
expect(all).to_contain("A-REVIEW")
expect(all).to_contain("A-BLOCKED")
expect(all).to_contain("\"lsp_kind\":\"refactor.rewrite\"")
expect(all).to_contain("\"lsp_kind\":\"quickfix\"")
expect(all).to_contain("\"disabled_reason\":\"S03 aliasing\"")
```

</details>

#### filters by diagnostic id or rule code and returns an empty list for an unknown key

<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
fresh()
expect(list_fix_candidates("D-COST")).to_contain("A-REVIEW")
expect(list_fix_candidates("PERF-FIX-001")).to_contain("A-BLOCKED")
expect(list_fix_candidates("nothing-here")).to_contain("\"candidates\":[]")
```

</details>

### resolving fixes

#### does not know an unregistered action

<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
fresh()
expect(status_of(resolve_fix("A-NONE", ""))).to_equal("not_found")
```

</details>

#### names a blocked fix as disabled

<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
fresh()
val r = resolve_fix("A-BLOCKED", "")
expect(status_of(r)).to_equal("disabled")
expect(r).to_contain("S03 aliasing")
```

</details>

#### refuses a wrong revision and accepts the hash or the version number

<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val snap = fresh()
expect(status_of(resolve_fix("A-SAFE", "wrong"))).to_equal("stale_revision")
expect(status_of(resolve_fix("A-SAFE", snap))).to_equal("resolved")
expect(status_of(resolve_fix("A-SAFE", "1"))).to_equal("resolved")
expect(status_of(resolve_fix("A-SAFE", ""))).to_equal("resolved")
```

</details>

#### refuses when the live semantic fingerprint no longer matches the fix

<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
fresh()
lsp_perf_agent_set_semantic_fingerprint_v1(FILE, "sem-v2")
expect(status_of(resolve_fix("A-SAFE", ""))).to_equal("stale_semantic_fingerprint")
```

</details>

### previewing fixes

#### does not know an unregistered action

<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
fresh()
expect(status_of(preview_fix("A-NONE"))).to_equal("not_found")
```

</details>

#### states the cost claim honestly per fix kind

<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
fresh()
expect(preview_fix("A-SAFE")).to_contain("\"cost_delta_claim\":\"unchanged\"")
expect(preview_fix("A-REVIEW")).to_contain("\"cost_delta_claim\":\"algorithm_dependent_under_assumptions\"")
val blocked = preview_fix("A-BLOCKED")
expect(blocked).to_contain("\"cost_delta_claim\":\"not_established\"")
expect(blocked).to_contain("\"disabled_reason\":\"S03 aliasing\"")
```

</details>

### applying fixes

#### does not know an unregistered action

<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
fresh()
expect(status_of(apply_fix("A-NONE", "", false))).to_equal("not_found")
```

</details>

#### never applies a blocked fix

<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
fresh()
expect(status_of(apply_fix("A-BLOCKED", "", true))).to_equal("disabled_candidate")
```

</details>

#### needs explicit review authorization for a ReviewRequired fix

<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
fresh()
expect(status_of(apply_fix("A-REVIEW", "", false))).to_equal("review_required")
expect(status_of(apply_fix("A-REVIEW", "", true))).to_equal("applied")
```

</details>

#### refuses a stale revision and a changed semantic fingerprint without editing

- the snapshot is untouched, so restoring the fingerprint makes the same fix apply
   - Expected: status_of(apply_fix("A-SAFE", "", false)) equals `applied`


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
fresh()
expect(status_of(apply_fix("A-SAFE", "wrong", false))).to_equal("stale_revision")
lsp_perf_agent_set_semantic_fingerprint_v1(FILE, "sem-v2")
expect(status_of(apply_fix("A-SAFE", "", false))).to_equal("stale_semantic_fingerprint")
step("the snapshot is untouched, so restoring the fingerprint makes the same fix apply")
lsp_perf_agent_set_semantic_fingerprint_v1(FILE, SEM)
expect(status_of(apply_fix("A-SAFE", "", false))).to_equal("applied")
```

</details>

#### applies a span edit, bumps the version and invalidates the old revision

- the same action now refers to a snapshot that moved on
   - Expected: status_of(apply_fix("A-SAFE", snap, false)) equals `stale_revision`


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val snap = fresh()
val done = apply_fix("A-SAFE", snap, false)
expect(status_of(done)).to_equal("applied")
expect(done).to_contain("\"after_version\":2")
expect(done).to_contain("\"before_snapshot_hash\":\"" + snap + "\"")
step("the same action now refers to a snapshot that moved on")
expect(status_of(apply_fix("A-SAFE", snap, false))).to_equal("stale_revision")
```

</details>

#### refuses a span whose text is not the expected text

<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
lsp_perf_agent_reset_v1()
val snap = lsp_snapshot_hash_for_text_v1(SRC)
val bad = batch(snap, [diag("D1", "", "PERF-STYLE-001", "hint", false,
    [fix("A-BADSPAN", "PERF-STYLE-001", "Refactor", "VerifiedSafe", "", OLD, 0, OLD.byte_len())])])
expect(lsp_perf_agent_register_snapshot_v1(FILE, 1, SRC, snap, SEM, bad)).to_equal(true)
expect(status_of(apply_fix("A-BADSPAN", "", false))).to_equal("precondition_mismatch")
```

</details>

#### falls back to replacing the expected text when the fix has no span

<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
lsp_perf_agent_reset_v1()
val snap = lsp_snapshot_hash_for_text_v1(SRC)
val nospan = batch(snap, [diag("D1", "", "PERF-STYLE-001", "hint", false,
    [fix("A-NOSPAN", "PERF-STYLE-001", "Refactor", "VerifiedSafe", "", OLD, 0, -1),
     fix("A-LOST", "PERF-STYLE-001", "Refactor", "VerifiedSafe", "", "text not in source", 0, -1)])])
expect(lsp_perf_agent_register_snapshot_v1(FILE, 1, SRC, snap, SEM, nospan)).to_equal(true)
expect(status_of(apply_fix("A-LOST", "", false))).to_equal("precondition_mismatch")
expect(status_of(apply_fix("A-NOSPAN", "", false))).to_equal("applied")
```

</details>

#### keeps only the 64 most recent change receipts

- receipt 1 was dropped to make room, the latest one is still known
   - Expected: status_of(validate_fix(first_change)) equals `unknown_change`
   - Expected: status_of(validate_fix("perf-change-65")) equals `validated`


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
lsp_perf_agent_reset_v1()
var first_change = ""
for i in 0..65:
    val snap = lsp_snapshot_hash_for_text_v1(SRC)
    expect(lsp_perf_agent_register_snapshot_v1(FILE, 1, SRC, snap, SEM, standard_batch(snap))).to_equal(true)
    val done = apply_fix("A-SAFE", "", false)
    if i == 0: first_change = lsp_fast_extract_field_v1(done, "change_id")
step("receipt 1 was dropped to make room, the latest one is still known")
expect(status_of(validate_fix(first_change))).to_equal("unknown_change")
expect(status_of(validate_fix("perf-change-65"))).to_equal("validated")
```

</details>

### validating a change

#### does not know a change that was never applied

<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
fresh()
expect(status_of(validate_fix("perf-change-999"))).to_equal("unknown_change")
```

</details>

#### invalidates a change when the file moved on or the fingerprint drifted

- re-registering other content also breaks the receipt's after-hash
   - Expected: lsp_perf_agent_register_snapshot_v1(FILE, 5, SRC + "# edited\n", other, SEM, standard_batch(other)) is true
   - Expected: status_of(validate_fix(change)) equals `invalidated`


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val snap = fresh()
val change = lsp_fast_extract_field_v1(apply_fix("A-SAFE", snap, false), "change_id")
expect(status_of(validate_fix(change))).to_equal("validated")
lsp_perf_agent_set_semantic_fingerprint_v1(FILE, "drifted")
val bad = validate_fix(change)
expect(status_of(bad)).to_equal("invalidated")
expect(bad).to_contain("revert to before_snapshot_hash")
step("re-registering other content also breaks the receipt's after-hash")
lsp_perf_agent_set_semantic_fingerprint_v1(FILE, SEM)
val other = lsp_snapshot_hash_for_text_v1(SRC + "# edited\n")
expect(lsp_perf_agent_register_snapshot_v1(FILE, 5, SRC + "# edited\n", other, SEM, standard_batch(other))).to_equal(true)
expect(status_of(validate_fix(change))).to_equal("invalidated")
```

</details>

### tools/call dispatch

#### answers every operation with structured content

<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val snap = fresh()
val args = obj([pair("diagnostic_id", s("D-COST")), pair("symbol", s("count_for_all")),
    pair("diagnostic_or_range", s(FILE)), pair("action_id", s("A-SAFE")),
    pair("expected_revision", s(snap)), pair("change_id", s("perf-change-1"))])
for tool in ["explain_diagnostic", "get_cost_summary", "get_cost_contributions", "list_fix_candidates",
        "resolve_fix", "preview_fix", "validate_fix"]:
    val resp = lsp_handle_perf_agent_tool_call_v1("7", tool, args)
    expect(resp).to_contain("\"structuredContent\"")
val applied = lsp_handle_perf_agent_tool_call_v1("8", "apply_fix", args)
expect(applied).to_contain("applied")
```

</details>

#### reads the file argument as the listing key and the allow_review_required flag

<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
fresh()
expect(lsp_handle_perf_agent_tool_call_v1("1", "list_fix_candidates", obj([pair("file", s(FILE))]))).to_contain("A-SAFE")
val review = obj([pair("action_id", s("A-REVIEW")), pair("allow_review_required", "true")])
expect(lsp_handle_perf_agent_tool_call_v1("2", "apply_fix", review)).to_contain("applied")
```

</details>

#### reports each missing required argument and an unsupported operation as a tool error

<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
fresh()
for tool in ["explain_diagnostic", "get_cost_summary", "get_cost_contributions", "list_fix_candidates",
        "resolve_fix", "preview_fix", "apply_fix", "validate_fix"]:
    expect(lsp_handle_perf_agent_tool_call_v1("3", tool, "\{\}")).to_contain("Missing required argument")
expect(lsp_handle_perf_agent_tool_call_v1("4", "frobnicate", "\{\}")).to_contain("Unsupported perf agent operation: frobnicate")
```

</details>

### severity names and malformed rows

#### normalizes every accepted severity spelling

- one diagnostic per spelling; each must land on its canonical severity
   - Expected: rows.len() equals `names.len()`
   - Expected: rows[i] equals `R|" + want[i] + "|Unavailable`


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("one diagnostic per spelling; each must land on its canonical severity")
val names = ["error", "Error", "deny", "Deny", "2", "warning", "Warning", "warn", "Warn",
    "3", "info", "Info", "Information", "note", "4", "hint", "Hint", "help"]
var items: [text] = []
for name in names:
    items.push(obj([pair("code", s("R")), pair("severity", s(name))]))
val rows = lsp_perf_cli_batch_parity_rows_v1(obj([pair("diagnostics", arr(items))]))
val want = ["error", "error", "error", "error", "warning", "warning", "warning", "warning", "warning",
    "info", "info", "info", "info", "info", "hint", "hint", "hint", "hint"]
expect(rows.len()).to_equal(names.len())
for i in 0..names.len():
    expect(rows[i]).to_equal("R|" + want[i] + "|Unavailable")
```

</details>

#### ignores a nested diagnostic that is not an object and fixes that are not an array

<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val json = "\{\"diagnostics\":[\{\"code\":\"X\",\"severity\":\"warn\",\"diagnostic\":\"text\",\"fixes\":\"none\"\}]\}"
expect(lsp_perf_cli_batch_parity_rows_v1(json)[0]).to_equal("X|warning|Unavailable")
```

</details>

### cost and cause chain shapes

#### omits status and origin from a cost that has neither

<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
lsp_perf_agent_reset_v1()
val snap = lsp_snapshot_hash_for_text_v1(SRC)
val minimal = batch(snap, [diag_x("D-MIN", "min_fn", "PERF-COST-001", "warning", 2, [])])
expect(lsp_perf_agent_register_snapshot_v1(FILE, 1, SRC, snap, SEM, minimal)).to_equal(true)
val explained = explain_diagnostic("D-MIN")
expect(explained).to_contain("\"model\":\"m1\"")
expect(explained.contains("\"origin\"")).to_equal(false)
expect(status_of(get_cost_summary("min_fn", ""))).to_equal("Complete")
```

</details>

#### lists a cause chain for a diagnostic that carries no total cost

<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
lsp_perf_agent_reset_v1()
val snap = lsp_snapshot_hash_for_text_v1(SRC)
val chain = batch(snap, [diag_x("D-CHAIN", "chain_fn", "PERF-COST-001", "warning", 3, [])])
expect(lsp_perf_agent_register_snapshot_v1(FILE, 1, SRC, snap, SEM, chain)).to_equal(true)
val out = get_cost_contributions("chain_fn", "")
expect(out).to_contain("outer loop")
expect(out.contains("\"total_cost\"")).to_equal(false)
```

</details>

#### answers a symbol query from a diagnostic that names no symbol but has a cost

<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
lsp_perf_agent_reset_v1()
val snap = lsp_snapshot_hash_for_text_v1(SRC)
val anon = batch(snap, [diag_x("D-ANON", "", "PERF-COST-001", "warning", 1, [])])
expect(lsp_perf_agent_register_snapshot_v1(FILE, 1, SRC, snap, SEM, anon)).to_equal(true)
expect(status_of(get_cost_summary("any_symbol", ""))).to_equal("Complete")
expect(status_of(get_cost_contributions("any_symbol", ""))).to_equal("ok")
```

</details>

#### uses the diagnostic fingerprint as the active revision when the snapshot has none

<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
lsp_perf_agent_reset_v1()
val snap = lsp_snapshot_hash_for_text_v1(SRC)
val one = batch(snap, [diag_x("D-FP", "fp_fn", "PERF-COST-001", "warning", 1, [])])
expect(lsp_perf_agent_register_snapshot_v1(FILE, 1, SRC, snap, "", one)).to_equal(true)
expect(get_cost_summary("fp_fn", "anything")).to_contain("\"active_revision\":\"sem-v1\"")
expect(get_cost_summary("fp_fn", "sem-v1")).to_contain("\"semantic_revision\":\"sem-v1\"")
```

</details>

### fix candidate shapes

#### maps fix kinds spelled in lower case and falls back to the diagnostic code when it has no rule

<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
lsp_perf_agent_reset_v1()
val snap = lsp_snapshot_hash_for_text_v1(SRC)
val shapes = batch(snap, [diag("D-SHAPES", "", "COLL001", "hint", false, [
    fix("A-LOW", "PERF-X", "refactor", "VerifiedSafe", "", OLD, 37, 37 + OLD.byte_len()),
    fix("A-REWRITE", "PERF-X", "refactor.rewrite", "VerifiedSafe", "", OLD, 37, 37 + OLD.byte_len()),
    fix("A-NORULE", "", "Edit", "VerifiedSafe", "", OLD, 37, 37 + OLD.byte_len())])])
expect(lsp_perf_agent_register_snapshot_v1(FILE, 1, SRC, snap, SEM, shapes)).to_equal(true)
val listed = list_fix_candidates(FILE)
expect(listed).to_contain("\"action_id\":\"A-LOW\"")
expect(listed).to_contain("\"rule\":\"COLL001\"")
expect(listed).to_contain("\"lsp_kind\":\"quickfix\"")
```

</details>

#### blocks an Unavailable fix that states no reason, and any fix that states one

<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
lsp_perf_agent_reset_v1()
val snap = lsp_snapshot_hash_for_text_v1(SRC)
val shapes = batch(snap, [diag("D-BLK", "", "PERF-FIX-001", "hint", false, [
    fix("A-NOREASON", "PERF-FIX-001", "Refactor", "Unavailable", "", OLD, 37, 37 + OLD.byte_len()),
    fix("A-REASON", "PERF-FIX-001", "Refactor", "VerifiedSafe", "needs review", OLD, 37, 37 + OLD.byte_len())])])
expect(lsp_perf_agent_register_snapshot_v1(FILE, 1, SRC, snap, SEM, shapes)).to_equal(true)
expect(status_of(resolve_fix("A-NOREASON", ""))).to_equal("disabled")
expect(status_of(resolve_fix("A-REASON", ""))).to_equal("disabled")
expect(status_of(apply_fix("A-NOREASON", "", true))).to_equal("disabled_candidate")
expect(status_of(apply_fix("A-REASON", "", true))).to_equal("disabled_candidate")
```

</details>

### applying at the edges of a span

#### ignores a span that extends past the source and uses the expected text instead

<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
lsp_perf_agent_reset_v1()
val snap = lsp_snapshot_hash_for_text_v1(SRC)
val spans = batch(snap, [diag("D-SPAN", "", "PERF-STYLE-001", "hint", false, [
    fix("A-BEYOND", "PERF-STYLE-001", "Refactor", "VerifiedSafe", "", OLD, 37, 99999),
    fix("A-INVERTED", "PERF-STYLE-001", "Refactor", "VerifiedSafe", "", OLD, 50, 40)])])
expect(lsp_perf_agent_register_snapshot_v1(FILE, 1, SRC, snap, SEM, spans)).to_equal(true)
expect(status_of(apply_fix("A-BEYOND", "", false))).to_equal("applied")
```

</details>

#### replaces a span without checking text when the fix states no expected text

<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
lsp_perf_agent_reset_v1()
val snap = lsp_snapshot_hash_for_text_v1(SRC)
val blind = batch(snap, [diag("D-BLIND", "", "PERF-STYLE-001", "hint", false, [
    fix("A-BLIND", "PERF-STYLE-001", "Refactor", "VerifiedSafe", "", "", 37, 37 + OLD.byte_len()),
    fix("A-NOTHING", "PERF-STYLE-001", "Refactor", "VerifiedSafe", "", "", 0, -1)])])
expect(lsp_perf_agent_register_snapshot_v1(FILE, 1, SRC, snap, SEM, blind)).to_equal(true)
expect(status_of(apply_fix("A-NOTHING", "", false))).to_equal("precondition_mismatch")
expect(status_of(apply_fix("A-BLIND", "", false))).to_equal("applied")
```

</details>

#### invalidates a change whose result is empty

<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
lsp_perf_agent_reset_v1()
val snap = lsp_snapshot_hash_for_text_v1(SRC)
val wipe = batch(snap, [diag("D-WIPE", "", "PERF-STYLE-001", "hint", false, [
    fix_x("A-WIPE", "PERF-STYLE-001", "Refactor", "VerifiedSafe", "", "", 0, SRC.byte_len(), SEM, "")])])
expect(lsp_perf_agent_register_snapshot_v1(FILE, 1, SRC, snap, SEM, wipe)).to_equal(true)
val change = lsp_fast_extract_field_v1(apply_fix("A-WIPE", "", false), "change_id")
expect(status_of(validate_fix(change))).to_equal("invalidated")
```

</details>

#### applies and validates a fix that carries no fingerprint when the snapshot has none

<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
lsp_perf_agent_reset_v1()
val snap = lsp_snapshot_hash_for_text_v1(SRC)
val bare = batch(snap, [diag("D-BARE", "", "PERF-STYLE-001", "hint", false, [
    fix_x("A-BARE", "PERF-STYLE-001", "Refactor", "VerifiedSafe", "", OLD, 37, 37 + OLD.byte_len(), "", NEW)])])
expect(lsp_perf_agent_register_snapshot_v1(FILE, 1, SRC, snap, "", bare)).to_equal(true)
expect(status_of(resolve_fix("A-BARE", ""))).to_equal("resolved")
val change = lsp_fast_extract_field_v1(apply_fix("A-BARE", "", false), "change_id")
expect(status_of(validate_fix(change))).to_equal("validated")
```

</details>

### several files registered at once

#### touches only the named file when changing a fingerprint, applying or validating

<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
lsp_perf_agent_reset_v1()
val snap = lsp_snapshot_hash_for_text_v1(SRC)
expect(lsp_perf_agent_register_snapshot_v1("other.spl", 1, SRC, snap, SEM, batch_for("other.spl", snap, []))).to_equal(true)
expect(lsp_perf_agent_register_snapshot_v1(FILE, 1, SRC, snap, SEM, standard_batch(snap))).to_equal(true)
lsp_perf_agent_set_semantic_fingerprint_v1("other.spl", "other-v2")
expect(status_of(resolve_fix("A-SAFE", ""))).to_equal("resolved")
val change = lsp_fast_extract_field_v1(apply_fix("A-SAFE", "", false), "change_id")
expect(status_of(validate_fix(change))).to_equal("validated")
```

</details>

### listing for an unregistered target

#### lists nothing for an empty key

<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
lsp_perf_agent_reset_v1()
expect(list_fix_candidates("")).to_contain("\"candidates\":[]")
```

</details>

### snapshots made without any fingerprint

#### accepts any revision for a cost when no fingerprint exists anywhere

- with nothing to compare against, a revision cannot be stale
   - Expected: status_of(get_cost_summary("nofp_fn", "any-revision")) equals `Complete`
   - Expected: status_of(get_cost_contributions("nofp_fn", "any-revision")) equals `ok`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
BATCH_FP = ""
lsp_perf_agent_reset_v1()
val snap = lsp_snapshot_hash_for_text_v1(SRC)
val bare = batch(snap, [diag_x("D-NOFP", "nofp_fn", "PERF-COST-001", "warning", 1, [])])
expect(lsp_perf_agent_register_snapshot_v1(FILE, 1, SRC, snap, "", bare)).to_equal(true)
BATCH_FP = "sem-v1"
step("with nothing to compare against, a revision cannot be stale")
expect(status_of(get_cost_summary("nofp_fn", "any-revision"))).to_equal("Complete")
expect(status_of(get_cost_contributions("nofp_fn", "any-revision"))).to_equal("ok")
```

</details>

#### uses the fingerprint given at registration when the batch carries none

<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
BATCH_FP = ""
lsp_perf_agent_reset_v1()
val snap = lsp_snapshot_hash_for_text_v1(SRC)
val bare = batch(snap, [diag("D-REG", "", "PERF-STYLE-001", "hint", false,
    [fix("A-REG", "PERF-STYLE-001", "Refactor", "VerifiedSafe", "", OLD, 37, 37 + OLD.byte_len())])])
expect(lsp_perf_agent_register_snapshot_v1(FILE, 1, SRC, snap, "registered-v1", bare)).to_equal(true)
BATCH_FP = "sem-v1"
expect(status_of(resolve_fix("A-REG", ""))).to_equal("resolved")
expect(resolve_fix("A-REG", "")).to_contain("\"semantic_fingerprint\":\"registered-v1\"")
lsp_perf_agent_set_semantic_fingerprint_v1(FILE, "moved")
expect(status_of(apply_fix("A-REG", "", false))).to_equal("stale_semantic_fingerprint")
```

</details>

### fixes aimed at another file

#### lists a fix by the file it edits when that file is not a registered snapshot

<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
lsp_perf_agent_reset_v1()
REP_FILE = "src/records.spl"
val snap = lsp_snapshot_hash_for_text_v1(SRC)
val cross = batch(snap, [diag("D-CROSS", "", "PERF-STYLE-001", "hint", false,
    [fix("A-CROSS", "PERF-STYLE-001", "Refactor", "VerifiedSafe", "", OLD, 37, 37 + OLD.byte_len())])])
REP_FILE = FILE
expect(lsp_perf_agent_register_snapshot_v1(FILE, 1, SRC, snap, SEM, cross)).to_equal(true)
expect(list_fix_candidates("src/records.spl")).to_contain("A-CROSS")
```

</details>

### listing for a real file that was never registered

#### runs the diagnostics collector for an existing file and answers ok

- src/os/realtime/spy_hook.spl exists in the repository; the collector lints it on demand
   - Expected: status_of(list_fix_candidates("src/os/realtime/spy_hook.spl")) equals `ok`


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
lsp_perf_agent_reset_v1()
step("src/os/realtime/spy_hook.spl exists in the repository; the collector lints it on demand")
expect(status_of(list_fix_candidates("src/os/realtime/spy_hook.spl"))).to_equal("ok")
```

</details>

### remaining revision and span guards

#### accepts the version number as the expected revision and refuses an apply once the snapshot moved

- the fix still names the old hash, so even without an expected revision it is stale
   - Expected: status_of(apply_fix("A-SAFE", "", false)) equals `stale_revision`
   - Expected: status_of(resolve_fix("A-SAFE", "")) equals `stale_revision`
   - Expected: snap != "" is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val snap = fresh()
expect(status_of(apply_fix("A-SAFE", "1", false))).to_equal("applied")
step("the fix still names the old hash, so even without an expected revision it is stale")
expect(status_of(apply_fix("A-SAFE", "", false))).to_equal("stale_revision")
expect(status_of(resolve_fix("A-SAFE", ""))).to_equal("stale_revision")
expect(snap != "").to_equal(true)
```

</details>

#### reads the snapshot hash as a valid revision for cause chains

<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val snap = fresh()
expect(status_of(get_cost_contributions("count_for_all", snap))).to_equal("ok")
expect(status_of(get_cost_contributions("count_for_all", "wrong"))).to_equal("stale_revision")
```

</details>

#### applies a fix whose span is inverted through its expected text

<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
lsp_perf_agent_reset_v1()
val snap = lsp_snapshot_hash_for_text_v1(SRC)
val inv = batch(snap, [diag("D-INV", "", "PERF-STYLE-001", "hint", false, [
    fix("A-INV", "PERF-STYLE-001", "Refactor", "VerifiedSafe", "", OLD, 50, 40)])])
expect(lsp_perf_agent_register_snapshot_v1(FILE, 1, SRC, snap, SEM, inv)).to_equal(true)
expect(status_of(apply_fix("A-INV", "", false))).to_equal("applied")
```

</details>

#### resolves, applies and validates with no fingerprint anywhere

<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
BATCH_FP = ""
lsp_perf_agent_reset_v1()
val snap = lsp_snapshot_hash_for_text_v1(SRC)
val bare = batch(snap, [diag("D-N", "", "PERF-STYLE-001", "hint", false,
    [fix("A-N", "PERF-STYLE-001", "Refactor", "VerifiedSafe", "", OLD, 37, 37 + OLD.byte_len())])])
expect(lsp_perf_agent_register_snapshot_v1(FILE, 1, SRC, snap, "", bare)).to_equal(true)
BATCH_FP = "sem-v1"
expect(status_of(resolve_fix("A-N", ""))).to_equal("resolved")
val change = lsp_fast_extract_field_v1(apply_fix("A-N", "", false), "change_id")
expect(status_of(validate_fix(change))).to_equal("validated")
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 57 |
| Active scenarios | 57 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-PERF-MCP-001`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `0b54ac7425e59acd3b3d39fe59152c50ea101ecad2dbc3e76b777d7d337760bd`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `0b54ac7425e59acd3b3d39fe59152c50ea101ecad2dbc3e76b777d7d337760bd`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `0b54ac7425e59acd3b3d39fe59152c50ea101ecad2dbc3e76b777d7d337760bd`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **78/100**; effective score: **78/100**; blockers: **0**.

SSpec documentization score: 78/100
source: 01_unit/app/simple_lsp_mcp/lsp_perf_agent_ops_edges_spec.spl
mirror: doc/06_spec/01_unit/app/simple_lsp_mcp/lsp_perf_agent_ops_edges_spec.md (current)
findings: 12 blockers: 0
  narrative=100 structure=60 oracle=70
  traceability=100 evidence=70 coverage=100 maintainability=45
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
01_unit/app/simple_lsp_mcp/lsp_perf_agent_ops_edges_spec.spl:1:1: advice SSDOC-MNT-001 [maintainability] (-15): multiple scenarios form a flat, unfolded presentation
  why: Long flat dumps obscure the primary workflow.
  improve: Group secondary detail and keep the primary workflow visible.
01_unit/app/simple_lsp_mcp/lsp_perf_agent_ops_edges_spec.spl:1:1: advice SSDOC-MNT-007 [maintainability] (-10): research, plan, architecture, or design metadata links are incomplete
  why: Reviewers need selected lifecycle evidence, not inferred project state.
  improve: Link the selected lifecycle artifacts or configure a reasoned scope suppression.
01_unit/app/simple_lsp_mcp/lsp_perf_agent_ops_edges_spec.spl:1:1: advice SSDOC-ORA-003 [oracle] (-30): 4 unexplained numeric expected value(s)
  why: Reviewers need to know why a magic expected value is authoritative.
  improve: Name the authoritative expected value or add a '# oracle:' explanation.
01_unit/app/simple_lsp_mcp/lsp_perf_agent_ops_edges_spec.spl:140:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'refuses a body that is not an admitted batch and stores nothing' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/app/simple_lsp_mcp/lsp_perf_agent_ops_edges_spec.spl:147:1: warning SSDOC-BEH-001 [structure] (-10): scenario 'derives the snapshot hash from the source when none is given and replaces the same file' has no visible step flow
  why: Ordered visible actions make the manual operable.
  improve: Add ordered step("...") calls for meaningful actions.
01_unit/app/simple_lsp_mcp/lsp_perf_agent_ops_edges_spec.spl:155:1: warning SSDOC-BEH-001 [structure] (-10): scenario 'keeps only the 64 most recent files' has no visible step flow
  why: Ordered visible actions make the manual operable.
  improve: Add ordered step("...") calls for meaningful actions.
01_unit/app/simple_lsp_mcp/lsp_perf_agent_ops_edges_spec.spl:165:1: warning SSDOC-BEH-001 [structure] (-10): scenario 'projects rule, normalized severity and applicability for each diagnostic' has no visible step flow
  why: Ordered visible actions make the manual operable.
  improve: Add ordered step("...") calls for meaningful actions.
01_unit/app/simple_lsp_mcp/lsp_perf_agent_ops_edges_spec.spl:180:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'keeps an escaped quote and a brace inside a string from ending the object' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/app/simple_lsp_mcp/lsp_perf_agent_ops_edges_spec.spl:187:1: warning SSDOC-BEH-001 [structure] (-10): scenario 'returns no rows when the diagnostics field is missing or not an array' has no visible step flow
  why: Ordered visible actions make the manual operable.
  improve: Add ordered step("...") calls for meaningful actions.
01_unit/app/simple_lsp_mcp/lsp_perf_agent_ops_edges_spec.spl:315:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'refuses a stale revision and a changed semantic fingerprint without editing' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
doc/06_spec/01_unit/app/simple_lsp_mcp/lsp_perf_agent_ops_edges_spec.md:1:1: advice SSDOC-MNT-005 [maintainability] (-10): generated manual lacks verification or troubleshooting guidance
  why: Operators need recovery and evidence interpretation guidance.
  improve: Author verification and recovery facts in SSpec and regenerate.
doc/06_spec/01_unit/app/simple_lsp_mcp/lsp_perf_agent_ops_edges_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, primary workflow, evidence, recovery/troubleshooting
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
