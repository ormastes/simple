# audit_spec

> Actual FFI audit inventory and report checks for audit maintainers. These are

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 18 | 18 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# audit_spec

Actual FFI audit inventory and report checks for audit maintainers. These are

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Source | `test/01_unit/app/audit/audit_spec.spl` |
| Updated | 2026-11-30 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Actual FFI audit inventory and report checks for audit maintainers. These are
textual FFI checks, not security, dependency, license, or whole-program audits.

## Workflow and limits
Each collector reads a fresh owned flat src/test fixture. The helper enters
only that directory, restores the previous cwd, then removes its owned root.
No main, audit_ffi_usage, or TODO-annotating analyzer is called. Recursive
walking, alias analysis and full lexical analysis are outside these contracts.

## Verification and recovery
Require eighteen actual criteria. Retain real records on failure; never guess
counts or weaken exclusions. REQ-FFI-AUDIT-EXISTING-BOUNDARIES.

## Scenarios

### Actual FFI audit boundaries

#### returns no externs from empty roots

- returns no externs from empty roots
   - Expected: collect_audit_fixture("extern", []).len() equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-FFI-AUDIT-EXISTING-BOUNDARIES
step("returns no externs from empty roots")
expect(collect_audit_fixture("extern", []).len()).to_equal(0)
```

</details>

#### retains runtime declaration names and line locations

- retains runtime declaration names and line locations
   - Expected: rows equals `[["src/api.spl", 1, "rt_one"], ["src/api.spl", 3, "rt_two"]]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-FFI-AUDIT-EXISTING-BOUNDARIES
step("retains runtime declaration names and line locations")
val rows = collect_audit_fixture("extern", [("src/api.spl", "extern fn rt_one(path: text) -> bool\n\nextern fn rt_two() -> i64\n")])
expect(rows).to_equal([["src/api.spl", 1, "rt_one"], ["src/api.spl", 3, "rt_two"]])
```

</details>

#### filters comments quoted and non-runtime declarations

- filters comments quoted and non-runtime declarations
   - Expected: collect_audit_fixture("extern", [("src/api.spl", source)]).len() equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-FFI-AUDIT-EXISTING-BOUNDARIES
step("filters comments quoted and non-runtime declarations")
val source = "# extern fn rt_fake()\n\"extern fn rt_quoted()\"\nfn safe():\n    true\nextern fn foreign() -> i64\n"
expect(collect_audit_fixture("extern", [("src/api.spl", source)]).len()).to_equal(0)
```

</details>

#### rejects a declaration missing its opening parenthesis

- rejects a declaration missing its opening parenthesis
   - Expected: rows equals `[["src/api.spl", 2, "rt_valid"]]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-FFI-AUDIT-EXISTING-BOUNDARIES
step("rejects a declaration missing its opening parenthesis")
val rows = collect_audit_fixture("extern", [("src/api.spl", "extern fn rt_missing\nextern fn rt_valid() -> i64\n")])
expect(rows).to_equal([["src/api.spl", 2, "rt_valid"]])
```

</details>

#### returns no wrappers from empty roots

- returns no wrappers from empty roots
   - Expected: collect_audit_fixture("wrapper", []).len() equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-FFI-AUDIT-EXISTING-BOUNDARIES
step("returns no wrappers from empty roots")
expect(collect_audit_fixture("wrapper", []).len()).to_equal(0)
```

</details>

#### pairs a wrapper name with its runtime call

- pairs a wrapper name with its runtime call
   - Expected: rows equals `[["src/wrap.spl", "safe_read", "rt_file_read_text"]]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-FFI-AUDIT-EXISTING-BOUNDARIES
step("pairs a wrapper name with its runtime call")
val rows = collect_audit_fixture("wrapper", [("src/wrap.spl", "fn safe_read(path: text):\n    rt_file_read_text(path)\n")])
expect(rows).to_equal([["src/wrap.spl", "safe_read", "rt_file_read_text"]])
```

</details>

#### keeps wrapper state local to each file

- keeps wrapper state local to each file
   - Expected: rows.len() equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-FFI-AUDIT-EXISTING-BOUNDARIES
step("keeps wrapper state local to each file")
val rows = collect_audit_fixture("wrapper", [("src/ordinary.spl", "fn safe():\n    42\n"), ("src/stray.spl", "rt_stray()\n")])
expect(rows.len()).to_equal(0)
```

</details>

#### resets wrapper names between two runtime pairs

- resets wrapper names between two runtime pairs
   - Expected: collect_audit_fixture("wrapper", [("src/wrap.spl", source)]) equals `[["src/wrap.spl", "safe_a", "rt_a"], ["src/wrap.spl", "safe_b", "rt_b"]]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-FFI-AUDIT-EXISTING-BOUNDARIES
step("resets wrapper names between two runtime pairs")
val source = "fn safe_a():\n    rt_a()\nfn safe_b():\n    rt_b()\n"
expect(collect_audit_fixture("wrapper", [("src/wrap.spl", source)])).to_equal([["src/wrap.spl", "safe_a", "rt_a"], ["src/wrap.spl", "safe_b", "rt_b"]])
```

</details>

#### returns no direct calls from empty roots

- returns no direct calls from empty roots
   - Expected: collect_audit_fixture("direct", []).len() equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-FFI-AUDIT-EXISTING-BOUNDARIES
step("returns no direct calls from empty roots")
expect(collect_audit_fixture("direct", []).len()).to_equal(0)
```

</details>

#### reports actual source and test call locations

- reports actual source and test call locations
   - Expected: rows equals `[["src/client.spl", 2, "rt_first(x)"], ["test/probe.spl", 4, "rt_second(y)"]]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-FFI-AUDIT-EXISTING-BOUNDARIES
step("reports actual source and test call locations")
val rows = collect_audit_fixture("direct", [("src/client.spl", "# fixture\nrt_first(x)\n"), ("test/probe.spl", "# one\n# two\n# three\nrt_second(y)\n")])
expect(rows).to_equal([["src/client.spl", 2, "rt_first(x)"], ["test/probe.spl", 4, "rt_second(y)"]])
```

</details>

#### filters comment extern and non-runtime call lines

- filters comment extern and non-runtime call lines
   - Expected: collect_audit_fixture("direct", [("src/client.spl", source)]) equals `[["src/client.spl", 4, "rt_live(x)"]]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-FFI-AUDIT-EXISTING-BOUNDARIES
step("filters comment extern and non-runtime call lines")
val source = "# rt_fake(x)\nextern fn rt_decl()\nsafe_call(x)\nrt_live(x)\n"
expect(collect_audit_fixture("direct", [("src/client.spl", source)])).to_equal([["src/client.spl", 4, "rt_live(x)"]])
```

</details>

#### excludes the FFI wrapper owner and retains a client

- excludes the FFI wrapper owner and retains a client
   - Expected: rows equals `[["src/client.spl", 1, "rt_client()"]]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-FFI-AUDIT-EXISTING-BOUNDARIES
step("excludes the FFI wrapper owner and retains a client")
val rows = collect_audit_fixture("direct", [("src/ffi.spl", "rt_wrapped()\n"), ("src/client.spl", "rt_client()\n")])
expect(rows).to_equal([["src/client.spl", 1, "rt_client()"]])
```

</details>

#### renders empty sections without phantom findings

- renders empty sections without phantom findings
   - Expected: report.split("- **Line ").len() equals `1`


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-FFI-AUDIT-EXISTING-BOUNDARIES
step("renders empty sections without phantom findings")
val report = render_audit_fixture([], [])
expect(report).to_contain("Direct FFI Calls Without Wrappers - Audit Report")
expect(report).to_contain("Wrapper Functions Found")
expect(report.split("- **Line ").len()).to_equal(1)
```

</details>

#### renders actual finding path line name and source

- renders actual finding path line name and source


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-FFI-AUDIT-EXISTING-BOUNDARIES
step("renders actual finding path line name and source")
val report = render_audit_fixture([], [["src/client.spl", 3, "val x = rt_file_exists(path)"]])
expect(report).to_contain("#### `src/client.spl`")
expect(report).to_contain("**Line 3**: `rt_file_exists()`")
expect(report).to_contain("val x = rt_file_exists(path)")
```

</details>

#### groups two findings under one file heading

- groups two findings under one file heading
   - Expected: report.split("#### `src/client.spl`").len() equals `2`
   - Expected: report.split("- **Line ").len() equals `3`


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-FFI-AUDIT-EXISTING-BOUNDARIES
step("groups two findings under one file heading")
val report = render_audit_fixture([], [["src/client.spl", 3, "rt_one()"], ["src/client.spl", 9, "rt_two()"]])
expect(report.split("#### `src/client.spl`").len()).to_equal(2)
expect(report.split("- **Line ").len()).to_equal(3)
expect(report).to_contain("**Line 3**")
expect(report).to_contain("**Line 9**")
```

</details>

#### keeps distinct files bound to their actual findings

- keeps distinct files bound to their actual findings


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-FFI-AUDIT-EXISTING-BOUNDARIES
step("keeps distinct files bound to their actual findings")
val report = render_audit_fixture([], [["src/first.spl", 2, "rt_first()"], ["src/second.spl", 7, "rt_second()"]])
expect(report).to_contain("#### `src/first.spl`")
expect(report).to_contain("#### `src/second.spl`")
expect(report).to_contain("**Line 2**: `rt_first()`")
expect(report).to_contain("**Line 7**: `rt_second()`")
```

</details>

#### renders wrapper to runtime function pairs

- renders wrapper to runtime function pairs


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-FFI-AUDIT-EXISTING-BOUNDARIES
step("renders wrapper to runtime function pairs")
val report = render_audit_fixture([["src/wrap.spl", "safe_read", "rt_file_read_text"], ["src/wrap.spl", "safe_exists", "rt_file_exists"]], [])
expect(report).to_contain("`safe_read()` → wraps `rt_file_read_text()`")
expect(report).to_contain("`safe_exists()` → wraps `rt_file_exists()`")
```

</details>

#### renders supported recommendations and concrete examples

- renders supported recommendations and concrete examples


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-FFI-AUDIT-EXISTING-BOUNDARIES
step("renders supported recommendations and concrete examples")
val report = render_audit_fixture([], [])
expect(report).to_contain("Recommendations")
expect(report).to_contain("Pattern 1: Use Existing Wrapper")
expect(report).to_contain("Pattern 2: Create Missing Wrapper")
expect(report).to_contain("use app.io.\{file_exists}")
expect(report).to_contain("rt_new_function(arg)")
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 18 |
| Active scenarios | 18 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-FFI-AUDIT-EXISTING-BOUNDARIES.`
- `REQ-FFI-AUDIT-EXISTING-BOUNDARIES`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `820f7b86ac3ff689d7bcaed0bc6aba892e6207833b9ac2b96d89075c99f45409`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `820f7b86ac3ff689d7bcaed0bc6aba892e6207833b9ac2b96d89075c99f45409`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `820f7b86ac3ff689d7bcaed0bc6aba892e6207833b9ac2b96d89075c99f45409`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **85/100**; effective score: **85/100**; blockers: **0**.

SSpec documentization score: 85/100
source: 01_unit/app/audit/audit_spec.spl
mirror: doc/06_spec/01_unit/app/audit/audit_spec.md (current)
findings: 7 blockers: 0
  narrative=100 structure=100 oracle=70
  traceability=100 evidence=70 coverage=100 maintainability=55
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
01_unit/app/audit/audit_spec.spl:1:1: advice SSDOC-MNT-001 [maintainability] (-15): multiple scenarios form a flat, unfolded presentation
  why: Long flat dumps obscure the primary workflow.
  improve: Group secondary detail and keep the primary workflow visible.
01_unit/app/audit/audit_spec.spl:1:1: advice SSDOC-MNT-007 [maintainability] (-10): research, plan, architecture, or design metadata links are incomplete
  why: Reviewers need selected lifecycle evidence, not inferred project state.
  improve: Link the selected lifecycle artifacts or configure a reasoned scope suppression.
01_unit/app/audit/audit_spec.spl:1:1: advice SSDOC-ORA-003 [oracle] (-30): 8 unexplained numeric expected value(s)
  why: Reviewers need to know why a magic expected value is authoritative.
  improve: Name the authoritative expected value or add a '# oracle:' explanation.
01_unit/app/audit/audit_spec.spl:55:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'returns no externs from empty roots' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/app/audit/audit_spec.spl:60:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'retains runtime declaration names and line locations' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/app/audit/audit_spec.spl:66:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'filters comments quoted and non-runtime declarations' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
doc/06_spec/01_unit/app/audit/audit_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions, evidence, unsupported/limitations
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
