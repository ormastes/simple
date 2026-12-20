# perf_loop_lines_spec

> Executable specification of `perf_loop_lines`, the shared line reader behind

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 7 | 7 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# perf_loop_lines_spec

Executable specification of `perf_loop_lines`, the shared line reader behind

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/lint/perf_loop_lines_spec.spl` |
| Updated | 2026-11-28 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Executable specification of `perf_loop_lines`, the shared line reader behind
the five source-pattern perf rules (COLL013, PERF-LOOKUP-001, PERF-IO-001,
PERF-RESERVE-001, PERF-ENUM-001), for compiler-tooling maintainers. Scope: the
projections every rule relies on to avoid false positives - literals and
comments blanked, function headers recognised, loop scopes closed on dedent,
and names matched only at a name boundary. Each rule's own spec covers what it
reports; this one pins the edges those specs cannot reach through a rule.
## Operator workflow
Run: `<seed> test test/01_unit/compiler/lint/perf_loop_lines_spec.spl`. Each
scenario calls the helpers directly on one line of text.
## Compatibility and limitations
All offsets are byte offsets. The reader is line-based: a call split across
lines is not matched, which the rules document as a limit.
## Verification guidance and troubleshooting
A failure here usually shows up first as a false positive in one rule (a
pattern in a string literal, a longer name, a closed loop still counted).
Fix the helper, then re-run all five rule specs.

## Scenarios

### perf_loop_lines shared line reader

#### Non-code text never matches

#### blanks string bodies, keeps offsets, and drops trailing comments

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Project lines with double and single quotes, an escaped quote, a comment and an unterminated literal
   - Expected: perf_line_code("a(\"x.sort()\") # c") equals `"a("" + " ".repeat(8) + "") ")  # oracle: literal body blanked, comment dropped`
   - Expected: perf_line_code("s = 'a\\'b' + t") equals `"s = '    ' + t")  # oracle: an escaped quote stays inside the literal`
   - Expected: perf_line_code("x = \"open") equals `"x = "    ")  # oracle: an unterminated literal is blanked to the end`
   - Expected: perf_line_code("    plain") equals `"    plain")  # oracle: a line without literals is unchanged`
   - Expected: perf_line_code("x = \"a\\") equals `"x = "  ")  # oracle: a trailing backslash inside an open literal is blanked`
   - Expected: perf_line_indent("    plain") equals `4)  # oracle: four leading spaces`
   - Expected: perf_line_indent("   ") equals `3)  # oracle: a blank line is all indent`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-010
step("Project lines with double and single quotes, an escaped quote, a comment and an unterminated literal")
expect(perf_line_code("a(\"x.sort()\") # c")).to_equal("a(\"" + " ".repeat(8) + "\") ")  # oracle: literal body blanked, comment dropped
expect(perf_line_code("s = 'a\\'b' + t")).to_equal("s = '    ' + t")  # oracle: an escaped quote stays inside the literal
expect(perf_line_code("x = \"open")).to_equal("x = \"    ")  # oracle: an unterminated literal is blanked to the end
expect(perf_line_code("    plain")).to_equal("    plain")  # oracle: a line without literals is unchanged
expect(perf_line_code("x = \"a\\")).to_equal("x = \"  ")  # oracle: a trailing backslash inside an open literal is blanked
expect(perf_line_indent("    plain")).to_equal(4)  # oracle: four leading spaces
expect(perf_line_indent("   ")).to_equal(3)  # oracle: a blank line is all indent
```

</details>

#### Scope boundaries

<details>
<summary>Advanced: recognises function headers and loop headers</summary>

#### recognises function headers and loop headers

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Classify each function-header spelling and both loop keywords
   - Expected: perf_line_is_fn_header("pub fn run():") is true
   - Expected: perf_line_is_fn_header("  me push(x: i64):") is true
   - Expected: perf_line_is_fn_header("pub me push(x: i64):") is true
   - Expected: perf_line_is_fn_header("static fn new():") is true
   - Expected: perf_line_is_fn_header("pub static fn new():") is true
   - Expected: perf_line_is_fn_header("val fn_count = 1") is false
   - Expected: perf_line_opens_loop("  while ok:") is true
   - Expected: perf_line_opens_loop("  format(x)") is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-010
step("Classify each function-header spelling and both loop keywords")
expect(perf_line_is_fn_header("pub fn run():")).to_equal(true)  # oracle: a public function
expect(perf_line_is_fn_header("  me push(x: i64):")).to_equal(true)  # oracle: a mutable method
expect(perf_line_is_fn_header("pub me push(x: i64):")).to_equal(true)  # oracle: a public mutable method
expect(perf_line_is_fn_header("static fn new():")).to_equal(true)  # oracle: a static function
expect(perf_line_is_fn_header("pub static fn new():")).to_equal(true)  # oracle: a public static function
expect(perf_line_is_fn_header("val fn_count = 1")).to_equal(false)  # oracle: a binding is not a header
expect(perf_line_opens_loop("  while ok:")).to_equal(true)  # oracle: while opens a loop
expect(perf_line_opens_loop("  format(x)")).to_equal(false)  # oracle: a call is not a loop
```

</details>


</details>

<details>
<summary>Advanced: closes every loop a line dedents out of</summary>

#### closes every loop a line dedents out of

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Pop a three-deep loop stack at three indents
   - Expected: perf_pop_closed_loops([0, 4, 8], 12).len() equals `3)  # oracle: deeper line keeps all loops open`
   - Expected: perf_pop_closed_loops([0, 4, 8], 4).len() equals `1)  # oracle: indent 4 closes the loops at 4 and 8`
   - Expected: perf_pop_closed_loops([0, 4, 8], 0).len() equals `0)  # oracle: indent 0 closes all of them`


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-010
step("Pop a three-deep loop stack at three indents")
expect(perf_pop_closed_loops([0, 4, 8], 12).len()).to_equal(3)  # oracle: deeper line keeps all loops open
expect(perf_pop_closed_loops([0, 4, 8], 4).len()).to_equal(1)  # oracle: indent 4 closes the loops at 4 and 8
expect(perf_pop_closed_loops([0, 4, 8], 0).len()).to_equal(0)  # oracle: indent 0 closes all of them
```

</details>


</details>

#### Name boundaries

#### reads receiver chains, call arguments and first segments

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Extract the chain before a method, the arguments of a call, and the chain head
   - Expected: perf_ident_before("x = self.items.sort()", 14) equals `"self.items")  # oracle: the whole dotted chain`
   - Expected: perf_ident_before("..sort()", 2) equals `"")  # oracle: leading dots are not a receiver`
   - Expected: perf_call_args_at("f(a[1], (b))", 1) equals `"a[1], (b)")  # oracle: nested brackets stay inside`
   - Expected: perf_call_args_at("f(a", 1) equals `"")  # oracle: an unclosed call yields nothing`
   - Expected: perf_first_segment("self.items") equals `"self")  # oracle: head of a chain`
   - Expected: perf_first_segment("xs") equals `"xs")  # oracle: a bare name is its own head`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-010
step("Extract the chain before a method, the arguments of a call, and the chain head")
expect(perf_ident_before("x = self.items.sort()", 14)).to_equal("self.items")  # oracle: the whole dotted chain
expect(perf_ident_before("..sort()", 2)).to_equal("")  # oracle: leading dots are not a receiver
expect(perf_call_args_at("f(a[1], (b))", 1)).to_equal("a[1], (b)")  # oracle: nested brackets stay inside
expect(perf_call_args_at("f(a", 1)).to_equal("")  # oracle: an unclosed call yields nothing
expect(perf_first_segment("self.items")).to_equal("self")  # oracle: head of a chain
expect(perf_first_segment("xs")).to_equal("xs")  # oracle: a bare name is its own head
```

</details>

#### finds needles by byte offset from a start position

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Search from a negative start, a later start, and for a missing needle
   - Expected: perf_find("abcabc", "bc", -5) equals `1)  # oracle: a negative start searches from 0`
   - Expected: perf_find("abcabc", "bc", 2) equals `4)  # oracle: the second occurrence`
   - Expected: perf_find("abc", "zz", 0) equals `-1)  # oracle: missing needle`
   - Expected: perf_ident_end("ab_1(x)", 0) equals `4)  # oracle: the identifier ends before the paren`


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-010
step("Search from a negative start, a later start, and for a missing needle")
expect(perf_find("abcabc", "bc", -5)).to_equal(1)  # oracle: a negative start searches from 0
expect(perf_find("abcabc", "bc", 2)).to_equal(4)  # oracle: the second occurrence
expect(perf_find("abc", "zz", 0)).to_equal(-1)  # oracle: missing needle
expect(perf_ident_end("ab_1(x)", 0)).to_equal(4)  # oracle: the identifier ends before the paren
```

</details>

#### reads declared and reassigned names

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Read val, var and plain reassignment lines, and lines that only compare
   - Expected: perf_declared_name("  var out: [i64] = []") equals `"out")  # oracle: a var binding`
   - Expected: perf_declared_name("  print out") equals `"")  # oracle: not a binding`
   - Expected: perf_assigned_name("  seq = make()") equals `"seq")  # oracle: plain reassignment`
   - Expected: perf_assigned_name("  seq == other") equals `"")  # oracle: a comparison is not an assignment`
   - Expected: perf_assigned_name("  (a) = 1") equals `"")  # oracle: no leading name`


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-010
step("Read val, var and plain reassignment lines, and lines that only compare")
expect(perf_declared_name("  var out: [i64] = []")).to_equal("out")  # oracle: a var binding
expect(perf_declared_name("  print out")).to_equal("")  # oracle: not a binding
expect(perf_assigned_name("  seq = make()")).to_equal("seq")  # oracle: plain reassignment
expect(perf_assigned_name("  seq == other")).to_equal("")  # oracle: a comparison is not an assignment
expect(perf_assigned_name("  (a) = 1")).to_equal("")  # oracle: no leading name
```

</details>

#### matches names only at a name boundary

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Check boundaries at offset 0, after a dot and after an identifier byte
   - Expected: perf_ident_end("a9Z_@", 0) equals `4)  # oracle: digits, upper case and underscore continue a name; @ ends it`
   - Expected: perf_ident_end("x`", 1) equals `1)  # oracle: backtick sits just below the lower-case range`
   - Expected: perf_ident_end("x{{", 1) equals `1)  # oracle: brace sits just above the lower-case range`
   - Expected: perf_ident_end("x/", 1) equals `1)  # oracle: slash sits just below the digit range`
   - Expected: perf_ident_end("x:", 1) equals `1)  # oracle: colon sits just above the digit range`
   - Expected: perf_ident_end("x[", 1) equals `1)  # oracle: bracket sits just above the upper-case range`
   - Expected: perf_name_starts_at("d[k]", 0) is true
   - Expected: perf_chain_starts_at("d[k]", 0) is true
   - Expected: perf_chain_starts_at("x.d[k]", 2) is false
   - Expected: perf_name_starts_at("xd[k]", 1) is false
   - Expected: perf_call_sites("shell(a); io.shell(b); myshell(c)", "shell") equals `[0, 13])  # oracle: two calls, the longer name skipped`


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-010
step("Check boundaries at offset 0, after a dot and after an identifier byte")
expect(perf_ident_end("a9Z_@", 0)).to_equal(4)  # oracle: digits, upper case and underscore continue a name; @ ends it
expect(perf_ident_end("x`", 1)).to_equal(1)  # oracle: backtick sits just below the lower-case range
expect(perf_ident_end("x{{", 1)).to_equal(1)  # oracle: brace sits just above the lower-case range
expect(perf_ident_end("x/", 1)).to_equal(1)  # oracle: slash sits just below the digit range
expect(perf_ident_end("x:", 1)).to_equal(1)  # oracle: colon sits just above the digit range
expect(perf_ident_end("x[", 1)).to_equal(1)  # oracle: bracket sits just above the upper-case range
expect(perf_name_starts_at("d[k]", 0)).to_equal(true)  # oracle: start of line
expect(perf_chain_starts_at("d[k]", 0)).to_equal(true)  # oracle: start of line begins a chain
expect(perf_chain_starts_at("x.d[k]", 2)).to_equal(false)  # oracle: a field of x is not the receiver d
expect(perf_name_starts_at("xd[k]", 1)).to_equal(false)  # oracle: tail of a longer name
expect(perf_call_sites("shell(a); io.shell(b); myshell(c)", "shell")).to_equal([0, 13])  # oracle: two calls, the longer name skipped
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 7 |
| Active scenarios | 7 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-010`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `a0774dc187ba5e5f841976253287c4cf07e8ff451641f9ef9078db20b4c87b14`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `a0774dc187ba5e5f841976253287c4cf07e8ff451641f9ef9078db20b4c87b14`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `a0774dc187ba5e5f841976253287c4cf07e8ff451641f9ef9078db20b4c87b14`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **95/100**; effective score: **95/100**; blockers: **0**.

SSpec documentization score: 95/100
source: 01_unit/compiler/lint/perf_loop_lines_spec.spl
mirror: doc/06_spec/01_unit/compiler/lint/perf_loop_lines_spec.md (current)
findings: 2 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=85 coverage=100 maintainability=80
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
doc/06_spec/01_unit/compiler/lint/perf_loop_lines_spec.md:1:1: warning SSDOC-EVD-003 [evidence] (-15): source captures are not rendered as manual evidence
  why: Retained evidence must be visible or linked from the professional manual.
  improve: Select a supported evidence display and regenerate.
doc/06_spec/01_unit/compiler/lint/perf_loop_lines_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: assumptions/preconditions
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
