# TLDR section extraction around triple-quoted text

> Purpose: document and pin how

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 7 | 7 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# TLDR section extraction around triple-quoted text

Purpose: document and pin how

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/cache/module_tldr_scan_state_v1_spec.spl` |
| Updated | 2026-12-01 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience

Purpose: document and pin how
`src/compiler/80.driver/cache/module_tldr_sections_v1.spl` keeps one lexical
state across the lines of a module while it cuts out TLDR sections. A line
that merely LOOKS like a declaration, or a body line that starts in column 0,
must not start, end or split a section when it sits inside a triple-quoted
block. The state is carried by `module_tldr_scan_triple_state_v1`, which is
shared by section collection (`module_tldr_sections_of_source_v1`), block
cutting (`module_tldr_block_at_v1`) and the scalar summary scan.

Audience: compiler engineers who maintain the module TLDR companion and
reviewers deciding whether a source with docstrings can corrupt a section.

## Operator workflow

1. Run `bin/simple test test/01_unit/compiler/cache/module_tldr_scan_state_v1_spec.spl`
   from the repository root. Every scenario works on in-memory text; no file
   is read or written.
2. Measure coverage with
   `SIMPLE_EXECUTION_MODE=interpreter SIMPLE_COVERAGE=1 SIMPLE_COVERAGE_OUTPUT=<f> <seed> run <this spec>`
   (doc/07_guide/infra/testing/coverage.md).

## Lifecycle

Research: doc/01_research/local/dir_tldr_aspect.md
Plan: doc/03_plan/compiler/aspect_cache/aspect_tldr_async_trace_plan.md (AW-1)
Architecture: doc/04_architecture/compiler/aspect_dynload/typed_facet_pipeline_2026-08-22.md
Design: doc/05_design/compiler/cache/aspect_tldr_async_trace.md (section 3)

## Assumptions and preconditions

Input is source text split into lines. A top-level declaration owns every
following indented or blank line, and also every line inside a triple-quoted
block, whatever its indentation. The scan is line-local: the only state that
crosses a line is whether a triple-quoted block is still open.

## Decision inventory (MC/DC)

| Function | Decision | Covering scenario |
|----------|----------|-------------------|
| `module_tldr_scan_triple_state_v1` | block open: a triple quote closes it or not | "a triple quote opens and closes a block" |
| | double-quoted text: escape, closing quote | "quotes and escapes hide a triple quote" |
| | single-quoted text: escape, closing quote | "quotes and escapes hide a triple quote" |
| | a hash ends the scan | "a comment hides a triple quote" |
| | a lone or doubled quote is not a triple quote | "a lone or doubled quote does not open a block" |
| `_tldr_block_end_v1` | stop at an unindented line only outside a block | "a docstring with unindented lines stays in its section" |
| `module_tldr_sections_of_source_v1` | a declaration-looking line inside a block starts no section | same scenario |
| `module_tldr_block_at_v1` (impl) | member header seen outside a block; continuation lines of a parameter list | the two impl scenarios |

Exclusions: none.

## Compatibility and limitations

Triple quotes are recognised with double quotes only; a single-quote triple
is not a block. That is the language's own docstring rule, not a limit of the
scan.

## Verification guidance and troubleshooting

When a section ends early or swallows the next declaration, feed the
offending lines to `module_tldr_scan_triple_state_v1` one at a time with the
previous result as `start_in_block`; the first line where the answer differs
from the expectations below is the one the scan misreads.

## Scenarios

### module_tldr_scan_triple_state_v1

#### a triple quote opens and closes a block

- Scan lines that open, keep open, close, and open-and-close a block
- Observe only an unmatched opening quote leaves a block open
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: [plain, opens, whole, inside, closes] equals `[false, true, false, true, false]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-ASPECT-TLDR-AW1
step("Scan lines that open, keep open, close, and open-and-close a block")
val plain = module_tldr_scan_triple_state_v1("val x = 1", false)
val opens = module_tldr_scan_triple_state_v1(TQ + "doc", false)
val whole = module_tldr_scan_triple_state_v1(TQ + "doc" + TQ, false)
val inside = module_tldr_scan_triple_state_v1("plain text", true)
val closes = module_tldr_scan_triple_state_v1("end" + TQ, true)
step("Observe only an unmatched opening quote leaves a block open")
expect([plain, opens, whole, inside, closes]).to_equal([false, true, false, true, false])
```

</details>

#### a lone or doubled quote does not open a block

- Scan lines holding one or two quotes, inside and outside a block
- Observe a block stays open inside and a block never opens outside
   - Exec capture: after_step
   - Evidence: execution result verified by 2 expected checks
   - Expected: [inside_one, inside_end, inside_two] equals `[true, true, true]`
   - Expected: [outside_pair, outside_end, outside_text] equals `[false, false, false]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-ASPECT-TLDR-AW1
step("Scan lines holding one or two quotes, inside and outside a block")
val inside_one = module_tldr_scan_triple_state_v1("say \"hi\" now", true)
val inside_end = module_tldr_scan_triple_state_v1("x\"", true)
val inside_two = module_tldr_scan_triple_state_v1("\"\"x", true)
val outside_pair = module_tldr_scan_triple_state_v1("\"\" x", false)
val outside_end = module_tldr_scan_triple_state_v1("x = \"", false)
val outside_text = module_tldr_scan_triple_state_v1("\"a\"", false)
step("Observe a block stays open inside and a block never opens outside")
expect([inside_one, inside_end, inside_two]).to_equal([true, true, true])
expect([outside_pair, outside_end, outside_text]).to_equal([false, false, false])
```

</details>

#### quotes and escapes hide a triple quote

- Scan literals that contain an escaped or foreign quote run
- Observe a quote run inside a literal never opens a block, and one after the literal does
   - Exec capture: after_step
   - Evidence: execution result verified by 3 expected checks
   - Expected: [escaped_dq, plain_escape, single_hides, escaped_sq] equals `[false, false, false, false]`
   - Expected: sq_then_block is true
   - Expected: [dq_apostrophe, sq_dquote] equals `[false, false]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-ASPECT-TLDR-AW1
step("Scan literals that contain an escaped or foreign quote run")
val escaped_dq = module_tldr_scan_triple_state_v1("\"\\\"\\\"\\\"\"", false)
val plain_escape = module_tldr_scan_triple_state_v1("\"a\\qb\"", false)
val single_hides = module_tldr_scan_triple_state_v1("'" + TQ + "'", false)
val escaped_sq = module_tldr_scan_triple_state_v1("'\\n'", false)
val sq_then_block = module_tldr_scan_triple_state_v1("'\\'' " + TQ + "x", false)
val dq_apostrophe = module_tldr_scan_triple_state_v1("\"it's\"", false)
val sq_dquote = module_tldr_scan_triple_state_v1("'a\"b'", false)
step("Observe a quote run inside a literal never opens a block, and one after the literal does")
expect([escaped_dq, plain_escape, single_hides, escaped_sq]).to_equal([false, false, false, false])
expect(sq_then_block).to_equal(true)  # oracle: the single-quoted text ends before the triple quote
expect([dq_apostrophe, sq_dquote]).to_equal([false, false])
```

</details>

#### a comment hides a triple quote

- Scan lines whose triple quote follows a hash
- Observe no block is opened by comment text
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: [whole_line, trailing] equals `[false, false]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-ASPECT-TLDR-AW1
step("Scan lines whose triple quote follows a hash")
val whole_line = module_tldr_scan_triple_state_v1("# " + TQ, false)
val trailing = module_tldr_scan_triple_state_v1("x = 1  # " + TQ + " y", false)
step("Observe no block is opened by comment text")
expect([whole_line, trailing]).to_equal([false, false])
```

</details>

### module_tldr_sections_of_source_v1 with triple-quoted text

#### a docstring with unindented lines stays in its section

- Extract sections from a generic function whose docstring has column-0 lines and a fake declaration
- Observe one generic section holding the whole docstring and one const section, and no section for the fake struct
   - Exec capture: after_step
   - Evidence: execution result verified by 3 expected checks
   - Expected: entries.len() equals `2)  # oracle: the generic function and the trailing val`
   - Expected: entries[0] equals `generic|fn pick<T>(x: T) -> T:\n    " + TQ + "\nstruct Fake:\nunindented doc ... (full value in folded executable source)`
   - Expected: entries[1] equals `const|val after = 1`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-ASPECT-TLDR-AW1
step("Extract sections from a generic function whose docstring has column-0 lines and a fake declaration")
val source = "fn pick<T>(x: T) -> T:\n    " + TQ + "\nstruct Fake:\nunindented doc line\n" + TQ + "\n    x\n\nval after = 1\n"
val entries = module_tldr_sections_of_source_v1(source)
step("Observe one generic section holding the whole docstring and one const section, and no section for the fake struct")
expect(entries.len()).to_equal(2)  # oracle: the generic function and the trailing val
expect(entries[0]).to_equal("generic|fn pick<T>(x: T) -> T:\n    " + TQ + "\nstruct Fake:\nunindented doc line\n" + TQ + "\n    x")
expect(entries[1]).to_equal("const|val after = 1")
```

</details>

### module_tldr_block_at_v1 for an impl

#### an impl keeps member headers and parameter lists, not docstring text

- Cut the block of an impl with a one-line header, a multi-line parameter list and a docstring that mentions a member
- Observe member headers and the whole parameter list are kept and bodies and the docstring are dropped
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: block equals `impl Foo:\n    fn a(x: i64) -> i64:\n    me b(\n        p: i64,\n        q: i... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-ASPECT-TLDR-AW1
step("Cut the block of an impl with a one-line header, a multi-line parameter list and a docstring that mentions a member")
val source = "impl Foo:\n    fn a(x: i64) -> i64:\n        x\n    me b(\n        p: i64,\n        q: i64\n    ) -> i64:\n        p\n    fn c():\n        " + TQ + "\n    fn hidden():\n        " + TQ + "\n        1"
val block = module_tldr_block_at_v1(lines_of(source), 0, "impl")
step("Observe member headers and the whole parameter list are kept and bodies and the docstring are dropped")
expect(block).to_equal("impl Foo:\n    fn a(x: i64) -> i64:\n    me b(\n        p: i64,\n        q: i64\n    ) -> i64:\n    fn c():")
```

</details>

#### an unclosed parameter list ends with the block

- Cut the block of an impl whose last member header never closes its parameter list
- Observe the header and its trailing line are kept and the cut stops at the end of the block
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: block equals `impl Bar:\n    fn open(\n        a: i64`


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-ASPECT-TLDR-AW1
step("Cut the block of an impl whose last member header never closes its parameter list")
val block = module_tldr_block_at_v1(lines_of("impl Bar:\n    fn open(\n        a: i64"), 0, "impl")
step("Observe the header and its trailing line are kept and the cut stops at the end of the block")
expect(block).to_equal("impl Bar:\n    fn open(\n        a: i64")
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

- `REQ-ASPECT-TLDR-AW1`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `f5bd918e4f80cf7a044ae8e92b7cea6afdd6435bd15e62c651c60ea47a1ca0ab`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `f5bd918e4f80cf7a044ae8e92b7cea6afdd6435bd15e62c651c60ea47a1ca0ab`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `f5bd918e4f80cf7a044ae8e92b7cea6afdd6435bd15e62c651c60ea47a1ca0ab`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **98/100**; effective score: **98/100**; blockers: **0**.

SSpec documentization score: 98/100
source: 01_unit/compiler/cache/module_tldr_scan_state_v1_spec.spl
mirror: doc/06_spec/01_unit/compiler/cache/module_tldr_scan_state_v1_spec.md (current)
findings: 1 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=100 coverage=100 maintainability=80
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
doc/06_spec/01_unit/compiler/cache/module_tldr_scan_state_v1_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
