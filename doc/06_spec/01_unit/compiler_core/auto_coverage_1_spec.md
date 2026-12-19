# Auto Coverage 1 Specification

> Tests covering Auto Coverage.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 8 | 8 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Auto Coverage 1 Specification

## Scenarios

### Auto Coverage

#### compares integer inputs with positive and negative cases

- compares integer inputs with positive and negative cases


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
fn auto_smoke_integer_equal(lhs: i64, rhs: i64) -> bool:
    lhs == rhs
check(auto_smoke_integer_equal(7, 7))
check(not auto_smoke_integer_equal(7, 8))
```

</details>

#### compares text inputs with positive and negative cases

- compares text inputs with positive and negative cases


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
fn auto_smoke_text_equal(lhs: text, rhs: text) -> bool:
    lhs == rhs
check(auto_smoke_text_equal("alpha", "alpha"))
check(not auto_smoke_text_equal("alpha", "beta"))
```

</details>

#### parses multiple top-level functions and records names

- parses multiple top-level functions and records names


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val module = parse_and_build_module("fn first_fn() -> i64:\n    1\n\nfn second_fn(x: i64) -> i64:\n    x + 2\n", "auto_cov_1_multi.spl")
check(not parser_has_errors())
check(module.functions.contains("first_fn"))
check(module.functions.contains("second_fn"))
```

</details>

#### records enum and struct declarations

- records enum and struct declarations


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val module = parse_and_build_module("struct Point2:\n    x: i64\n    y: i64\n\nenum Color2:\n    Red\n    Blue\n", "auto_cov_1_types.spl")
check(not parser_has_errors())
check(module.structs.contains("Point2"))
check(module.enums.contains("Color2"))
```

</details>

#### enumerates core AST decls after reset

- enumerates core AST decls after reset


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val ok = core_frontend_parse_reset("fn decl_alpha() -> i64:\n    10\n", "auto_cov_1_decls.spl")
check(ok)
var found = false
for d in module_get_decls():
    if decl_get_name(d) == "decl_alpha":
        found = true
check(found)
```

</details>

#### detects syntax error on malformed function signature

- detects syntax error on malformed function signature


<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val ok = core_frontend_parse_reset("fn bad_sig( -> i64:\n    0\n", "auto_cov_1_bad.spl")
check(not ok or parser_has_errors())
```

</details>

#### handles Option matching with computed extraction

- handles Option matching with computed extraction


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val opt: i64? = Some(99)
var extracted = -1
match opt:
    Some(v): extracted = v
    nil: extracted = -2
check(extracted == 99)
```

</details>

#### handles nil Option fallback without tautology

- handles nil Option fallback without tautology


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val opt: i64? = nil
var fallback = 0
match opt:
    Some(v): fallback = v
    nil: fallback = 42
check(fallback == 42)
```

</details>

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler_core/auto_coverage_1_spec.spl` |
| Updated | 2026-08-26 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

Tests covering Auto Coverage.
- Auto Coverage

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 8 |
| Active scenarios | 8 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-SSPEC-COMPILER_CORE`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `2b33069df19b89d6c241cf1f31b393a8d98302137eabc969c1ee79056ae3d7fa`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `2b33069df19b89d6c241cf1f31b393a8d98302137eabc969c1ee79056ae3d7fa`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `2b33069df19b89d6c241cf1f31b393a8d98302137eabc969c1ee79056ae3d7fa`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **88/100**; effective score: **88/100**; blockers: **0**.

SSpec documentization score: 88/100
source: test/01_unit/compiler_core/auto_coverage_1_spec.spl
mirror: doc/06_spec/01_unit/compiler_core/auto_coverage_1_spec.md (current)
findings: 11 blockers: 0
  narrative=100 structure=70 oracle=100
  traceability=100 evidence=70 coverage=100 maintainability=70
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
doc/06_spec/01_unit/compiler_core/auto_coverage_1_spec.md:1:1: advice SSDOC-MNT-005 [maintainability] (-10): generated manual lacks verification or troubleshooting guidance
  why: Operators need recovery and evidence interpretation guidance.
  improve: Author verification and recovery facts in SSpec and regenerate.
doc/06_spec/01_unit/compiler_core/auto_coverage_1_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: purpose, audience, scope, assumptions/preconditions, primary workflow, unsupported/limitations, recovery/troubleshooting
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
test/01_unit/compiler_core/auto_coverage_1_spec.spl:18:1: advice SSDOC-BEH-002 [structure] (-5): scenario name 'test 1' describes the test rather than its outcome
  why: Outcome names describe product behavior rather than test mechanics.
  improve: Rename it to the observable product outcome.
test/01_unit/compiler_core/auto_coverage_1_spec.spl:18:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'test 1' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
test/01_unit/compiler_core/auto_coverage_1_spec.spl:23:1: advice SSDOC-BEH-002 [structure] (-5): scenario name 'test 2' describes the test rather than its outcome
  why: Outcome names describe product behavior rather than test mechanics.
  improve: Rename it to the observable product outcome.
test/01_unit/compiler_core/auto_coverage_1_spec.spl:23:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'test 2' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
test/01_unit/compiler_core/auto_coverage_1_spec.spl:28:1: advice SSDOC-BEH-002 [structure] (-5): scenario name 'test 3' describes the test rather than its outcome
  why: Outcome names describe product behavior rather than test mechanics.
  improve: Rename it to the observable product outcome.
test/01_unit/compiler_core/auto_coverage_1_spec.spl:28:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'test 3' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
test/01_unit/compiler_core/auto_coverage_1_spec.spl:34:1: advice SSDOC-BEH-002 [structure] (-5): scenario name 'test 4' describes the test rather than its outcome
  why: Outcome names describe product behavior rather than test mechanics.
  improve: Rename it to the observable product outcome.
test/01_unit/compiler_core/auto_coverage_1_spec.spl:40:1: advice SSDOC-BEH-002 [structure] (-5): scenario name 'test 5' describes the test rather than its outcome
  why: Outcome names describe product behavior rather than test mechanics.
  improve: Rename it to the observable product outcome.
test/01_unit/compiler_core/auto_coverage_1_spec.spl:46:1: advice SSDOC-BEH-002 [structure] (-5): scenario name 'test 6' describes the test rather than its outcome
  why: Outcome names describe product behavior rather than test mechanics.
  improve: Rename it to the observable product outcome.
<!-- sspec-maintain:scorecard:end -->
