# Auto Coverage 2 Specification

> Tests covering Auto Coverage.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 5 | 5 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Auto Coverage 2 Specification

## Scenarios

### Auto Coverage

#### maps default options to Release build mode

- maps default options to Release build mode


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val opts = compileoptions_default_options()
expect(opts.target).to_equal(CodegenTarget.Host)
expect(opts.opt_level).to_equal(OptimizationLevel.Speed)
expect(compileoptions_mode(opts)).to_equal(BuildMode.Release)
```

</details>

#### maps debug options to Debug build mode with MIR enabled

- maps debug options to Debug build mode with MIR enabled


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val opts = compileoptions_debug_options()
expect(opts.debug_info).to_equal(true)
expect(opts.emit_mir).to_equal(true)
expect(compileoptions_mode(opts)).to_equal(BuildMode.Debug)
```

</details>

#### overrides target without mutating original options

- overrides target without mutating original options


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val base = compileoptions_default_options()
val aarch = compileoptions_with_target(base, CodegenTarget.AArch64)
val riscv = compileoptions_with_target(base, CodegenTarget.Riscv64)
expect(base.target).to_equal(CodegenTarget.Host)
expect(aarch.target).to_equal(CodegenTarget.AArch64)
expect(riscv.target).to_equal(CodegenTarget.Riscv64)
```

</details>

#### overrides optimization level and recomputes build mode

- overrides optimization level and recomputes build mode


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val base = compileoptions_release_options()
expect(compileoptions_mode(base)).to_equal(BuildMode.Release)
val dbg = compileoptions_with_optimization(base, OptimizationLevel.Debug)
expect(dbg.opt_level).to_equal(OptimizationLevel.Debug)
expect(compileoptions_mode(dbg)).to_equal(BuildMode.Debug)
```

</details>

#### formats distinct BackendKind values deterministically

- formats distinct BackendKind values deterministically


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
check(BackendKind.Cranelift.to_text() == "cranelift")
check(BackendKind.Llvm.to_text() == "llvm")
check(BackendKind.Vhdl.to_text() == "vhdl")
check(BackendKind.CCodegen.to_text() == "c")
check(BackendKind.Interpreter.to_text() == "interpreter")
```

</details>

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler_core/auto_coverage_2_spec.spl` |
| Updated | 2026-08-26 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

Tests covering Auto Coverage.
- Auto Coverage

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 5 |
| Active scenarios | 5 |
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
source: test/01_unit/compiler_core/auto_coverage_2_spec.spl
mirror: doc/06_spec/01_unit/compiler_core/auto_coverage_2_spec.md (current)
findings: 11 blockers: 0
  narrative=100 structure=70 oracle=100
  traceability=100 evidence=70 coverage=100 maintainability=70
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
doc/06_spec/01_unit/compiler_core/auto_coverage_2_spec.md:1:1: advice SSDOC-MNT-005 [maintainability] (-10): generated manual lacks verification or troubleshooting guidance
  why: Operators need recovery and evidence interpretation guidance.
  improve: Author verification and recovery facts in SSpec and regenerate.
doc/06_spec/01_unit/compiler_core/auto_coverage_2_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: purpose, audience, scope, assumptions/preconditions, primary workflow, unsupported/limitations, recovery/troubleshooting
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
test/01_unit/compiler_core/auto_coverage_2_spec.spl:18:1: advice SSDOC-BEH-002 [structure] (-5): scenario name 'test 1' describes the test rather than its outcome
  why: Outcome names describe product behavior rather than test mechanics.
  improve: Rename it to the observable product outcome.
test/01_unit/compiler_core/auto_coverage_2_spec.spl:18:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'test 1' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
test/01_unit/compiler_core/auto_coverage_2_spec.spl:23:1: advice SSDOC-BEH-002 [structure] (-5): scenario name 'test 2' describes the test rather than its outcome
  why: Outcome names describe product behavior rather than test mechanics.
  improve: Rename it to the observable product outcome.
test/01_unit/compiler_core/auto_coverage_2_spec.spl:23:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'test 2' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
test/01_unit/compiler_core/auto_coverage_2_spec.spl:28:1: advice SSDOC-BEH-002 [structure] (-5): scenario name 'test 3' describes the test rather than its outcome
  why: Outcome names describe product behavior rather than test mechanics.
  improve: Rename it to the observable product outcome.
test/01_unit/compiler_core/auto_coverage_2_spec.spl:28:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'test 3' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
test/01_unit/compiler_core/auto_coverage_2_spec.spl:34:1: advice SSDOC-BEH-002 [structure] (-5): scenario name 'test 4' describes the test rather than its outcome
  why: Outcome names describe product behavior rather than test mechanics.
  improve: Rename it to the observable product outcome.
test/01_unit/compiler_core/auto_coverage_2_spec.spl:40:1: advice SSDOC-BEH-002 [structure] (-5): scenario name 'test 5' describes the test rather than its outcome
  why: Outcome names describe product behavior rather than test mechanics.
  improve: Rename it to the observable product outcome.
test/01_unit/compiler_core/auto_coverage_2_spec.spl:46:1: advice SSDOC-BEH-002 [structure] (-5): scenario name 'test 6' describes the test rather than its outcome
  why: Outcome names describe product behavior rather than test mechanics.
  improve: Rename it to the observable product outcome.
<!-- sspec-maintain:scorecard:end -->
