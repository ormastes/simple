# JIT and loader execution acceptance

**Status:** AUTHORED_UNRUN. **Document kind:** AUTHORED_MANUAL, not generated output.

**Requirements:** REQ-01, REQ-14. **Authored scenarios:** 6; this count is source inventory, not executed cases.

**Source:** [execution_spec.spl](../../../../../test/03_system/compiler/jit_loader_acceptance/execution_spec.spl).

**Source SHA-256:** `33e6ff9eb9a3ab5968ee0ef8dd0c717270f4feda1eb6c0e1061a0693a843d210`.

This manual describes expected public CLI behavior. No scenario outputs or successful execution are asserted here. Canonical docgen is BLOCKED: the one RC71 smoke requested 180 seconds, loaded a 2,110-file closure and reached parsing 10 files before supervisor termination; observed wall including termination was 196.295 seconds. No manual was produced and stub status is UNKNOWN. Local-only diagnostic receipt: `build/jit-loader-evidence/manual-docgen-smoke-20261202/receipt.sdn` (ignored artifact; not a GitHub link).

The [retained diagnostic receipt](../../../../../doc/09_report/compiler/evidence/jit_loader_acceptance_docgen_2026-12-02.sdn) preserves the actual supervisor result without reclassifying it as generator success.

## Prerequisites

Qualify an identified native SSpec test image and its producer/runtime separately from the local CLI that the scenarios launch. Configure `SIMPLE_ACCEPTANCE_CLI` to that separate admitted CLI executable. The caller must retain and admit its source, binary and provider provenance; the helper does not perform provenance admission. Pointing this selector at the running test image deliberately returns an infrastructure error rather than recursively launching that image as a CLI.

On Windows, the SSpec runtime must provide the current native captured-child environment/snapshot operations used by `process_run_bounded_environment_v1`. An interpreter with an unbound environment provider cannot qualify these process scenarios. Missing prerequisites fail and return; they are not counted as successful refusals of the user program.

## Scenarios

### should execute the marker when interpretation is explicitly selected and strict mode is disabled

1. Run the same marker fixture used by the strict rejection scenarios.
   - Expected: exit status `0`; stdout contains the complete line `acceptance-user-body-entered`; stderr contains the complete receipt line `simple_execution_mode_v1 requested=interpreter actual=interpreter fallback=false` after CR normalization.

### should refuse the currently unqualified native source route before user code

1. Request native execution through the source route without a qualified provider.
   - Expected: status `1`, diagnostic containing `E-EXECUTION-NATIVE-REQUIRED:`, no user-body marker and no execution-mode receipt. This is a refusal-path check, not controlled missing-provider injection or native-success evidence.

### should reject explicit interpreter selection combined with strict native execution

1. Combine incompatible engine selections.
   - Expected: status `1`, diagnostic containing `E-EXECUTION-INTENT-CONFLICT:`, and no user-body marker.

### should preserve arithmetic and recursive results in explicit interpretation

1. Run the semantic fixture with explicit interpretation.
   - Expected: status `0`, `arithmetic=8386560`, `fib20=6765`, and `requested=interpreter actual=interpreter fallback=false`. These literal results are independent mathematical oracles, not comparisons with a second invocation of the interpreter.

### should preserve recursion base cases through direct source invocation

1. Invoke the same source directly and inspect both base cases.
   - Expected: status `0`, `fib0=0 fib1=1`, and `fib20=6765`.

### should retain a strict requirement on inline code without executing its effects

1. Request inline source while whole-program native execution is required.
   - Expected: status `1`, `E-EXECUTION-NATIVE-REQUIRED:`, and no `acceptance-user-body-entered` output from the inline print.

<details>
<summary>Executable ownership and evidence limits</summary>

The [shared helper](../../../../../test/helpers/jit_loader_acceptance_v1.spl) invokes the existing strict-execution process fixture with an explicit executable override. It rejects `.spl` sources, linked leaf/ancestor paths, unavailable final identities and the current test image's canonical executable identity. These path checks are not artifact/provenance authentication. The fixture pins child `SIMPLE_BINARY` and `SIMPLE_BIN` to the selected CLI and supplies explicit engine/strictness settings. The default behavior of other strict-fixture callers remains unchanged.

The helper preserves signed crash statuses; only status `-1` with the fixture's explicit `fixture blocked:` sentinel becomes an infrastructure error. Every error branch records failure and returns. Marker and arithmetic/recursion fixtures are shared across entry forms.

An interpreter receipt is expected only after successful interpretation. These scenarios do not authenticate native artifacts, published generations or native-entry witnesses, establish ABI breadth, resolve the entire historical recursion regression, or measure Bun throughput/HotSpot startup. Those remain separate gates. The native-refusal scenario cannot stand in for strict native success.

</details>
