# Cross-Engine Semantic Parity Runner & SDN Receipt

> Verifies the executable cross-engine language contract probe and fail-closed SDN parity receipt (`simple-engine-parity-receipt/1`): 1. Runs the frozen language contract fixture `test/fixtures/release_1_0/lang_contract_probe/probe.spl` under explicit `interpreter` execution with fallback disabled and confirms line-by-line agreement against independently authored `expected.txt` (struct value copy vs. mutation, nested list/struct extraction, 24-entry dict resize/overwrite/ remove/reinsert order, signed integer division, empty range, non-ASCII UTF-8 operations, and builtin `Option` vs. user generic enum matching), emitting `outcome: passed` and `fallback_disabled: true` in the SDN receipt. 2. Runs against a mismatched expected-output fixture and verifies the runner reports `outcome: diverged` with the exact `first_diff_line` in both the receipt struct and formatted SDN output. 3. Invokes the runner with a missing binary path or an unsupported engine name and confirms fail-closed `outcome: blocked` receipts with `fallback_disabled: true` and zero silent fallback.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 4 | 4 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Cross-Engine Semantic Parity Runner & SDN Receipt

Verifies the executable cross-engine language contract probe and fail-closed SDN parity receipt (`simple-engine-parity-receipt/1`): 1. Runs the frozen language contract fixture `test/fixtures/release_1_0/lang_contract_probe/probe.spl` under explicit `interpreter` execution with fallback disabled and confirms line-by-line agreement against independently authored `expected.txt` (struct value copy vs. mutation, nested list/struct extraction, 24-entry dict resize/overwrite/ remove/reinsert order, signed integer division, empty range, non-ASCII UTF-8 operations, and builtin `Option` vs. user generic enum matching), emitting `outcome: passed` and `fallback_disabled: true` in the SDN receipt. 2. Runs against a mismatched expected-output fixture and verifies the runner reports `outcome: diverged` with the exact `first_diff_line` in both the receipt struct and formatted SDN output. 3. Invokes the runner with a missing binary path or an unsupported engine name and confirms fail-closed `outcome: blocked` receipts with `fallback_disabled: true` and zero silent fallback.

## At a Glance

| Field | Value |
|-------|-------|
| Feature IDs | #PROD-004 |
| Category | Compiler |
| Status | Active |
| Requirements | doc/02_requirements/feature/simple_1_0_production_readiness.md |
| Plan | doc/03_plan/release/1.0.0/simple_1_0_production_readiness_2026-12-06.md |
| Design | doc/05_design/simple_1_0_production_readiness_design.md |
| Research | N/A |
| Source | `test/03_system/compiler/cross_engine_parity_receipt_spec.spl` |
| Updated | 2026-12-06 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview
Verifies the executable cross-engine language contract probe and fail-closed
SDN parity receipt (`simple-engine-parity-receipt/1`):
1. Runs the frozen language contract fixture
   `test/fixtures/release_1_0/lang_contract_probe/probe.spl` under explicit
   `interpreter` execution with fallback disabled and confirms line-by-line
   agreement against independently authored `expected.txt` (struct value copy
   vs. mutation, nested list/struct extraction, 24-entry dict resize/overwrite/
   remove/reinsert order, signed integer division, empty range, non-ASCII UTF-8
   operations, and builtin `Option` vs. user generic enum matching), emitting
   `outcome: passed` and `fallback_disabled: true` in the SDN receipt.
2. Runs against a mismatched expected-output fixture and verifies the runner
   reports `outcome: diverged` with the exact `first_diff_line` in both the
   receipt struct and formatted SDN output.
3. Invokes the runner with a missing binary path or an unsupported engine name
   and confirms fail-closed `outcome: blocked` receipts with `fallback_disabled: true`
   and zero silent fallback.

## Syntax
```simple
use app.test.language_contract_runner.{
    ENGINE_PARITY_RECEIPT_SCHEMA_V1,
    EngineParityReceiptV1,
    run_language_contract_probe_v1,
    format_engine_parity_receipt_sdn
}
```

## Operator workflow
```bash
SIMPLE_LIB=src SIMPLE_BINARY=bin/local/simple bin/local/simple test test/03_system/compiler/cross_engine_parity_receipt_spec.spl
```

## Compatibility and limitations
Spawns isolated child processes via `env` and
`std.nogc_sync_mut.io.process_ops.process_run` with explicit
`SIMPLE_EXECUTION_MODE` and `SIMPLE_NO_FALLBACK=1` so the parent test runner's
environment is never mutated.

## Scenarios

### Cross-engine language contract probe and SDN parity receipt

#### live interpreter execution against frozen expected fixture

#### passes line-by-line parity and emits passed SDN receipt with fallback disabled

- Resolve the active Simple runner binary and execute probe.spl in explicit interpreter mode
- Verify receipt struct fields record exact 12-line match with no diff and fallback disabled
   - Expected: receipt.schema equals `ENGINE_PARITY_RECEIPT_SCHEMA_V1`
   - Expected: receipt.engine equals `interpreter`
   - Expected: receipt.fallback_disabled is true
   - Expected: receipt.outcome equals `passed`
   - Expected: receipt.first_diff_line equals ``
   - Expected: receipt.expected_lines.len() equals `12`
   - Expected: receipt.actual_lines.len() equals `12`
- Format the SDN receipt and confirm schema, outcome: passed, and fallback_disabled: true


<details>
<summary>Executable SSpec</summary>

Runnable source: 27 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Resolve the active Simple runner binary and execute probe.spl in explicit interpreter mode")
val runner_bin = resolve_runner_binary()
val receipt = run_language_contract_probe_v1(
    runner_bin,
    "interpreter",
    PROBE_FIXTURE_PATH,
    EXPECTED_FIXTURE_PATH
)

step("Verify receipt struct fields record exact 12-line match with no diff and fallback disabled")
expect(receipt.schema).to_equal(ENGINE_PARITY_RECEIPT_SCHEMA_V1)
expect(receipt.engine).to_equal("interpreter")
expect(receipt.fallback_disabled).to_equal(true)
expect(receipt.outcome).to_equal("passed")
expect(receipt.first_diff_line).to_equal("")
expect(receipt.expected_lines.len()).to_equal(12)
expect(receipt.actual_lines.len()).to_equal(12)

step("Format the SDN receipt and confirm schema, outcome: passed, and fallback_disabled: true")
val sdn = format_engine_parity_receipt_sdn(receipt)
expect(sdn).to_contain("schema: simple-engine-parity-receipt/1")
expect(sdn).to_contain("engine: interpreter")
expect(sdn).to_contain("fallback_disabled: true")
expect(sdn).to_contain("outcome: passed")
expect(sdn).to_contain("expected_lines_count: 12")
expect(sdn).to_contain("actual_lines_count: 12")
expect(sdn).to_contain("first_diff_line: \"\"")
```

</details>

#### divergence detection on mismatched expected output

#### reports outcome diverged and exact first_diff_line when expected fixture disagrees

- Create a temporary expected fixture with line 4 altered to extract_mut_y=999
- Verify receipt reports outcome diverged and identifies exact line 4 mismatch
   - Expected: receipt.outcome equals `diverged`
   - Expected: receipt.fallback_disabled is true
   - Expected: receipt.first_diff_line equals `expected_diff`
- Format the SDN receipt and confirm diverged outcome and exact first_diff_line


<details>
<summary>Executable SSpec</summary>

Runnable source: 23 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Create a temporary expected fixture with line 4 altered to extract_mut_y=999")
val runner_bin = resolve_runner_binary()
val mismatch_path = write_mismatched_expected_fixture()
val receipt = run_language_contract_probe_v1(
    runner_bin,
    "interpreter",
    PROBE_FIXTURE_PATH,
    mismatch_path
)
if file_exists(mismatch_path):
    file_delete(mismatch_path)

step("Verify receipt reports outcome diverged and identifies exact line 4 mismatch")
val expected_diff = "line 4: expected 'extract_mut_y=999' actual 'extract_mut_y=40'"
expect(receipt.outcome).to_equal("diverged")
expect(receipt.fallback_disabled).to_equal(true)
expect(receipt.first_diff_line).to_equal(expected_diff)

step("Format the SDN receipt and confirm diverged outcome and exact first_diff_line")
val sdn = format_engine_parity_receipt_sdn(receipt)
expect(sdn).to_contain("outcome: diverged")
expect(sdn).to_contain("fallback_disabled: true")
expect(sdn).to_contain(expected_diff)
```

</details>

#### fail-closed blocked receipts without silent fallback

#### returns outcome blocked when runner binary is missing

- Invoke run_language_contract_probe_v1 with a non-existent runner binary path
- Verify fail-closed blocked receipt with fallback_disabled true and zero executed output
   - Expected: receipt.outcome equals `blocked`
   - Expected: receipt.fallback_disabled is true
   - Expected: receipt.actual_lines.len() equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 18 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Invoke run_language_contract_probe_v1 with a non-existent runner binary path")
val missing_bin = "/tmp/nonexistent_simple_runner_binary_999999"
val receipt = run_language_contract_probe_v1(
    missing_bin,
    "interpreter",
    PROBE_FIXTURE_PATH,
    EXPECTED_FIXTURE_PATH
)

step("Verify fail-closed blocked receipt with fallback_disabled true and zero executed output")
expect(receipt.outcome).to_equal("blocked")
expect(receipt.fallback_disabled).to_equal(true)
expect(receipt.actual_lines.len()).to_equal(0)
expect(receipt.first_diff_line).to_contain("runner binary missing")

val sdn = format_engine_parity_receipt_sdn(receipt)
expect(sdn).to_contain("outcome: blocked")
expect(sdn).to_contain("fallback_disabled: true")
```

</details>

#### returns outcome blocked when an unsupported engine is requested

- Invoke run_language_contract_probe_v1 with unsupported engine name wasm-unsupported
- Verify fail-closed blocked receipt with no silent fallback to interpreter
   - Expected: receipt.outcome equals `blocked`
   - Expected: receipt.fallback_disabled is true
   - Expected: receipt.actual_lines.len() equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 19 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Invoke run_language_contract_probe_v1 with unsupported engine name wasm-unsupported")
val runner_bin = resolve_runner_binary()
val receipt = run_language_contract_probe_v1(
    runner_bin,
    "wasm-unsupported",
    PROBE_FIXTURE_PATH,
    EXPECTED_FIXTURE_PATH
)

step("Verify fail-closed blocked receipt with no silent fallback to interpreter")
expect(receipt.outcome).to_equal("blocked")
expect(receipt.fallback_disabled).to_equal(true)
expect(receipt.actual_lines.len()).to_equal(0)
expect(receipt.first_diff_line).to_contain("unsupported engine")

val sdn = format_engine_parity_receipt_sdn(receipt)
expect(sdn).to_contain("outcome: blocked")
expect(sdn).to_contain("fallback_disabled: true")
expect(sdn).to_contain("engine: wasm-unsupported")
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 4 |
| Active scenarios | 4 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


## Related Documentation

- **Requirements:** `doc/02_requirements/feature/simple_1_0_production_readiness.md`
- **Plan:** `doc/03_plan/release/1.0.0/simple_1_0_production_readiness_2026-12-06.md`
- **Design:** `doc/05_design/simple_1_0_production_readiness_design.md`


</details>
