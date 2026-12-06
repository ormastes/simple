# QualificationReceiptV2 SDN Round-Trip & 5-Triple Release Support Matrix Projection

> Verifies the fail-closed SDN persistence boundary and Markdown support matrix projection for Simple 1.0 candidate qualification receipts: 1. Canonical `simple-qualification-receipt/2` SDN emitted by `format_qualification_receipt_v2_sdn` parses back identically through `parse_qualification_receipt_v2_sdn`, preserving every field including separated `producer_digest` and `compiler_under_test_digest`. 2. Malformed, truncated, type-corrupted, or policy-invalid SDN fails closed during parsing and validation. 3. Evaluating all 5 CI-stable `hosted_sdk` target triples admits promotion and renders a complete Markdown support matrix with per-target digests, counts, and `QUALIFIED` status. 4. Missing or blocked target receipts fail closed to `BLOCKED` and mark the affected target rows unqualified (`MISSING`, `BLOCKED`, or `FAILED`).

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 4 | 4 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# QualificationReceiptV2 SDN Round-Trip & 5-Triple Release Support Matrix Projection

Verifies the fail-closed SDN persistence boundary and Markdown support matrix projection for Simple 1.0 candidate qualification receipts: 1. Canonical `simple-qualification-receipt/2` SDN emitted by `format_qualification_receipt_v2_sdn` parses back identically through `parse_qualification_receipt_v2_sdn`, preserving every field including separated `producer_digest` and `compiler_under_test_digest`. 2. Malformed, truncated, type-corrupted, or policy-invalid SDN fails closed during parsing and validation. 3. Evaluating all 5 CI-stable `hosted_sdk` target triples admits promotion and renders a complete Markdown support matrix with per-target digests, counts, and `QUALIFIED` status. 4. Missing or blocked target receipts fail closed to `BLOCKED` and mark the affected target rows unqualified (`MISSING`, `BLOCKED`, or `FAILED`).

## At a Glance

| Field | Value |
|-------|-------|
| Feature IDs | #PROD-002 |
| Category | Release Engineering & Qualification Projection |
| Status | Active |
| Requirements | doc/02_requirements/feature/simple_1_0_production_readiness.md |
| Plan | doc/03_plan/release/1.0.0/simple_1_0_production_readiness_2026-12-06.md |
| Design | doc/05_design/simple_1_0_production_readiness_design.md |
| Research | N/A |
| Source | `test/03_system/app/release/feature/release_matrix_projection_spec.spl` |
| Updated | 2026-12-06 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview
Verifies the fail-closed SDN persistence boundary and Markdown support matrix
projection for Simple 1.0 candidate qualification receipts:
1. Canonical `simple-qualification-receipt/2` SDN emitted by
   `format_qualification_receipt_v2_sdn` parses back identically through
   `parse_qualification_receipt_v2_sdn`, preserving every field including
   separated `producer_digest` and `compiler_under_test_digest`.
2. Malformed, truncated, type-corrupted, or policy-invalid SDN fails closed
   during parsing and validation.
3. Evaluating all 5 CI-stable `hosted_sdk` target triples admits promotion and
   renders a complete Markdown support matrix with per-target digests, counts,
   and `QUALIFIED` status.
4. Missing or blocked target receipts fail closed to `BLOCKED` and mark the
   affected target rows unqualified (`MISSING`, `BLOCKED`, or `FAILED`).

## Syntax
```simple
use app.release.qualification_receipt_v2.{format_qualification_receipt_v2_sdn}
use app.release.qualification_receipt_v2_io.{
    FIVE_TRIPLE_SDK_TARGETS_V2,
    parse_qualification_receipt_v2_sdn,
    evaluate_five_triple_sdk_matrix_v2,
    render_release_support_matrix_md
}
```

## Operator workflow
```bash
bin/simple test test/03_system/app/release/feature/release_matrix_projection_spec.spl
```

## Compatibility and limitations
Operates purely on in-memory `QualificationReceiptV2` values and canonical SDN
text without reading host environment variables or spawning external processes.

## Scenarios

### QualificationReceiptV2 SDN I/O and release support matrix projection

#### SDN formatting and parsing round-trip

#### preserves every QualificationReceiptV2 field identically across format and parse

- Format a canonical QualificationReceiptV2 including escaped characters to SDN
- Parse the emitted SDN back into QualificationReceiptV2
   - Expected: parsed_res.is_ok() is true
- Verify all 23 fields match the original receipt identically
   - Expected: parsed.schema equals `orig.schema`
   - Expected: parsed.source_commit equals `orig.source_commit`
   - Expected: parsed.product_role equals `orig.product_role`
   - Expected: parsed.producer_phase equals `orig.producer_phase`
   - Expected: parsed.producer_digest equals `orig.producer_digest`
   - Expected: parsed.compiler_under_test_digest equals `orig.compiler_under_test_digest`
   - Expected: parsed.artifact_digest equals `orig.artifact_digest`
   - Expected: parsed.tools_compiler_compat equals `orig.tools_compiler_compat`
   - Expected: parsed.host_triple equals `orig.host_triple`
   - Expected: parsed.target_triple equals `orig.target_triple`
   - Expected: parsed.abi equals `orig.abi`
   - Expected: parsed.backend equals `orig.backend`
   - Expected: parsed.runtime_family equals `orig.runtime_family`
   - Expected: parsed.build_profile equals `orig.build_profile`
   - Expected: parsed.scenario_manifest_digest equals `orig.scenario_manifest_digest`
   - Expected: parsed.expected equals `orig.expected`
   - Expected: parsed.executed equals `orig.executed`
   - Expected: parsed.passed equals `orig.passed`
   - Expected: parsed.failed equals `orig.failed`
   - Expected: parsed.skipped equals `orig.skipped`
   - Expected: parsed.outcome equals `orig.outcome`
   - Expected: parsed.fallback_occurred equals `orig.fallback_occurred`
   - Expected: parsed.log_ref equals `orig.log_ref`


<details>
<summary>Executable SSpec</summary>

Runnable source: 41 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Format a canonical QualificationReceiptV2 including escaped characters to SDN")
var orig = _make_sdk_receipt("x86_64-unknown-linux-gnu", "c6c5d45db599", "linux-x64")
orig.log_ref = "ci\\logs\\\"linux\"-x64.log"
orig.fallback_occurred = true
orig.expected = 15
orig.executed = 14
orig.passed = 12
orig.failed = 2
orig.skipped = 1
orig.outcome = "failed"
val sdn = format_qualification_receipt_v2_sdn(orig)

step("Parse the emitted SDN back into QualificationReceiptV2")
val parsed_res = parse_qualification_receipt_v2_sdn(sdn)
expect(parsed_res.is_ok()).to_equal(true)
val parsed = parsed_res.unwrap()

step("Verify all 23 fields match the original receipt identically")
expect(parsed.schema).to_equal(orig.schema)
expect(parsed.source_commit).to_equal(orig.source_commit)
expect(parsed.product_role).to_equal(orig.product_role)
expect(parsed.producer_phase).to_equal(orig.producer_phase)
expect(parsed.producer_digest).to_equal(orig.producer_digest)
expect(parsed.compiler_under_test_digest).to_equal(orig.compiler_under_test_digest)
expect(parsed.artifact_digest).to_equal(orig.artifact_digest)
expect(parsed.tools_compiler_compat).to_equal(orig.tools_compiler_compat)
expect(parsed.host_triple).to_equal(orig.host_triple)
expect(parsed.target_triple).to_equal(orig.target_triple)
expect(parsed.abi).to_equal(orig.abi)
expect(parsed.backend).to_equal(orig.backend)
expect(parsed.runtime_family).to_equal(orig.runtime_family)
expect(parsed.build_profile).to_equal(orig.build_profile)
expect(parsed.scenario_manifest_digest).to_equal(orig.scenario_manifest_digest)
expect(parsed.expected).to_equal(orig.expected)
expect(parsed.executed).to_equal(orig.executed)
expect(parsed.passed).to_equal(orig.passed)
expect(parsed.failed).to_equal(orig.failed)
expect(parsed.skipped).to_equal(orig.skipped)
expect(parsed.outcome).to_equal(orig.outcome)
expect(parsed.fallback_occurred).to_equal(orig.fallback_occurred)
expect(parsed.log_ref).to_equal(orig.log_ref)
```

</details>

#### fails closed on missing, malformed, or tampered SDN payloads

- Build a baseline valid SDN payload for targeted tampering mutations
   - Expected: parse_qualification_receipt_v2_sdn(valid_sdn).is_ok() is true
- Reject empty SDN and SDN missing a required field
   - Expected: parse_qualification_receipt_v2_sdn("").is_err() is true
   - Expected: parse_qualification_receipt_v2_sdn(missing_digest).is_err() is true
   - Expected: parse_qualification_receipt_v2_sdn(missing_skipped).is_err() is true
- Reject invalid integers, booleans, quotes, unknown fields, and Phase < 3
   - Expected: parse_qualification_receipt_v2_sdn(bad_int).is_err() is true
   - Expected: parse_qualification_receipt_v2_sdn(bad_count).is_err() is true
   - Expected: parse_qualification_receipt_v2_sdn(bad_bool).is_err() is true
   - Expected: parse_qualification_receipt_v2_sdn(bad_quote).is_err() is true
   - Expected: parse_qualification_receipt_v2_sdn(injected_field).is_err() is true
   - Expected: parse_qualification_receipt_v2_sdn(low_phase).is_err() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 26 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Build a baseline valid SDN payload for targeted tampering mutations")
val valid_sdn = format_qualification_receipt_v2_sdn(
    _make_sdk_receipt("x86_64-unknown-linux-gnu", "c6c5d45db599", "linux-x64")
)
expect(parse_qualification_receipt_v2_sdn(valid_sdn).is_ok()).to_equal(true)

step("Reject empty SDN and SDN missing a required field")
expect(parse_qualification_receipt_v2_sdn("").is_err()).to_equal(true)
val missing_digest = valid_sdn.replace("  producer_digest: \"sha256:producer-linux-x64\"\n", "")
expect(parse_qualification_receipt_v2_sdn(missing_digest).is_err()).to_equal(true)
val missing_skipped = valid_sdn.replace("    skipped: 0\n", "")
expect(parse_qualification_receipt_v2_sdn(missing_skipped).is_err()).to_equal(true)

step("Reject invalid integers, booleans, quotes, unknown fields, and Phase < 3")
val bad_int = valid_sdn.replace("producer_phase: 4", "producer_phase: four")
expect(parse_qualification_receipt_v2_sdn(bad_int).is_err()).to_equal(true)
val bad_count = valid_sdn.replace("executed: 12", "executed: 12x")
expect(parse_qualification_receipt_v2_sdn(bad_count).is_err()).to_equal(true)
val bad_bool = valid_sdn.replace("fallback_occurred: false", "fallback_occurred: yes")
expect(parse_qualification_receipt_v2_sdn(bad_bool).is_err()).to_equal(true)
val bad_quote = valid_sdn.replace("log_ref: \"ci/logs/x86_64-unknown-linux-gnu.log\"", "log_ref: \"unterminated")
expect(parse_qualification_receipt_v2_sdn(bad_quote).is_err()).to_equal(true)
val injected_field = valid_sdn + "  rogue_field: \"injected\"\n"
expect(parse_qualification_receipt_v2_sdn(injected_field).is_err()).to_equal(true)
val low_phase = valid_sdn.replace("producer_phase: 4", "producer_phase: 2")
expect(parse_qualification_receipt_v2_sdn(low_phase).is_err()).to_equal(true)
```

</details>

#### 5-triple CI-stable SDK union matrix projection

#### admits a complete 5-triple receipt set and renders producer and SUT digests for every target

- Round-trip all 5 CI-stable SDK receipts through SDN format and parse
   - Expected: parsed.is_ok() is true
- Evaluate the 5-triple hosted_sdk union promotion gate
   - Expected: decision.admitted is true
   - Expected: decision.qualified_targets.len() equals `5`
   - Expected: decision.missing_targets.len() equals `0`
- Render the Markdown release support matrix and verify every target row


<details>
<summary>Executable SSpec</summary>

Runnable source: 30 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Round-trip all 5 CI-stable SDK receipts through SDN format and parse")
val commit = "c6c5d45db599"
var parsed_receipts: [QualificationReceiptV2] = []
for r in _all_five_receipts(commit):
    val sdn = format_qualification_receipt_v2_sdn(r)
    val parsed = parse_qualification_receipt_v2_sdn(sdn)
    expect(parsed.is_ok()).to_equal(true)
    parsed_receipts.push(parsed.unwrap())

step("Evaluate the 5-triple hosted_sdk union promotion gate")
val decision = evaluate_five_triple_sdk_matrix_v2(commit, parsed_receipts)
expect(decision.admitted).to_equal(true)
expect(decision.qualified_targets.len()).to_equal(5)
expect(decision.missing_targets.len()).to_equal(0)

step("Render the Markdown release support matrix and verify every target row")
val md = render_release_support_matrix_md(
    commit,
    "hosted_sdk",
    FIVE_TRIPLE_SDK_TARGETS_V2,
    parsed_receipts,
    decision
)
expect(md).to_contain("**Promotion Verdict:** `ADMITTED`")
expect(md).to_contain("**Qualified Targets:** 5/5")
expect(md).to_contain("| `x86_64-unknown-linux-gnu` | `hosted_sdk` | `llvm` | `nogc_sync_mut` | `sha256:producer-linux-x64` | `sha256:sut-linux-x64` | 12/12/12 | QUALIFIED |")
expect(md).to_contain("| `aarch64-unknown-linux-gnu` | `hosted_sdk` | `llvm` | `nogc_sync_mut` | `sha256:producer-linux-arm64` | `sha256:sut-linux-arm64` | 12/12/12 | QUALIFIED |")
expect(md).to_contain("| `aarch64-apple-darwin` | `hosted_sdk` | `llvm` | `nogc_sync_mut` | `sha256:producer-darwin-arm64` | `sha256:sut-darwin-arm64` | 12/12/12 | QUALIFIED |")
expect(md).to_contain("| `x86_64-pc-windows-gnu` | `hosted_sdk` | `llvm` | `nogc_sync_mut` | `sha256:producer-win-gnu` | `sha256:sut-win-gnu` | 12/12/12 | QUALIFIED |")
expect(md).to_contain("| `x86_64-pc-windows-msvc` | `hosted_sdk` | `llvm` | `nogc_sync_mut` | `sha256:producer-win-msvc` | `sha256:sut-win-msvc` | 12/12/12 | QUALIFIED |")
```

</details>

#### blocks promotion and marks target rows unqualified when Windows MSVC is missing or ARM64 is blocked

- Evaluate a 4-triple set missing x86_64-pc-windows-msvc
   - Expected: missing_decision.admitted is false
   - Expected: missing_decision.missing_targets equals `["x86_64-pc-windows-msvc"]`
- Evaluate a 5-triple set where aarch64-unknown-linux-gnu is blocked (executed=0)
   - Expected: blocked_decision.admitted is false
   - Expected: blocked_decision.missing_targets equals `["aarch64-unknown-linux-gnu"]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 51 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Evaluate a 4-triple set missing x86_64-pc-windows-msvc")
val commit = "c6c5d45db599"
val without_msvc: [QualificationReceiptV2] = [
    _make_sdk_receipt("x86_64-unknown-linux-gnu", commit, "linux-x64"),
    _make_sdk_receipt("aarch64-unknown-linux-gnu", commit, "linux-arm64"),
    _make_sdk_receipt("aarch64-apple-darwin", commit, "darwin-arm64"),
    _make_sdk_receipt("x86_64-pc-windows-gnu", commit, "win-gnu")
]
val missing_decision = evaluate_five_triple_sdk_matrix_v2(commit, without_msvc)
expect(missing_decision.admitted).to_equal(false)
expect(missing_decision.missing_targets).to_equal(["x86_64-pc-windows-msvc"])

val missing_md = render_release_support_matrix_md(
    commit,
    "hosted_sdk",
    FIVE_TRIPLE_SDK_TARGETS_V2,
    without_msvc,
    missing_decision
)
expect(missing_md).to_contain("**Promotion Verdict:** `BLOCKED`")
expect(missing_md).to_contain("**Qualified Targets:** 4/5")
expect(missing_md).to_contain("| `x86_64-pc-windows-msvc` | `hosted_sdk` | - | - | - | - | - | MISSING |")
expect(missing_md).to_contain("## Blocking Reasons")

step("Evaluate a 5-triple set where aarch64-unknown-linux-gnu is blocked (executed=0)")
var blocked_arm64 = _make_sdk_receipt("aarch64-unknown-linux-gnu", commit, "linux-arm64")
blocked_arm64.outcome = "blocked"
blocked_arm64.executed = 0
blocked_arm64.passed = 0
val with_blocked_arm64: [QualificationReceiptV2] = [
    _make_sdk_receipt("x86_64-unknown-linux-gnu", commit, "linux-x64"),
    blocked_arm64,
    _make_sdk_receipt("aarch64-apple-darwin", commit, "darwin-arm64"),
    _make_sdk_receipt("x86_64-pc-windows-gnu", commit, "win-gnu"),
    _make_sdk_receipt("x86_64-pc-windows-msvc", commit, "win-msvc")
]
val blocked_decision = evaluate_five_triple_sdk_matrix_v2(commit, with_blocked_arm64)
expect(blocked_decision.admitted).to_equal(false)
expect(blocked_decision.missing_targets).to_equal(["aarch64-unknown-linux-gnu"])

val blocked_md = render_release_support_matrix_md(
    commit,
    "hosted_sdk",
    FIVE_TRIPLE_SDK_TARGETS_V2,
    with_blocked_arm64,
    blocked_decision
)
expect(blocked_md).to_contain("**Promotion Verdict:** `BLOCKED`")
expect(blocked_md).to_contain("**Qualified Targets:** 4/5")
expect(blocked_md).to_contain("| `aarch64-unknown-linux-gnu` | `hosted_sdk` | `llvm` | `nogc_sync_mut` | `sha256:producer-linux-arm64` | `sha256:sut-linux-arm64` | 0/0/12 | BLOCKED |")
expect(blocked_md).to_contain("non-passing outcome (blocked) for aarch64-unknown-linux-gnu")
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
