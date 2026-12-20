# collection_planner_options_spec

> Executable spec of how the typed collection planner controls

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 4 | 4 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# collection_planner_options_spec

Executable spec of how the typed collection planner controls

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Source | `test/01_unit/app/cli/collection_planner_options_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Executable spec of how the typed collection planner controls
`--collection-policy` and `--collection-memory-budget` travel from the
`native-build` command line into a planner option record. Owners are the CLI
maintainers of `src/app/cli/collection_planner_options.spl` and the native
build option validator; readers are compiler authors who need to know which
spellings are accepted, which are refused, and which controls change the
native build cache identity.
## Operator workflow
Run: bin/simple test test/01_unit/app/cli/collection_planner_options_spec.spl
Each scenario passes literal argument vectors to `collection_planner_options`,
`cli_native_build_option_error`, `native_build_has_entry` and
`focused_native_build_error`; no files are written and no build is started.
## Compatibility and limitations
Only option parsing and fingerprinting are pinned here. The planner that
consumes the policy and budget is covered by the collection planner specs.
The budget is an i64 byte count, so decimal text above 9223372036854775807,
signs, fractions and empty values are outside the accepted grammar.
## Verification guidance and troubleshooting
A failure in the first scenario means the separated and equals spellings no
longer produce the same record or fingerprint. A failure in the second means a
malformed or duplicated control slipped through as a valid option. A failure in
the third means a control value leaked into entry-file discovery or stopped
changing the cache fingerprint. A failure in the last means the focused
bootstrap build silently drops planner controls.

## Scenarios

### native typed collection planner option transport

#### admits equivalent separated and equals forms with a bounded memory budget

- Parse the separated and the equals spelling of the same policy and budget
- Check both records agree, share one fingerprint, and pass native-build option validation
   - Expected: split.error equals ``
   - Expected: split.policy equals `critical`
   - Expected: split.memory_budget_bytes equals `4096)  # oracle: the literal budget argument 4096 bytes is echoed into the re... (full value in folded executable source)`
   - Expected: collection_planner_fingerprint(split) equals `collection_planner_fingerprint(joined)`
   - Expected: cli_native_build_option_error(["main.spl", "--collection-policy", "critical", "--collection-memory-budget=4096"]) equals ``


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-005
step("Parse the separated and the equals spelling of the same policy and budget")
val split = collection_planner_options(["--collection-policy", "critical", "--collection-memory-budget", "4096"])
val joined = collection_planner_options(["--collection-policy=critical", "--collection-memory-budget=4096"])
step("Check both records agree, share one fingerprint, and pass native-build option validation")
expect(split.error).to_equal("")
expect(split.policy).to_equal("critical")
expect(split.memory_budget_bytes).to_equal(4096)  # oracle: the literal budget argument 4096 bytes is echoed into the record
expect(collection_planner_fingerprint(split)).to_equal(collection_planner_fingerprint(joined))
expect(cli_native_build_option_error(["main.spl", "--collection-policy", "critical", "--collection-memory-budget=4096"])).to_equal("")
```

</details>

#### rejects unsupported policies duplicates missing negative and overflowing budgets

- Feed every unsupported, duplicated, missing, negative, overflowing or malformed control and require an error
- Check the largest i64 budget and zero are the only boundary values still admitted
   - Expected: collection_planner_options(["--collection-memory-budget=9223372036854775807"]).memory_budget_bytes equals `9223372036854775807)  # oracle: 9223372036854775807 is i64 max, the largest b... (full value in folded executable source)`
   - Expected: collection_planner_options(["--collection-memory-budget=0"]).memory_budget_bytes equals `0)  # oracle: zero bytes is a legal explicit budget and parses back to 0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Feed every unsupported, duplicated, missing, negative, overflowing or malformed control and require an error")
for args in [
    ["--collection-policy=fast"], ["--collection-policy"],
    ["--collection-policy=moderate", "--collection-policy=strict"],
    ["--collection-memory-budget="], ["--collection-memory-budget=-1"],
    ["--collection-memory-budget=9223372036854775808"],
    ["--collection-memory-budget=18446744073709551616"],
    ["--collection-memory-budget=1.5"], ["--collection-memory-budget=+1"],
    ["--collection-memory-budget=0", "--collection-memory-budget=0"]
]:
    expect(collection_planner_options(args).error != "").to_be(true)
step("Check the largest i64 budget and zero are the only boundary values still admitted")
expect(collection_planner_options(["--collection-memory-budget=9223372036854775807"]).memory_budget_bytes).to_equal(9223372036854775807)  # oracle: 9223372036854775807 is i64 max, the largest budget the option grammar admits
expect(collection_planner_options(["--collection-memory-budget=0"]).memory_budget_bytes).to_equal(0)  # oracle: zero bytes is a legal explicit budget and parses back to 0
```

</details>

#### keeps option values out of positional entry discovery and distinguishes cache semantics

- Ask whether each planner flag consumes the next argument and whether entry discovery sees its value
- Compare the default fingerprint with the fingerprints of changed policy and budget


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Ask whether each planner flag consumes the next argument and whether entry discovery sees its value")
expect(native_build_is_value_consuming_flag("--collection-policy")).to_be(true)
expect(native_build_is_value_consuming_flag("--collection-memory-budget")).to_be(true)
expect(native_build_has_entry(["--collection-policy", "critical", "--collection-memory-budget", "1024"])).to_be(false)
step("Compare the default fingerprint with the fingerprints of changed policy and budget")
val initial = collection_planner_fingerprint(collection_planner_options([]))
expect(collection_planner_fingerprint(collection_planner_options(["--collection-policy=robust"])) == initial).to_be(false)
expect(collection_planner_fingerprint(collection_planner_options(["--collection-memory-budget=0"])) == initial).to_be(false)
```

</details>

#### rejects planner controls on focused bootstrap instead of silently dropping them

- Run the focused bootstrap validator with a planner control and read its message


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Run the focused bootstrap validator with a planner control and read its message")
expect(focused_native_build_error(["--entry=main.spl", "--output=main", "--collection-policy=moderate"])).to_contain("does not support collection planner controls")
expect(collection_planner_options(["--", "--collection-policy=invalid"]).specified).to_be(false)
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


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-PSC-005`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `4847440704fa17d79bdb63c765ca706d0d24b59f0f91400436867901528e96bd`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `4847440704fa17d79bdb63c765ca706d0d24b59f0f91400436867901528e96bd`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `4847440704fa17d79bdb63c765ca706d0d24b59f0f91400436867901528e96bd`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **93/100**; effective score: **93/100**; blockers: **0**.

SSpec documentization score: 93/100
source: 01_unit/app/cli/collection_planner_options_spec.spl
mirror: doc/06_spec/01_unit/app/cli/collection_planner_options_spec.md (current)
findings: 4 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=70 coverage=100 maintainability=80
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
01_unit/app/cli/collection_planner_options_spec.spl:42:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'admits equivalent separated and equals forms with a bounded memory budget' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/app/cli/collection_planner_options_spec.spl:54:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'rejects unsupported policies duplicates missing negative and overflowing budgets' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/app/cli/collection_planner_options_spec.spl:70:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'keeps option values out of positional entry discovery and distinguishes cache semantics' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
doc/06_spec/01_unit/app/cli/collection_planner_options_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions, evidence
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
