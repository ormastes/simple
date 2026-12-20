# perf_facts_access_registry_spec

> Purpose: Keep the shared MIR def/use visitor synchronized with the generated opcode registry.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 2 | 2 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# perf_facts_access_registry_spec

Purpose: Keep the shared MIR def/use visitor synchronized with the generated opcode registry.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/mir_opt/perf_facts_access_registry_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Purpose: Keep the shared MIR def/use visitor synchronized with the generated opcode registry.
Audience: MIR and optimizer maintainers adding or changing instruction variants,
who own `src/compiler/60.mir_opt/mir_opt/perf_facts.spl`. Every `MirInstKind`
variant in the generated registry must have an explicit arm in
`perf_instruction_access`, so the fact service never treats an unmodeled
operand as unused.

## Operator workflow
Run: `simple test test/01_unit/compiler/mir_opt/perf_facts_access_registry_spec.spl`
from the repository root; the spec reads two files by relative path, so the
working directory matters. It reads the `payload_schema:` rows of
`spec/compiler_schema/registry/compiler.mir.MirInstKind.sdn` for the variant
names and cuts the text of `perf_instruction_access` out of `perf_facts.spl`.

## Compatibility and limitations
The check is textual: a variant counts as covered when `case Name(`,
`| Name(`, `case Name:` or `| Name:` appears in the visitor. It cannot prove the
arm computes the right defs and uses, and it breaks if the visitor or registry
is renamed or moved. Terminator access is a separate function and is not
checked here.

## Verification guidance and troubleshooting
A non-empty missing list names the opcode variants without an access arm; add
an explicit arm for each, or admit the registry row. A wildcard `case _:` in
the visitor means new opcodes would silently inherit a default access
contract, which is the failure this spec forbids. An empty registry means the
registry path or its `payload_schema:` format changed.

## Scenarios

### PerfFacts MIR access registry coverage

#### names every generated MIR instruction variant explicitly

- Compare the canonical access visitor with the MIR opcode registry
   - Expected: _missing_access_variants() equals `[]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-013
step("Compare the canonical access visitor with the MIR opcode registry")
expect(_access_registry_variants().len()).to_be_greater_than(0)
expect(_missing_access_variants()).to_equal([])
```

</details>

#### does not hide new opcodes behind a wildcard arm

- Require new MIR opcodes to declare their access contract
   - Expected: _access_visitor_source().find("case _:") equals `-1)  # oracle: String.find returns -1 when the wildcard arm is absent`


<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Require new MIR opcodes to declare their access contract")
expect(_access_visitor_source().find("case _:")).to_equal(-1)  # oracle: String.find returns -1 when the wildcard arm is absent
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 2 |
| Active scenarios | 2 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-013`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `050bb867d54d0769de8fe3b6e3ac40619849fd157b362b6238183dc78263569a`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `050bb867d54d0769de8fe3b6e3ac40619849fd157b362b6238183dc78263569a`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `050bb867d54d0769de8fe3b6e3ac40619849fd157b362b6238183dc78263569a`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **95/100**; effective score: **95/100**; blockers: **0**.

SSpec documentization score: 95/100
source: 01_unit/compiler/mir_opt/perf_facts_access_registry_spec.spl
mirror: doc/06_spec/01_unit/compiler/mir_opt/perf_facts_access_registry_spec.md (current)
findings: 3 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=80 coverage=100 maintainability=80
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
01_unit/compiler/mir_opt/perf_facts_access_registry_spec.spl:77:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'names every generated MIR instruction variant explicitly' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/compiler/mir_opt/perf_facts_access_registry_spec.spl:83:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'does not hide new opcodes behind a wildcard arm' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
doc/06_spec/01_unit/compiler/mir_opt/perf_facts_access_registry_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions, evidence
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
