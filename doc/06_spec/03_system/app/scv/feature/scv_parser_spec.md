# SCV Parser Index and Local WASM Parser Lock Specification

> SCV parses tracked files through `scv_parse_gate`, records fallback syntax and semantic hashes in the parse index, and locks local WASM parser artifacts in `.scv/meta/parsers.sdn` with SHA-256 verification without executing untrusted WASM modules.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 2 | 2 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# SCV Parser Index and Local WASM Parser Lock Specification

SCV parses tracked files through `scv_parse_gate`, records fallback syntax and semantic hashes in the parse index, and locks local WASM parser artifacts in `.scv/meta/parsers.sdn` with SHA-256 verification without executing untrusted WASM modules.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Requirements | doc/02_requirements/language/tools/scv.md |
| Plan | doc/03_plan/app/misc/scv.md |
| Design | doc/05_design/app/tools/scv.md |
| Research | doc/01_research/app/tools/scv.md |
| Source | `test/03_system/app/scv/feature/scv_parser_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

SCV parses tracked files through `scv_parse_gate`, records fallback syntax and
semantic hashes in the parse index, and locks local WASM parser artifacts in
`.scv/meta/parsers.sdn` with SHA-256 verification without executing untrusted
WASM modules.

**Requirements:** doc/02_requirements/language/tools/scv.md
**Plan:** doc/03_plan/app/misc/scv.md
**Design:** doc/05_design/app/tools/scv.md
**Research:** doc/01_research/app/tools/scv.md

## Examples

```simple
val gate = scv_parse_gate(root, "a.txt")
val installed = scv_parser_install(root, "simple", "tree-sitter-simple", "0.1.0", "parser.wasm", "wasm32")
val verified = scv_parser_verify(root)
```

## Verification and Troubleshooting

- Uses `secure_temp_dir(get_temp_dir(), ...)` and `file_write_bytes` for binary
  WASM header fixtures (`\0asmx`) so tests execute identically on Windows and POSIX.
- If `scv_parser_verify` fails, confirm the WASM file bytes remain unchanged after
  `scv_parser_install`.

## Scenarios

### REQ-008 REQ-009 parser index

#### records fallback syntax and semantic hashes

_Requirements: `REQ-008`, `REQ-009`_

- Snapshot a plain text file and run parse-gate plus parse-index
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: file_write("{root}/a.txt", "alpha\n") is true
- Verify fallback parser record and hash prefixes via closed evidence oracle
   - Text capture: after_step


<details>
<summary>Executable SSpec</summary>

Runnable source: 21 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Snapshot a plain text file and run parse-gate plus parse-index")
val root = _parser_repo("index")
expect(file_write("{root}/a.txt", "alpha\n")).to_equal(true)
expect(scv_snapshot(root)).to_start_with("snapshot commit_")
val gate_out = scv_parse_gate(root, "{root}/a.txt")
val index_out = scv_parse_index(root)

step("Verify fallback parser record and hash prefixes via closed evidence oracle")
val ev = canonical_evidence("scv_parser_index", "scv.parser.index", [
    evidence_node_at("scv.parser.index.gate_ok", if gate_out.contains("status: parsed_ok\n") and gate_out.contains("state parsed_ok "): "true" else: "false", 0),
    evidence_node_at("scv.parser.index.has_sha", if index_out.contains("a.txt|fallback|sha256_"): "true" else: "false", 1),
    evidence_node_at("scv.parser.index.has_syntax", if index_out.contains("|syntax_"): "true" else: "false", 2),
    evidence_node_at("scv.parser.index.has_semantic", if index_out.contains("|semantic_"): "true" else: "false", 3)
])
expect(compare_evidence(ev, oracle_spec("scv.parser.index", [
    check_exact("scv.parser.index.gate_ok", "true"),
    check_exact("scv.parser.index.has_sha", "true"),
    check_exact("scv.parser.index.has_syntax", "true"),
    check_exact("scv.parser.index.has_semantic", "true")
])).status).to_equal(EvidenceStatus.passed)
dir_remove_all(root)
```

</details>

#### locks local WASM parser artifacts without executing them

_Requirements: `REQ-008`_

- Write WASM magic header fixture bytes and register via scv_parser_install
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: file_write_bytes("{root}/parser.wasm", [0u8, 97u8, 115u8, 109u8, 120u8]) is true
- Verify parser registry entry and locked SHA-256 verification
   - Text capture: after_step


<details>
<summary>Executable SSpec</summary>

Runnable source: 19 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Write WASM magic header fixture bytes and register via scv_parser_install")
val root = _parser_repo("wasm")
expect(file_write_bytes("{root}/parser.wasm", [0u8, 97u8, 115u8, 109u8, 120u8])).to_equal(true)
val inst_out = scv_parser_install(root, "simple", "tree-sitter-simple", "0.1.0", "{root}/parser.wasm", "wasm32")
val ver_out = scv_parser_verify(root)
val list_out = scv_parsers(root)

step("Verify parser registry entry and locked SHA-256 verification")
val ev = canonical_evidence("scv_parser_lock", "scv.parser.wasm", [
    evidence_node_at("scv.parser.wasm.installed", if inst_out.contains("parser-install simple tree-sitter-simple 0.1.0"): "true" else: "false", 0),
    evidence_node_at("scv.parser.wasm.verified", if ver_out.contains("parser-verify checked=1"): "true" else: "false", 1),
    evidence_node_at("scv.parser.wasm.listed", if list_out.contains("simple|tree-sitter-simple|0.1.0|wasm|wasm32|sha256_"): "true" else: "false", 2)
])
expect(compare_evidence(ev, oracle_spec("scv.parser.wasm", [
    check_exact("scv.parser.wasm.installed", "true"),
    check_exact("scv.parser.wasm.verified", "true"),
    check_exact("scv.parser.wasm.listed", "true")
])).status).to_equal(EvidenceStatus.passed)
dir_remove_all(root)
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


## Related Documentation

- **Requirements:** `doc/02_requirements/language/tools/scv.md`
- **Plan:** `doc/03_plan/app/misc/scv.md`
- **Design:** `doc/05_design/app/tools/scv.md`
- **Research:** `doc/01_research/app/tools/scv.md`


</details>
