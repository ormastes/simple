# SCV Structural Storage V1 Specification

> SCV retains byte-exact raw payloads alongside structural syntax/trivia spans (`structural_store_v1.spl`), restores binary payloads losslessly through the public commit path, refuses restore before mutating the destination if reconstruction metadata is removed, and enforces output byte budgets when decoding partitioned spans.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 2 | 2 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# SCV Structural Storage V1 Specification

SCV retains byte-exact raw payloads alongside structural syntax/trivia spans (`structural_store_v1.spl`), restores binary payloads losslessly through the public commit path, refuses restore before mutating the destination if reconstruction metadata is removed, and enforces output byte budgets when decoding partitioned spans.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Requirements | doc/02_requirements/feature/scv_structural_storage_v1.md |
| Plan | doc/03_plan/app/tools/scv_complete_impl_plan.md |
| Design | doc/05_design/scv_structural_storage_v1.md |
| Research | doc/01_research/app/tools/scv.md |
| Source | `test/03_system/app/scv/feature/scv_structural_storage_v1_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

SCV retains byte-exact raw payloads alongside structural syntax/trivia spans
(`structural_store_v1.spl`), restores binary payloads losslessly through the
public commit path, refuses restore before mutating the destination if
reconstruction metadata is removed, and enforces output byte budgets when
decoding partitioned spans.

**Requirements:** doc/02_requirements/feature/scv_structural_storage_v1.md
**Plan:** doc/03_plan/app/tools/scv_complete_impl_plan.md
**Design:** doc/05_design/scv_structural_storage_v1.md
**Research:** doc/01_research/app/tools/scv.md

## Examples

```simple
val (file_id, raw) = scv_write_file_object_from_bytes(root, "capture.bin", bytes, 0).unwrap()
val node = scv_structural_build_v1(root, source, blob).unwrap()
val decoded = scv_structural_decode_v1(root, node, source.len()).unwrap()
```

## Verification and Troubleshooting

- Provider cursor spans in the second scenario use a fixture blob to verify
  span partition decoding without claiming a Tree-sitter WASM runtime executed.
- All temporary repositories use `secure_temp_dir(get_temp_dir(), ...)` and
  verify binary restore via `file_read_bytes` and closed `oracle_spec` checks.

## Scenarios

### SCV structural storage v1

#### restores captured binary bytes through the normal commit caller

_Requirements: `REQ-SCV-STRUCTURAL-EXACT`, `REQ-SCV-STRUCTURAL-OPAQUE`_

- Capture exact binary bytes with opaque syntax metadata and restore via commit
   - Binary capture: after_step
- Delete reconstruction metadata and confirm restore fails closed without overwriting working bytes
   - Binary capture: after_step
   - Evidence: binary artifact verified by 2 expected checks
   - Expected: file_delete(scv_object_path(root, "syntax", structure)) is true
   - Expected: file_write("{root}/capture.bin", "local working bytes") is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 33 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Capture exact binary bytes with opaque syntax metadata and restore via commit")
val root = structural_system_root_v1("opaque")
val bytes: [u8] = [239u8, 187u8, 191u8, 255u8, 0u8, 13u8, 10u8]
val (file_id, raw) = scv_write_file_object_from_bytes(root, "capture.bin", bytes, 0).unwrap()
val record = file_read(scv_object_path(root, "files", file_id))
val structure = scv_object_field(record, "structure")
val syntax_body = file_read(scv_object_path(root, "syntax", structure))

val tree = scv_write_tree_object(root, ["capture.bin|{file_id}|{raw}|7|0"])
val commit = scv_write_commit(root, "", tree, "private_dirty")
val restored_msg = scv_restore_commit(root, commit)
val readback = file_read_bytes("{root}/capture.bin")

step("Delete reconstruction metadata and confirm restore fails closed without overwriting working bytes")
expect(file_delete(scv_object_path(root, "syntax", structure))).to_equal(true)
expect(file_write("{root}/capture.bin", "local working bytes")).to_equal(true)
val fail_msg = scv_restore_commit(root, commit)

val ev = canonical_evidence("scv_structural_v1", "scv.structural.opaque", [
    evidence_node_at("scv.structural.opaque.exec_opaque", if syntax_body.contains("execution: opaque\n"): "true" else: "false", 0),
    evidence_node_at("scv.structural.opaque.restored_msg", restored_msg.trim(), 1),
    evidence_node_at("scv.structural.opaque.bytes_exact", if readback == bytes: "true" else: "false", 2),
    evidence_node_at("scv.structural.opaque.fail_after_delete", if fail_msg.contains("ERROR"): "true" else: "false", 3),
    evidence_node_at("scv.structural.opaque.preserved_bytes", file_read("{root}/capture.bin"), 4)
])
expect(compare_evidence(ev, oracle_spec("scv.structural.opaque", [
    check_exact("scv.structural.opaque.exec_opaque", "true"),
    check_exact("scv.structural.opaque.restored_msg", "restored 1"),
    check_exact("scv.structural.opaque.bytes_exact", "true"),
    check_exact("scv.structural.opaque.fail_after_delete", "true"),
    check_exact("scv.structural.opaque.preserved_bytes", "local working bytes")
])).status).to_equal(EvidenceStatus.passed)
dir_remove_all(root)
```

</details>

#### reconstructs a host partition with trivia and repeated subtrees without any grammar

_Requirements: `REQ-SCV-STRUCTURAL-SPANS`_

- Build fixture cursor spans with CRLF trivia and repeated identifier subtrees
   - Binary capture: after_step
- Decode within exact budget and confirm over-budget decode returns error
   - Binary capture: after_step


<details>
<summary>Executable SSpec</summary>

Runnable source: 18 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Build fixture cursor spans with CRLF trivia and repeated identifier subtrees")
val root = structural_system_root_v1("spans")
val source = "# note\r\nx x\r\n".bytes()
val blob = "file||0|13|0|0\ncomment||0|6|1|1\nidentifier||8|9|1|1\nidentifier||10|11|1|1\n"
val node = scv_structural_build_v1(root, source, blob).unwrap()

step("Decode within exact budget and confirm over-budget decode returns error")
val decoded = scv_structural_decode_v1(root, node, source.len()).unwrap()
val over_budget = scv_structural_decode_v1(root, node, source.len() - 1).is_err()
val ev = canonical_evidence("scv_structural_spans", "scv.structural.spans", [
    evidence_node_at("scv.structural.spans.exact_bytes", if decoded == source: "true" else: "false", 0),
    evidence_node_at("scv.structural.spans.budget_refused", if over_budget: "true" else: "false", 1)
])
expect(compare_evidence(ev, oracle_spec("scv.structural.spans", [
    check_exact("scv.structural.spans.exact_bytes", "true"),
    check_exact("scv.structural.spans.budget_refused", "true")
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

- **Requirements:** `doc/02_requirements/feature/scv_structural_storage_v1.md`
- **Plan:** `doc/03_plan/app/tools/scv_complete_impl_plan.md`
- **Design:** `doc/05_design/scv_structural_storage_v1.md`
- **Research:** `doc/01_research/app/tools/scv.md`


</details>
