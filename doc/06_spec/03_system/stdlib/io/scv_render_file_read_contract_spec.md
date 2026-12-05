# SCV and Rendering File-Read Byte Contract

> This executable system specification pins the byte-level contract of the two canonical file-read entry points in `src/lib/nogc_sync_mut/io/file_ops.spl`: `file_read_bytes` returns `[u8]` and `file_read_bytes_i64` returns the same bytes in `[i64]` form without sign extension above `0x7F`. Both SCV content hashing and TrueType font rendering rely on exact agreement across all byte values `0..255`.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 3 | 3 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# SCV and Rendering File-Read Byte Contract

This executable system specification pins the byte-level contract of the two canonical file-read entry points in `src/lib/nogc_sync_mut/io/file_ops.spl`: `file_read_bytes` returns `[u8]` and `file_read_bytes_i64` returns the same bytes in `[i64]` form without sign extension above `0x7F`. Both SCV content hashing and TrueType font rendering rely on exact agreement across all byte values `0..255`.

## At a Glance

| Field | Value |
|-------|-------|
| Category | I/O |
| Status | Active |
| Requirements | doc/03_plan/sys_test/scv_render_file_read_coverage.md |
| Plan | doc/03_plan/sys_test/scv_render_file_read_coverage.md |
| Design | doc/05_design/infra/sspec/modern_sspec_typed_evidence_design.md |
| Research | doc/01_research/infra/sspec/modern_sspec_typed_evidence_research_2026-08-08.md |
| Source | `test/03_system/stdlib/io/scv_render_file_read_contract_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

This executable system specification pins the byte-level contract of the two
canonical file-read entry points in `src/lib/nogc_sync_mut/io/file_ops.spl`:
`file_read_bytes` returns `[u8]` and `file_read_bytes_i64` returns the same
bytes in `[i64]` form without sign extension above `0x7F`. Both SCV content
hashing and TrueType font rendering rely on exact agreement across all byte
values `0..255`.

**Requirements:** doc/03_plan/sys_test/scv_render_file_read_coverage.md
**Plan:** doc/03_plan/sys_test/scv_render_file_read_coverage.md
**Design:** doc/05_design/infra/sspec/modern_sspec_typed_evidence_design.md
**Research:** doc/01_research/infra/sspec/modern_sspec_typed_evidence_research_2026-08-08.md

## Examples

```simple
val bytes = file_read_bytes(path)
val raw = file_read_bytes_i64(path)
```

## Verification and Troubleshooting

- All scenarios write isolated scratch fixtures under `get_temp_dir()` via
  `secure_temp_dir` (and read the in-repo `Bungee-Regular.ttf` font asset),
  comparing real byte captures through `capture_file` and closed `oracle_spec`.
- A failure for byte values above `0x7F` indicates sign extension in the `[i64]`
  read path.

## Scenarios

### stdlib file-read byte contract

#### should return identical unsigned and i64 bytes without sign extension across 0..255

_Requirements: `REQ-IOREAD-001`_

- Write all 256 byte values 0..255 into an isolated scratch file
   - Binary capture: after_step
   - Evidence: binary artifact verified by 1 expected check
   - Expected: payload.len() equals `256`
- Read the fixture via file_read_bytes and file_read_bytes_i64 and verify exact agreement
   - Binary capture: after_step


<details>
<summary>Executable SSpec</summary>

Runnable source: 36 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Write all 256 byte values 0..255 into an isolated scratch file")
val (dir, path, payload) = prepare_scratch_bytes()
expect(payload.len()).to_equal(256)

step("Read the fixture via file_read_bytes and file_read_bytes_i64 and verify exact agreement")
val bytes = file_read_bytes(path)
val raw = file_read_bytes_i64(path)
var mismatches = 0
var negatives = 0
var disagreements = 0
var i = 0
while i < 256:
    if bytes[i].to_i64() != i:
        mismatches = mismatches + 1
    if raw[i] < 0:
        negatives = negatives + 1
    if bytes[i].to_i64() != (raw[i] & 0xFF):
        disagreements = disagreements + 1
    i = i + 1

val cap = capture_file(path)
val ev = canonical_evidence("file_read_contract", "scv.ioread.bytes", [
    evidence_node_at("scv.ioread.bytes.exists", if cap.exists: "true" else: "false", 0),
    evidence_node_at("scv.ioread.bytes.size", "{cap.size_bytes}", 1),
    evidence_node_at("scv.ioread.bytes.mismatches", "{mismatches}", 2),
    evidence_node_at("scv.ioread.bytes.negatives", "{negatives}", 3),
    evidence_node_at("scv.ioread.bytes.disagreements", "{disagreements}", 4)
])
expect(compare_evidence(ev, oracle_spec("scv.ioread.bytes", [
    check_exact("scv.ioread.bytes.exists", "true"),
    check_exact("scv.ioread.bytes.size", "256"),
    check_exact("scv.ioread.bytes.mismatches", "0"),
    check_exact("scv.ioread.bytes.negatives", "0"),
    check_exact("scv.ioread.bytes.disagreements", "0")
])).status).to_equal(EvidenceStatus.passed)
dir_remove_all(dir)
```

</details>

### rendering font read byte contract

#### should preserve the sfnt version bytes of a real font

_Requirements: `REQ-IOREAD-004`_

- Confirm the in-repo TrueType font asset exists and read its leading sfnt bytes
   - Binary capture: after_step


<details>
<summary>Executable SSpec</summary>

Runnable source: 18 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Confirm the in-repo TrueType font asset exists and read its leading sfnt bytes")
if not file_exists(font_asset()):
    fail("precondition failed: missing font asset " + font_asset())
val font = file_read_bytes(font_asset())
expect(font.len()).to_be_greater_than(4)

val ev = canonical_evidence("font_read_contract", "scv.ioread.sfnt", [
    evidence_node_at("scv.ioread.sfnt.b0", "{font[0].to_i64()}", 0),
    evidence_node_at("scv.ioread.sfnt.b1", "{font[1].to_i64()}", 1),
    evidence_node_at("scv.ioread.sfnt.b2", "{font[2].to_i64()}", 2),
    evidence_node_at("scv.ioread.sfnt.b3", "{font[3].to_i64()}", 3)
])
expect(compare_evidence(ev, oracle_spec("scv.ioread.sfnt", [
    check_exact("scv.ioread.sfnt.b0", "0"),
    check_exact("scv.ioread.sfnt.b1", "1"),
    check_exact("scv.ioread.sfnt.b2", "0"),
    check_exact("scv.ioread.sfnt.b3", "0")
])).status).to_equal(EvidenceStatus.passed)
```

</details>

### text and byte read agreement

#### should report the same ASCII content through both read families

_Requirements: `REQ-IOREAD-006`_

- Write ASCII bytes SCV and read back through both text and byte APIs
   - Text capture: after_step


<details>
<summary>Executable SSpec</summary>

Runnable source: 20 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Write ASCII bytes SCV and read back through both text and byte APIs")
val dir = secure_temp_dir(get_temp_dir(), "scv-ioread-ascii-").unwrap()
val ascii_path = "{dir}/ascii.txt"
var ascii: [u8] = [83u8, 67u8, 86u8]
if not file_write_bytes(ascii_path, ascii):
    fail("precondition failed: could not write " + ascii_path)
val as_text = file_read_text(ascii_path)
val as_bytes = file_read_bytes(ascii_path)

val ev = canonical_evidence("ascii_read_agreement", "scv.ioread.ascii", [
    evidence_node_at("scv.ioread.ascii.text", as_text, 0),
    evidence_node_at("scv.ioread.ascii.len", "{as_bytes.len()}", 1),
    evidence_node_at("scv.ioread.ascii.b0", "{as_bytes[0].to_i64()}", 2)
])
expect(compare_evidence(ev, oracle_spec("scv.ioread.ascii", [
    check_exact("scv.ioread.ascii.text", "SCV"),
    check_exact("scv.ioread.ascii.len", "3"),
    check_exact("scv.ioread.ascii.b0", "83")
])).status).to_equal(EvidenceStatus.passed)
dir_remove_all(dir)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 3 |
| Active scenarios | 3 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


## Related Documentation

- **Requirements:** `doc/03_plan/sys_test/scv_render_file_read_coverage.md`
- **Plan:** `doc/03_plan/sys_test/scv_render_file_read_coverage.md`
- **Design:** `doc/05_design/infra/sspec/modern_sspec_typed_evidence_design.md`
- **Research:** `doc/01_research/infra/sspec/modern_sspec_typed_evidence_research_2026-08-08.md`


</details>
