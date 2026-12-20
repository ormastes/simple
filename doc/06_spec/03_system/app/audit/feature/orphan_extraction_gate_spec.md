# Orphan Extraction Ratchet Acceptance Specification

> An extraction placed under a shared path (`common/`, `shared/`, `util/`, `utils/`) that nothing imports cannot fail when it is orphaned. The orphan extraction ratchet (`scripts/check/check-orphan-extractions.shs`) reports such modules and FAILS whenever a new orphan appears or an allowlist entry goes stale, so a deliberate staged extraction must be declared with a reason. The same bug also retired mcpgdb's private Content-Length framing in favour of the shared `std.editor.services.lsp_transport` framing.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 5 | 5 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Orphan Extraction Ratchet Acceptance Specification

An extraction placed under a shared path (`common/`, `shared/`, `util/`, `utils/`) that nothing imports cannot fail when it is orphaned. The orphan extraction ratchet (`scripts/check/check-orphan-extractions.shs`) reports such modules and FAILS whenever a new orphan appears or an allowlist entry goes stale, so a deliberate staged extraction must be declared with a reason.

The same bug also retired mcpgdb's private Content-Length framing in favour of the shared `std.editor.services.lsp_transport` framing.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Requirements | `unwired_extractions_audit_2026-08-11` |
| Manual Section | `Tooling / Audit gates / Orphan extraction ratchet` |
| Bug Record | `doc/08_tracking/bug/unwired_extractions_audit_2026-08-11.md` |
| Source | `test/03_system/app/audit/feature/orphan_extraction_gate_spec.spl` |
| Updated | 2026-12-13 |
| Stubs | 0 |

## Overview

Verifies the pure-Simple orphan-extraction ratchet (`app.audit.orphan_extraction`), the committed allowlist and wrapper script (`scripts/check/orphan_extraction_allowlist.txt`, `scripts/check/check-orphan-extractions.shs`), and the delegation of `app.mcpgdb.backend_common` LSP Content-Length framing to `std.editor.services.lsp_transport`.

## Examples

```simple
val report = orphan_extraction_report_v1(TREE, IMPORTS_WIRED, [])
expect(orphan_extraction_exit_code_v1(report)).to_equal(0)
```

**Requirements:** `unwired_extractions_audit_2026-08-11`
**Bug Record:** `doc/08_tracking/bug/unwired_extractions_audit_2026-08-11.md`

## Scenarios

### unwired_extractions_audit_2026-08-11: orphan extraction ratchet

#### passes while every shared module has a consumer or a spec

- Scan a tree whose shared modules are imported by code and by a spec
- The verdict is PASS with exit 0 and no orphans
   - Expected: `orphan_extraction_exit_code_v1(report)` equals `0`
   - Expected: `orphan_extraction_verdict_v1(report)` starts with `PASS — 2 candidate(s), 0 orphan(s)`

<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req unwired_extractions_audit_2026-08-11
step("Scan a tree whose shared modules are imported by code and by a spec")
val report = orphan_extraction_report_v1(TREE, IMPORTS_WIRED, [])
step("The verdict is PASS with exit 0 and no orphans")
expect(orphan_extraction_exit_code_v1(report)).to_equal(0)
expect(orphan_extraction_verdict_v1(report)).to_start_with("PASS — 2 candidate(s), 0 orphan(s)")
```

</details>

#### fails when the last importer goes away and only a re-export remains

- Drop the spec import; trim.spl is now only re-exported by its own `__init__.spl`
- The verdict names the orphan and FAILS with exit 1
   - Expected: `orphan_extraction_exit_code_v1(report)` equals `1`
   - Expected: `verdict` contains `orphan: src/lib/common/text/trim.spl`
   - Expected: `verdict` contains `FAIL — 2 candidate(s), 1 orphan(s), 1 new, 0 stale`

<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req unwired_extractions_audit_2026-08-11
step("Drop the spec import; trim.spl is now only re-exported by its own __init__.spl")
val report = orphan_extraction_report_v1(TREE, IMPORTS_ORPHANED, [])
step("The verdict names the orphan and FAILS with exit 1")
expect(orphan_extraction_exit_code_v1(report)).to_equal(1)
val verdict = orphan_extraction_verdict_v1(report)
expect(verdict).to_contain("orphan: src/lib/common/text/trim.spl")
expect(verdict).to_contain("FAIL — 2 candidate(s), 1 orphan(s), 1 new, 0 stale")
```

</details>

#### accepts a declared staged extraction and rejects the declaration once stale

- Declare `trim.spl` in the allowlist with a reason
   - Expected: `orphan_extraction_exit_code_v1(orphan_extraction_report_v1(TREE, IMPORTS_ORPHANED, allow))` equals `0`
- Wire the module again; the allowlist line is now stale and the gate FAILS
   - Expected: `stale.stale_allowlist` equals `["src/lib/common/text/trim.spl"]`
   - Expected: `orphan_extraction_exit_code_v1(stale)` equals `1`

<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req unwired_extractions_audit_2026-08-11
step("Declare trim.spl in the allowlist with a reason")
val allow = orphan_allowlist_parse("src/lib/common/text/trim.spl  # staged: consumer lands next\n")
expect(orphan_extraction_exit_code_v1(orphan_extraction_report_v1(TREE, IMPORTS_ORPHANED, allow))).to_equal(0)
step("Wire the module again; the allowlist line is now stale and the gate FAILS")
val stale = orphan_extraction_report_v1(TREE, IMPORTS_WIRED, allow)
expect(stale.stale_allowlist).to_equal(["src/lib/common/text/trim.spl"])
expect(orphan_extraction_exit_code_v1(stale)).to_equal(1)
```

</details>

#### ships a reviewed allowlist and a gate wrapper that passes on the real tree

- Read the committed allowlist and wrapper
   - Expected: `allow_text` contains `# reason`
   - Expected: `scripts/check/check-orphan-extractions.shs` contains `orphan_extraction_entry.spl`
   - Expected: `allow.len() >= 29` and `allow` contains `src/lib/common/date/timezone.spl`
- Verify real-tree orphan detection and allowlist admission on `src/lib/common/date/timezone.spl`
   - Expected (adverse, empty allowlist): `unallowlisted.new_orphans` equals `["src/lib/common/date/timezone.spl"]` and exit code equals `1`
   - Expected (committed allowlist): `live_report.new_orphans` equals `[]`, `live_report.stale_allowlist` equals `[]`, and exit code equals `0`

<details>
<summary>Executable SSpec</summary>

Runnable source: 34 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req unwired_extractions_audit_2026-08-11
step("Read the committed allowlist and wrapper")
val allow_text = file_read("scripts/check/orphan_extraction_allowlist.txt")
expect(allow_text).to_contain("# reason")
expect(file_read("scripts/check/check-orphan-extractions.shs")).to_contain("orphan_extraction_entry.spl")
val allow = orphan_allowlist_parse(allow_text)
expect(allow.len() >= 29).to_equal(true)
expect(allow.contains("src/lib/common/date/timezone.spl")).to_equal(true)
step("Verify real-tree orphan detection and allowlist admission on src/lib/common/date/timezone.spl")
val (files_out, _ferr, files_rc) = process_run("git", ["ls-files", "--", "src/lib/common/date/timezone.spl"])
expect(files_rc).to_equal(0)
val (grep_out, _gerr, grep_rc) = process_run("git", ["grep", "-I", "-E",
    "^[[:space:]]*(pub +)?(use|export|import) .*timezone", "--",
    "src/*.spl", "test/*.spl", "examples/*.spl"])
expect(grep_rc == 0 or grep_rc == 1).to_equal(true)
var live_files: [text] = []
for raw in files_out.replace("\r", "").split("\n"):
    if raw.trim() != "":
        live_files.push(raw)
var live_imports: [text] = []
for raw in grep_out.replace("\r", "").split("\n"):
    if raw.trim() != "":
        live_imports.push(raw)
val unallowlisted = orphan_extraction_report_v1(live_files, live_imports, [])
expect(unallowlisted.new_orphans).to_equal(["src/lib/common/date/timezone.spl"])
expect(orphan_extraction_exit_code_v1(unallowlisted)).to_equal(1)
var scoped_allow: [text] = []
for entry in allow:
    if live_files.contains(entry):
        scoped_allow.push(entry)
val live_report = orphan_extraction_report_v1(live_files, live_imports, scoped_allow)
expect(live_report.new_orphans).to_equal([])
expect(live_report.stale_allowlist).to_equal([])
expect(orphan_extraction_exit_code_v1(live_report)).to_equal(0)
```

</details>

### unwired_extractions_audit_2026-08-11: mcpgdb framing uses the shared transport

#### selects the clangd response for a request id from shared-framed messages

- Frame a notification and a response with `lsp_frame_message`
- mcpgdb finds the response by id through `lsp_parse_frame`
   - Expected: `find_lsp_message_for_id(buf, "5")` equals `resp`
   - Expected: `find_lsp_message_for_id(buf, "6")` equals `""`

<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req unwired_extractions_audit_2026-08-11
step("Frame a notification and a response with lsp_frame_message")
val note = "{{\"jsonrpc\":\"2.0\",\"method\":\"window/progress\"}}"
val resp = "{{\"jsonrpc\":\"2.0\",\"id\":5,\"result\":[]}}"
val buf = lsp_frame_message(note) + lsp_frame_message(resp)
step("mcpgdb finds the response by id through lsp_parse_frame")
expect(find_lsp_message_for_id(buf, "5")).to_equal(resp)
expect(find_lsp_message_for_id(buf, "6")).to_equal("")
```

</details>

</details>
