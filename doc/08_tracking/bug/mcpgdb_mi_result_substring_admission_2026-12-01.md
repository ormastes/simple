# MCPGDB result receipt substring admission

**Status:** FIX IMPLEMENTED, VERIFICATION PENDING — projected from `bug_db.sdn` status `fix-implemented-verification-pending` on 2026-12-11; this record had no Status line.

P1 source finding at exact ab8d0c19209e7ce62df627f15be84158daf1e48f. Both native probe and host acceptance accept marker substrings rather than actual MI result headers. A quoted stream can supply all markers; extra errors and duplicates are ignored. No executable reproduction or native PASS claimed.

Proposed pure mcpgdb_gdb_mi_receipts_valid_v1(output:text)->bool validates exact ordered unique raw tokens/classes1done,2done,3exit, accepts normal stream/OOB records without counting their text, and rejects malformed/unrequested result records. Retain process lifecycle, version and bundle identity checks. Four source/spec paths only; do not touch resident MI or selector lane.

Metadata-only host fixtures may validate Python logic once authorized; native SPLspec and actual MCPGDB integration remain pending a qualified selfhosted runtime. Claim and source edits require root approval of this external INITIAL packet.

Implementation candidate: strict raw-token result parser exists in gdb_mi_probe_v1.spl and the host acceptance checker. Independent source review approved the byte-oriented helper and actual UTF-8 vectors. Exactly three new Python metadata/transcript tests passed once (zero skips), plus changed Python syntax and diff whitespace. Evidence: C:/dev/phase4-checker-evidence/mcpgdb-mi-receipts-20261201/checks-001/result.sdn, SHA2569fa8d233881350f1bb7e2ef50f9149d424d4851edcc000a40edfea625c1411b3.

Not fixed/admitted yet: SPL unit compilation/execution, required context checks and native MCP integration remain UNRUN until an admitted FullCLI is available. No Rust seed or unadmitted RC substituted. Canonical shard is an exact owned-state projection; no legacy database or unrelated metadata imported.

Canonical supported wait-verify completed successfully at2026-12-01T05:48:18Z: status fix-implemented-verification-pending, submitting session gdbprov/mi-receipts-20261201. Exclusive fixing ownership released; all SPL/native/context verification requirements retained in shard note. Original wrapper session85609 returned0; own global token and scoped lock cleaned by owners. This transition does not assert verification or fixed status.

## Verification 2026-12-17 (`P5A-W7`, `c649bed9055`)

- Verified `test/01_unit/app/mcpgdb/gdb_mi_receipts_v1_spec.spl` (`5/5 PASS`), new prevention spec `test/01_unit/app/mcpgdb/gdb_mi_strict_line_prefix_prevention_spec.spl` (`2/2 PASS`, `spipe-docgen` `0 stubs`), and `test/02_integration/app/mcp_stdio_integration_spec.spl` (`16/16 PASS`) against rebuilt native `simple_mcp_server`.
- Status: `closed`.
