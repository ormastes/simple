# Plan 12 P5 App Linux and QEMU Receipt Ledger Manual

- **Executable Spec:** `test/03_system/app/tracking/feature/p5_app_linux_qemu_receipts_spec.spl`
- **Evidence SDN:** `doc/09_report/evidence/p5_app_rel100_20261216/thor_linux_qemu_receipts.sdn`
- **Requirement:** `REQ-PLAN12-P5-APP-RECEIPTS`

## Overview
Verifies that the empirical Linux `aarch64` (`thor`) and QEMU verification ledger for Plan 12 P5 App closure is present, parses all required SDN tables (`receipt_meta`, `tool_digests`, `item_verdicts`), covers all 76 non-foreign actionable items (14 closable on `thor`, 62 blocked with explicit empirical diagnostics), pins 64-hex SHA-256 binary/probe digests, and contains zero placeholder markers.

## Scenarios
1. **Schema and completeness**: Confirms `receipt_meta |`, `tool_digests |`, `item_verdicts |`, and 76 actionable item rows.
2. **Digest and integrity check**: Confirms exact SHA-256 digests for `GH-RC74`, `STAGE2-97F762A`, `libsimple_runtime.a`, `simple_tracking`, `simple_lsp_mcp_server`, and `baremetal_image_scan_timing_probe`, with no placeholder strings.
