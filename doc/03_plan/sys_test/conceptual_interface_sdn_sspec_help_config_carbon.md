# System Test Plan — Conceptual Interface, SDN Contracts, SSpec Help & Configuration Architecture (Carbon)

**Date:** 2026-12-10 (KST)
**Requirements Covered:** `REQ-CID-001`..`REQ-CID-015`, `NFR-CID-001`..`NFR-CID-010`

---

## 1. Shared SSpec Interface & Helper Names (Locked Pre-Implementation)

- **Built-in matchers only:** `to_equal`, `to_be`, `to_be_nil`, `to_contain`, `to_start_with`, `to_end_with`, `to_be_greater_than`, `to_be_less_than`.
- **Canonical setup/oracle helpers:**
  - `cid_pilot_bundle_load(pilot_dir)` -> parses `app.interface.sdn`, `cli.interface.sdn`, `ui.interface.sdn`, `config.schema.sdn` via `cid_decode_bundle_sdn_v1`.
  - `cid_step_verify_sync_roundtrip(...)` -> exercises 3-way reconciliation, conflict detection, and lossless rollback.
  - `cid_step_verify_single_flight_and_leases(...)` -> verifies 100 concurrent acquirers trigger 1 physical load and staged reload pins old leases.
  - `cid_step_verify_trace_and_suppressions(...)` -> verifies all 10 `IFTR001..IFTR010` rules, 8-state rollup, and scoped expiry.

---

## 2. Test Matrix Across §12 Classes

| §12 Class | Executable Spec Path | Requirements Covered |
|---|---|---|
| Contract parsing & Lossless SDN | `test/01_unit/lib/common/sdn/lossless_patch_v1_spec.spl`, `test/01_unit/lib/common/structural/cid_contract_and_sync_spec.spl` | `REQ-CID-001`, `REQ-CID-002`, `REQ-CID-003`, `REQ-CID-004` |
| Config & Async Single-Flight | `test/01_unit/lib/common/structural/cid_config_async_runtime_spec.spl` | `REQ-CID-008`, `REQ-CID-009`, `NFR-CID-006`, `NFR-CID-009` |
| Docgen & SSpec Help Tags | `test/01_unit/app/spipe_docgen/manual_section_and_help_tags_spec.spl` | `REQ-CID-005`, `REQ-CID-006`, `NFR-CID-010` |
| CLI Help & Alignment | `test/01_unit/app/cli_help_alignment_spec.spl`, `test/03_system/feature/usage/cli_args_help_spec.spl`, `slim_core_closure_ratchet_spec.spl` | `REQ-CID-007`, `NFR-CID-001`, `NFR-CID-002` |
| UI Access SDN & Adapters | `test/01_unit/app/ui/access_sdn_and_adapter_spec.spl`, `test/01_unit/app/ui/semantic_contract_spec.spl` | `REQ-CID-010`, `NFR-CID-008` |
| Traceability, 8-State & IFTR Lint | `test/01_unit/lib/common/structural/cid_trace_lint_suppression_spec.spl` | `REQ-CID-011`, `REQ-CID-012` |
| 5 Multi-Surface Pilots Integration | `test/02_integration/app/interface/cid_pilots_cli_ui_config_parity_spec.spl` | `REQ-CID-014`, `NFR-CID-008`, `NFR-CID-009` |
| End-to-End 3 Help SSpec Families | `test/03_system/app/interface/feature/conceptual_interface_sspec_verification_e2e_spec.spl` | `REQ-CID-001`..`REQ-CID-015` |
| Native Stage-2 & Perf Guardrails | `test/fixtures/interface/native_qual_probe/main.spl` (`--deliberate-red` negative control) | `REQ-CID-013`, `REQ-CID-015`, `NFR-CID-007` |
