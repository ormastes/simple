# smf_native_codegen_data_rel_ro_subsection_2026_11_09

- Bug ID: `smf_native_codegen_data_rel_ro_subsection_2026_11_09`
- Status: wait-verify
- Priority: P2
- Canonical record: [doc/08_tracking/bug/db/smf_native_codegen_data_rel_ro_subsection_2026_11_09.sdn](db/smf_native_codegen_data_rel_ro_subsection_2026_11_09.sdn) (exact ID `smf_native_codegen_data_rel_ro_subsection_2026_11_09`).
- Source: [src/compiler/80.driver/smf_elf_parser.spl](../../../src/compiler/80.driver/smf_elf_parser.spl); historical source line `0`.
- Existing cited test: no exact test path recorded in the canonical source row.

This is a registration index for the existing canonical record, not a new defect, alias, or verification receipt. Lifecycle and priority are copied unchanged from the canonical row. No test was run and no fix or closure is asserted by this note.

## 2026-12-08 ARM64 Linux Audit (`goal-a2-v11`)

- **Disposition:** `wait-verify` (native Stage-2 `.data.rel.ro` SMF fail-closed probe and x86_64-only v1.2 group adapter parity remain rebuild/native-gated).
- **Specs (`bin/local/simple --mode=interpreter`):**
  - `test/01_unit/compiler/driver/smf_elf_relocated_data_section_spec.spl`: `9 passed, 0 failed`.
  - `test/01_unit/compiler/driver/smf_group_object_section_naming_spec.spl`: `5 passed, 0 failed`.
