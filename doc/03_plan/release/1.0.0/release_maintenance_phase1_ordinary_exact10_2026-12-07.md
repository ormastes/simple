# Release 1.0.0 phase 1 registration of ten existing bug records

Each note links a single canonical row in the aggregate bug database or its owner shard at release commit `704ea4d97cae11ca116d2f09feb12f94ba526bd6`. All ten records have priority P1. The database paths, row numbers and lifecycle below identify the historical record each note indexes. Eight records cite a distinct test path or test group. Six test files are represented. These citations describe historical evidence. This change includes no new runtime test results.

| Exact note and bug ID | Canonical file and row under `doc/08_tracking/bug/` | Recorded lifecycle |
|---|---|---|
| [cuda_c_adapter_terminal_mir_owner_imports_2026_10_12](../../../08_tracking/bug/cuda_c_adapter_terminal_mir_owner_imports_2026_10_12.md) | `bug_db.sdn:3207` | closed |
| [interp_struct_class_field_nested_assign_rejected_2026-11-03](../../../08_tracking/bug/interp_struct_class_field_nested_assign_rejected_2026-11-03.md) | `bug_db.sdn:4297` | fixed |
| [leak_check_missing_canonical_provider_imports_2026_10_12](../../../08_tracking/bug/leak_check_missing_canonical_provider_imports_2026_10_12.md) | `bug_db.sdn:3206` | fix-implemented-verification-pending |
| [mir_if_val_trait_cast_exists_unit_slot_2026-11-10](../../../08_tracking/bug/mir_if_val_trait_cast_exists_unit_slot_2026-11-10.md) | `db/mir_if_val_trait_cast_exists_unit_slot_2026-11-10.sdn:7` | fix-implemented-verification-pending |
| [seed_test_build_interpreter_bdd_unix_only_exitstatus_2026_11_03](../../../08_tracking/bug/seed_test_build_interpreter_bdd_unix_only_exitstatus_2026_11_03.md) | `bug_db.sdn:3075` | fixed |
| [stage2_optional_chain_desugar_nil_val_annotation_2026-11-07](../../../08_tracking/bug/stage2_optional_chain_desugar_nil_val_annotation_2026-11-07.md) | `bug_db.sdn:4373` | verified |
| [stage2_provider_default_names_provider_const_2026-11-07](../../../08_tracking/bug/stage2_provider_default_names_provider_const_2026-11-07.md) | `bug_db.sdn:4372` | verified |
| [stage2_result_tuple_slot_nested_or_enum_array_2026-11-07](../../../08_tracking/bug/stage2_result_tuple_slot_nested_or_enum_array_2026-11-07.md) | `bug_db.sdn:4371` | verified |
| [stage2_result_unwrap_or_array_default_2026-11-07](../../../08_tracking/bug/stage2_result_unwrap_or_array_default_2026-11-07.md) | `bug_db.sdn:4370` | verified |
| [stage2_result_unwrap_unsigned_int_payload_2026-11-07](../../../08_tracking/bug/stage2_result_unwrap_unsigned_int_payload_2026-11-07.md) | `bug_db.sdn:4369` | verified |

## Registration audit

The baseline used the pinned phase 1 fixture from the ten-note metadata audit and its retained checker output. The candidate fixture adds only the ten Markdown files listed above. The checker command was `sh scripts/check/check-tracking-doc-registration.shs --root <candidate-fixture>`. It exited 1 with 765 outstanding findings. Comparing all findings by kind, identity and multiplicity removed exactly the ten bug IDs above and added zero findings. The counts apply to this fixture.

| Checker finding | Baseline | Candidate |
|---|---:|---:|
| `bug-row-without-exact-document` | 172 | 162 |
| `unregistered-bug-document` | 603 | 603 |
| **Total** | **775** | **765** |

The retained baseline and candidate checker logs have the following SHA-256 digests.

- Baseline `metadata_lane_safe10_tip_audit.log` - `d3507e743fa8931e5413c43069db9f5f8f1ee984e0c822a6f1674ebb970187ef`.
- Candidate `next_ordinary_exact_index_704ea4d9/tip_registration.log` - `1b854e48b8aec332e28800b40edf3c334bf2953f00dd7fa53f71bf0b36e7fe31`.
