# Wave 3 Lane 23 — Common VP Closures: Kept-Body Iface Digest & SMF Binding Decode (2026-12-22)

- **Host:** `linux_aarch64`
- **Base SHA:** `13a7646f99818ea21d40d123f93cacd1742da020`
- **Seed binary:** `sha256:8fa24ec3f70f7103e1b59f238edf6d55e88568f2faa5bcbda5d64ee35d58eb11`
- **Self-hosted `rc.78` (`simple-runtime`):** `sha256:737153014fed8853d82bcb003a9786ddc26317362cd1adb2531edc4f75829a08`

## Closed (2 bugs — 1 P2 + 1 P3, both `common` / `reviewed`)

### 1. `library_unit_iface_digest_ignores_kept_bodies_2026-12-10` (P2, `common` / `compiler.driver` / `reviewed`)
- **Disposition:** `fixed` -> `closed` (`tracking close --dry-run`: `verdict: allowed_common_global`, `DRY_RC=0`).
- **New prevention spec:** `test/01_unit/compiler/80.driver/library_unit_iface_kept_body_action_key_prevention_spec.spl` (3 examples: proves a dependent unit's `UnitActionKeyV1` digest moves when a trait default method body or inferred-return fn body changes, and stays unchanged when a stripped typed fn body changes).
- **Evidence:**
  - Seed interpreter:
    - `test/01_unit/compiler/80.driver/library_unit_iface_v1_spec.spl`: **28/28 PASS** (`922ms`, `RC=0`).
    - `test/01_unit/compiler/80.driver/library_unit_iface_kept_body_action_key_prevention_spec.spl`: **3/3 PASS** (`1060ms`, `RC=0`).
    - `test/01_unit/compiler/backend/interpreter_text_rfind_spec.spl`: **5/5 PASS** (`4640ms`, `RC=0`).
    - `test/01_unit/compiler/driver/unit_action_key_v1_spec.spl`: **16/16 PASS** (`429ms`, `RC=0`).
  - Self-hosted `rc.78` (`MemoryMax=12G`, `MemorySwapMax=0`):
    - `test/01_unit/compiler/80.driver/library_unit_iface_v1_spec.spl`: **28/28 PASS** (`RC=0`, including order-independent `library_unit_source_digest_v1` and all 6 kept-body examples).
    - `test/01_unit/compiler/80.driver/library_unit_iface_kept_body_action_key_prevention_spec.spl`: **3/3 PASS** (`RC=0`).
    - Note: `interpreter_text_rfind_spec.spl` hit `timeout 120` loading 496 HIR modules on `rc.78`.
- **Close evidence:** `reproducer=test/01_unit/compiler/80.driver/library_unit_iface_v1_spec.spl`, `prevention=test/01_unit/compiler/80.driver/library_unit_iface_kept_body_action_key_prevention_spec.spl`.
- **Adjacent specs also verified on seed:** `library_unit_static_v1_spec.spl` (9/9), `library_unit_dynlib_v1_spec.spl` (12/12), `library_unit_own_paths_v1_spec.spl` (7/7), `library_unit_activation_v1_spec.spl` (16/16), `library_unit_admission_holes_spec.spl` (11/11), `library_unit_archive_v1_spec.spl` (10/10), `library_unit_digest_v1_spec.spl` (6/6), `library_unit_drift_v1_spec.spl` (6/6), `library_unit_graph_v1_spec.spl` (7/7), `library_unit_source_list_v1_spec.spl` (11/11), `library_unit_source_order_spec.spl` (3/3), `library_unit_stage_reuse_v1_spec.spl` (6/6), `unit_action_key_integer_parser_prevention_spec.spl` (2/2).

### 2. `smf_reader_memory_binding_decode_changes_exported_set_2026-09-19` (P3, `common` / `linker` / `reviewed`)
- **Disposition:** `fixed` -> `closed` (`tracking close --dry-run`: `verdict: allowed_common_global`, `DRY_RC=0`).
- **Evidence:**
  - Seed interpreter:
    - `test/01_unit/compiler/loader/compat_loader_local_reloc_target_spec.spl`: **13/13 PASS** (`18177ms`, `RC=0`).
    - `test/01_unit/compiler/loader/lazy_loader_local_reloc_target_index_spec.spl`: **7/7 PASS** (`17869ms`, `RC=0`).
    - `test/01_unit/compiler/loader/smf_group_private_load_spec.spl`: **2/2 PASS** (`17567ms`, `RC=0`).
    - `test/01_unit/compiler/loader/loader_reloc_oracle_spec.spl`: **9/9 PASS** (`218ms`, `RC=0`).
    - `test/01_unit/compiler/loader/loader_reloc_wire4_spec.spl`: **5/5 PASS** (`375ms`, `RC=0`).
  - Self-hosted `rc.78` (`MemoryMax=12G`, `MemorySwapMax=0`):
    - `test/01_unit/compiler/loader/loader_reloc_oracle_spec.spl`: **9/9 PASS** (`RC=0`).
    - `test/01_unit/compiler/loader/smf_group_private_load_spec.spl`: parsed 1596/1596 modules with 0 errors and hit `timeout 240` at HIR 1/1596 (closure size).
- **Close evidence:** `reproducer=test/01_unit/compiler/loader/compat_loader_local_reloc_target_spec.spl`, `prevention=test/01_unit/compiler/loader/lazy_loader_local_reloc_target_index_spec.spl`.

## Other Lane 23 Triage (Kept `verification_pending`)
- `seed_nested_call_rfind_missing_2026-11-15`: active `@workaround` in `src/compiler/90.tools/fix/rules/impl_/lint_star_import.spl:481-483` awaits supersession of pre-fix frozen Stage-1 seed binaries.
- `trace_seed_interp_refuses_owned_process_v3_2026-11-06`: stubbed `rt_process_owned_v3_*` / pin helpers remain in `src/compiler_rust/compiler/src/interpreter_extern/mod.rs:2241-2274`.
- `simple_lint_ast_rules_unwired_2026-07-19`: awaits tools-full Stage 4 CLI with `simple_lint`.
- `bool_typed_parameter_accepts_non_bool_and_jit_corrupts_it_2026-08-04`: awaits full expression-kind non-bool rejection and native rebuild.
- `compiler_lib_order_flakes_condvar_snapshot_discriminants_2026-12-13`: awaits Windows `--lib` and `*_spec.spl` close-evidence pair.
