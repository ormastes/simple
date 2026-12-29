# Wave 5F-8a Closure Evidence: `schema_type_binding_fails_on_any_warning_2026-12-24`

- Date: 2026-12-29
- Bug ID: `schema_type_binding_fails_on_any_warning_2026-12-24` (P2)
- Worktree Base: `origin/release/1.0.0` (`838b21d4924c18970c9bc32a0f872831f8be3c84`)
- Root-Cause Fix Commit: `8419e6b10cf01cd35bae163a5b5e9f6a258362cc` (`fix(hir): keep coded lowering warnings in their own list`)
- Source Changes in This Wave: None (0 `src/` edits, 0 `config/build/carbon_lib_packs.sdn` edits)

## Root-Cause and Ancestry Verification

Commit `8419e6b10cf01cd35bae163a5b5e9f6a258362cc` split `HirLowering.warning(...)` records into `HirLowering.warnings` instead of `HirLowering.errors`, so all seven `self.errors.len() != 0` fail-closed guards in `src/compiler/20.hir/data_type_binding_v1.spl` (`:38`, `:47`, `:62`, `:64`) and `src/compiler/20.hir/data_semantic_type_identity_v1.spl` (`:217`, `:225`, `:255`) check genuine lowering errors only while coded warnings no longer block schema preparation or binding.

Ancestry checks:
- `git merge-base --is-ancestor 8419e6b10c 7ceca7d5543f57c0c3ddada936494fdb983cd3fe` (fresh seed `SEED`): **YES**
- `git merge-base --is-ancestor 8419e6b10c 4c7b648b53d18a2c19e631a76b28204191ebf08c` (admitted Stage-2 `rc.86`): **YES**

## Verification Receipts (linux_x86_64)

Binary:
- `SEED`: fresh local Rust seed interpreter (`source_sha=7ceca7d5543f57c0c3ddada936494fdb983cd3fe`, `sha256=bb5668539aaa64c751060858f82138a55f6cb5c2dfca253e6be86461ea6ed395`)

All 4 specs executed sequentially under `systemd-run --user --scope -p MemoryMax=5G -- timeout 180s`:

| Spec | Mode | Executed | Passed | Failed | Exit |
|------|------|----------|--------|--------|------|
| `test/01_unit/compiler/hir/data_schema_warning_binding_repro_spec.spl` | interpreter | 4 | 4 | 0 | 0 |
| `test/01_unit/compiler/hir/data_schema_concrete_binding_prevention_spec.spl` | interpreter | 3 | 3 | 0 | 0 |
| `test/01_unit/compiler/hir/data_schema_unbound_name_erasure_prevention_spec.spl` | interpreter | 3 | 3 | 0 | 0 |
| `test/01_unit/compiler/hir/data_semantic_type_identity_v1_spec.spl` | interpreter | 21 | 21 | 0 | 0 |

Total: 31/31 PASS.

### Reproducer Coverage (`data_schema_warning_binding_repro_spec.spl`)
1. `W-HIR-UNDECL-IMPORT-001` during `data_prepare_module_type_bindings_v1`: `prepared.is_ok()`, `lowering.errors.len() == 0`, `lowering.warnings.len() > 0`, concrete `Row` / `i64` field / `generic_type_canonical_v2` bindings succeed.
2. `W-HIR-PRIVATE-IMPORT-001` from cross-directory non-pub function import: `prepared.is_ok()`, `lowering.errors.len() == 0`, `lowering.warnings.len() > 0`, concrete `Row` binding succeeds.
3. `W-ANY-COMPILE-001` from a non-schema `type LegacyBlob = any` alias alongside `struct Row`: `prepared.is_ok()`, `lowering.errors.len() == 0`, `lowering.warnings.len() > 0`, concrete `Row` binds while `LegacyBlob` and `any` remain refused; under `forbid_written_any = true`, `[E-ANY-COMPILE-001]` fails closed.
4. Negative controls: missing module surface import (`sch.absent`) populates `lowering.errors` and fails closed on both preparation and binding; unresolved schema type name (`MissingSchemaType`) fails closed even on a warning-bearing module.

## Close Evidence

- Reproducer spec: `test/01_unit/compiler/hir/data_schema_warning_binding_repro_spec.spl`
- Prevention spec: `test/01_unit/compiler/hir/data_schema_concrete_binding_prevention_spec.spl`
