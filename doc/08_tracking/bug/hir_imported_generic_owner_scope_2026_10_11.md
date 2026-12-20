# Imported generic composite field owner scope

Status: CLOSED (verified 2026-12-13 on rc-1.0.0-rc.74) — prior note: OPEN; draft repair and regression fixture AUTHORED_UNEXECUTED.

Observed Phase 4 Caret suite producer 4cca9585 emits unresolved Op/Cpl diagnostics for imported SimpleRing<Op,Cpl>. Source inspection confirms ModuleSurfaceComposite retains parameters, but imported field dependency registration and projection did not bind them. Local prescan_composite_field_types already provides a saved/restored binder scope.

Draft repair filters declared owner parameters from transitive dependency materialization, installs a lexical Class scope for field projection, preserves TypeParam names/bounds through the existing prescan parameter map, and restores consumer state. Both scalar and nested imported projections prefer active owner binders over qualified same-spelled module declarations. Non-generic dependencies remain materialized in the existing consumer scope.

Regression: test/fixtures/native/imported_generic_owner_scope/{owner,main}.spl covers imported generic class/struct fields, optional and array containers, nested generic Packet<Op>, and same-spelled owner/consumer decoys. Existing imported_generic_fields is the non-generic dependency control. Main returning zero is not semantic execution evidence. Admission requires actual HIR field-map checks, concrete specialization and executed field reads, plus normal compiler/core/MCP verification. No producer rebuild or PASS claimed yet.

Related but distinct: explicit call type arguments are discarded in the parser; inferred optional generic results can produce Some(nil). This field-scope draft does not claim to fix those call-transport defects.

Astra source review accepted saved/restored owner scope, dependency filtering and binder-first projection; review identified optional has_X sugar and exact has_-prefixed binder preservation, now included. Review does not establish executable qualification.

**Revalidated 2026-11-02: still plausible because OPEN; draft repair and regression fixture AUTHORED_UNEXECUTED; no merged fix commit with a passing regression is cited in this doc.**

## 2026-11-03 lane s3g3: fix-implemented-verification-pending
- The draft repair is already in the tree: commit `e14301086a9` (2026-10-10) added owner-parameter-filtered
  `materialize_imported_composite_field_dependency`, the lexical `ScopeKind.Class` scope plus
  `project_imported_owner_type_parameters` and saved/restored `prescan_type_parameters` in
  `src/compiler/20.hir/hir_lowering/_Items/module_import_registration.spl` (~lines 667-722); regression
  fixture `test/fixtures/native/imported_generic_owner_scope/{owner,main,construction}.spl` (`ba43b600708`).
- Remaining: executed evidence only. Verify with a stage3 `check`/`native-build` of `main.spl` (no
  unresolved `Op`/`Cpl`), then `construction.spl` must exit 0 with empty stdout/stderr.

## 2026-12-13 rc-74 LLVM native verification receipt (CLOSED)

- **Compiler binary:** `/dev/shm/rc_p34_wave4_20261213/rc74-readonly/unpack/simple-bootstrap-1.0.0-rc.74-linux-aarch64/bin/simple` (`simple-runtime` sha256 `ffd2e43618884402d13a46895a3d9c4369015f5a6ecba1900bdc92e72235f857`, `rc-1.0.0-rc.74`).
- **Native LLVM fixtures (`--source test/fixtures/native --source src/lib --entry-closure`):**
  - `test/fixtures/native/imported_generic_owner_scope/main.spl`: `BUILD_EXIT=0` (43.92s, max RSS `480840` kB), `RUN_EXIT=0` (0.00s, max RSS `1060` kB), stdout `0` bytes, stderr `0` bytes.
  - `test/fixtures/native/imported_generic_owner_scope/construction.spl`: `BUILD_EXIT=0` (35.78s, max RSS `428084` kB), `RUN_EXIT=0` (0.00s, max RSS `1060` kB), stdout `0` bytes, stderr `0` bytes.
- **HIR unit specs (`--mode=interpreter`):**
  - `test/01_unit/compiler/hir/imported_generic_field_dependencies_spec.spl`: `5/5` PASS (includes `Packet<Op>` / `Channel<Op, Cpl>` HIR `struct_field_types_by_name` owner-binder check with consumer/owner decoy structs).
  - `test/01_unit/compiler/hir/imported_generic_signature_dependencies_spec.spl`: `4/4` PASS.
  - `test/01_unit/compiler/hir/imported_generic_owner_method_scope_spec.spl`: `11/11` PASS.


## Closure Verification (2026-12-17, carbon-bugclose-20261217, linux_aarch64)

- Status: **closed** (`fixed`) on `dd6ad615d4f` for `hir_imported_generic_owner_method_scope_2026_10_12`.
- Verified HIR and `50.mir` fixes present on `dd6ad615d4f` and inside rebuilt `STAGE2` (`805680411c35`, sha256 `519d0a7279b1594d9d414a51528d97c924e265640529cd81d64221b44690dea7`).
- `SEED` (`7822808ad2d75b96`) `--mode=interpreter`:
  - `test/01_unit/compiler/hir/imported_generic_owner_method_scope_spec.spl`: `11/11` PASS (`rc=0`)
  - `test/01_unit/compiler/hir/imported_generic_signature_dependencies_spec.spl`: `4/4` PASS (`rc=0`)
  - `test/01_unit/compiler/50.mir/imported_generic_class_raw_slot_and_erased_return_spec.spl`: `2/2` PASS (`rc=0`)
- `STAGE2` `native-build --backend=llvm --entry-closure`:
  - `test/fixtures/native/imported_generic_owner_scope/main.spl`: build `rc=0`, run `rc=0`
  - `test/fixtures/native/imported_generic_owner_scope/construction.spl`: build `rc=0`, run `rc=0`
  - `test/fixtures/native/imported_generic_method_boxing/main.spl`: build `rc=0`, run `rc=0`, stdout `imported-generic-method-boxing PASS`
