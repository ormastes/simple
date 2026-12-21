# Seed: SPL-PAT-001 location names the importing file, not the defining file

- id: seed_spl_pat_001_location_names_importer_file_2026-11-13
- Status: CLOSED (P3) (2026-12-21: verified on rebuilt tip seed; previously wait-verify 2026-12-08 after `src/compiler_rust` fix)
- severity: P3 (diagnostic quality)
- found: 2026-11-13, lane work/option-pattern-shape-20261113

## Symptom

When the offending pattern is in an imported module, the seed's
`DiagLocation.render` prints the ROOT file with the imported file's line/column,
e.g. `src/app/mcpgdb/main.spl:67:9 (fn extract_string_field_with_pattern)` for a
site that is really `src/app/mcpgdb/json_helpers.spl:67`. Only the `(fn ...)`
name is reliable.

## Cause

`hir/lower/import_loader.rs` deliberately keeps `current_file` at the caller
while imported bodies are lowered; `option_pattern_shape_diag.rs` reads
`self.current_file`.

## Fix direction

Carry the defining module path on the lowered function (or swap
`current_file` around imported-body lowering) and render that.

## Addendum 2026-12-06 (lane p3-k2) — still blocked

- Re-verified at `origin/release/1.0.0` (`c8f2ea06adc`): all four SPL-PAT-001
  `DiagLocation` sites still read the raw `self.current_file`
  (`expr/control.rs:1240,1354`, `stmt_lowering.rs:3871,4019`), which stays the
  entry file while import flattening lowers imported bodies.
- The fix helper already exists: `body_diagnostic_file()`
  (`hir/lower/lowerer.rs:1471`) resolves the defining module through the
  flattener's owner attribute — added for the sibling attribution bug
  `seed_lowering_error_names_entry_file_not_defining_module_2026-11-26` — but
  the SPL-PAT-001 sites were never switched to it.
- Next action: point the four sites at `body_diagnostic_file()` in the Rust
  seed, cargo rebuild, redeploy. No pure-Simple lane can change seed
  diagnostics.


## 2026-12-08 — ARM64 Linux P3 audit (a3-6)

- Source-verified `src/compiler_rust/compiler/src/hir/lower/expr/control.rs:1255,1369` and `stmt_lowering.rs:3877,4025` still pass `self.current_file.as_deref()` instead of `self.body_diagnostic_file()`. Remains `open` (Rust seed change + rebuild required).

## 2026-12-08 — FIX-P3-SEED-QUICK (`wait-verify`)

- Switched all four SPL-PAT-001 `DiagLocation.file` sites in `src/compiler_rust/compiler/src/hir/lower/expr/control.rs` and `src/compiler_rust/compiler/src/hir/lower/stmt_lowering.rs` to `self.body_diagnostic_file()`.
- Added `spl_pat_001_location_names_defining_module_not_importer_file` in `src/compiler_rust/compiler/src/hir/lower/tests/option_non_option_tests.rs`.
- Verified: `cargo test -p simple-compiler --lib option_non_option_tests` (17 passed, 0 failed). Awaiting seed rebuild/redeploy of `bin/local/simple`.

## Update 2026-12-21 (Wave H2, `linux_aarch64`)

- Verified on `<tip-seed>` (SHA-256 `a9bafa3a887e5b404833def296a388fc7d18c2f382d51c12838879195aca476c`) at `0c85b401ff89d60236981a5f0caab5b2d4fdec65`:
  - All 4 `report_if_never_option_with_owner` `DiagLocation` sites in `src/compiler_rust/compiler/src/hir/lower/expr/control.rs` (`2180`, `2295`) and `stmt_lowering.rs` (`5718`, `5872`) use `self.body_diagnostic_file()`.
  - Direct strict Cranelift JIT two-file probe emits `error[SPL-PAT-001]: .../def_mod.spl:3:9 (fn bad_match): pattern \`Some(_)\` expects Option<T>, found i64 (statement form)` (`RC=1`), naming the defining file `def_mod.spl`.
  - `test/01_unit/compiler/hir/match_some_on_plain_i64_is_compile_error_spec.spl --mode=interpreter` -> `5 total, 5 passed, 0 failed` (`RC=0`).
  - Added CU-015 probe spec `test/01_unit/compiler/hir/spl_pat_001_defining_file_location_spec.spl` -> `2 total, 2 passed, 0 failed` (`RC=0`).
- Status: CLOSED (P3). Evidence: `doc/08_tracking/evidence/wave_h2_p3_seed_jit_vp_2026-12-21.md`.
