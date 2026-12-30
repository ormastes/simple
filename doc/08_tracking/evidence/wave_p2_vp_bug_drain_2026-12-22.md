# Wave P2 Verification Evidence — VP Bug Drain (2026-12-22)

- **Lane:** P2 (`wave-p2-vp-bug-drain`)
- **Branch:** `work/rel100-carbon-wave-p2-vp-bug-drain-20261222`
- **Base SHA (`F_BASE`):** `5f1e910f36e351bc89c58959a4b08dbde7eb362b`
- **Host:** `linux_aarch64` (NVIDIA GB10)
- **Frozen seed (`<tip-seed>`):** `sha256: b971462491a23d668f82529274bed61f1fa738cad10d7ef8bcfbb326270668d5` (zero Cargo builds/tests executed in this lane)

## Summary

All 4 assigned `verification_pending` bug shards remain honestly HELD `verification_pending` (`rc=1` on `tracking/main.spl close bug <id> --dry-run` for all 4). Zero false closures.

| Bug ID | Priority | Disposition | Key Live Evidence at `F_BASE` | Remaining Blocker |
|---|---|---|---|---|
| `doctest_surfaces_registered_but_not_executed_2026-09-19` | P2 | HELD `verification_pending` | `--spl-doctest src/compiler/15.blocks/blocks/mod.spl` **4/4 PASS** (`rc=0`, `1955ms`); Wave M2 `fail` receipt marked `stale`; 4 specs + `README.md` PASS | `config/sdoctest.sdn` `path_runs: exclude` policy decision + `selfhosted_cli` full-CLI qualification (`not_run`) |
| `server_compiler_bootstrap_moving_rust_inputs_2026-08-12` | P3 | HELD `verification_pending` | `bootstrap-pin-archive.shs --selftest` **11 assertions PASS** (`rc=0`) | Full pinned snapshot bootstrap + strict web/DB native server gates (`not_run`) |
| `sffi_authority_census_ambient_call_gap_2026-08-24` | P3 | HELD `verification_pending` | 3 HIR/ambient specs PASS (6/6, 1/1, 2/2); census `--summary` PASS (`25507` raw sites, `1831` ambient) | Native binary run of 3 specs, whole-tree `sffi_hir_call_rows`, criterion 4 contract ID (`not_run`) |
| `editor_jit_run_route_blockers_2026-05-28` | P2 | HELD `verification_pending` | `editor_jit_import_resolution_spec.spl` 4/4 PASS (`rc=0`); strict-JIT `--version` **`rc=1`** (`[engine-demotion]` 103 externs + 10 `font_atlas_*` visibility errors) | `blk_p5a_w3_thor` (`jit.rs` extern bridge + items 1/2) + `blk_p2_b4_font_atlas_visibility` |

## Detailed Command Outputs

### 1. `doctest_surfaces_registered_but_not_executed_2026-09-19` [P2]

- `SIMPLE_BIN=<tip-seed> SIMPLE_LIB=src <tip-seed> test --spl-doctest src/compiler/15.blocks/blocks/mod.spl --mode=interpreter`
  - `PASS  src/compiler/15.blocks/blocks/mod.spl (4 passed, 0 failed, 1955ms)`
  - `SPL Doctest: 4 passed, 0 failed, 0 skipped` (`rc=0`)
  - Supersedes Wave M2 receipt `rcpt_m2_b3_spl_comment_fail_20261221` (which omitted `--spl-doctest`), now marked `stale`.
- `test/01_unit/app/test_runner_new/sdoctest_discovery_spec.spl` (`--mode=interpreter`): `27 total, 27 passed, 0 failed` (`rc=0`)
- `test/01_unit/app/test_runner_new/spl_doctest_discovery_spec.spl` (`--mode=interpreter`): `17 total, 17 passed, 0 failed` (`rc=0`)
- `test/01_unit/app/test_runner_new/doctest_source_owner_spec.spl` (`--mode=interpreter`): `4 total, 4 passed, 0 failed` (`rc=0`)
- `test/02_integration/app/test_runner_sdoctest_md_lane_only_spec.spl` (`--mode=interpreter`): `3 total, 3 passed, 0 failed` (`rc=0`)
- `README.md` sdoctest (`--mode=interpreter`): `PASS  README.md (1 passed, 0 skipped, 41ms)`, `SDoctest Results: 1 total, 1 passed, 0 failed, 0 skipped, 0 errors` (`rc=0`)
- `config/sdoctest.sdn` line 10 still sets `path_runs: exclude`.
- Shard updates: added `selfhosted_cli` scope selector (`stage=selfhosted`, `execution=native`), `crit_p2_b1_md_scope_and_full_cli` (`all_required_routes`), `rcpt_p2_b1_spl_doctest_4_20261222` (`pass`, `executed_count=4`), fresh discovery receipts, `rcpt_p2_b1_md_scope_and_full_cli_not_run_20261222` (`not_run`, `artifact_digest=""`), and narrowed blocker `blk_p2_b1_md_scope_and_full_cli`.

### 2. `server_compiler_bootstrap_moving_rust_inputs_2026-08-12` [P3]

- `sh scripts/bootstrap/bootstrap-pin-archive.shs --selftest`
  - Script `sha256: 3e68f39fde21ec6a174cfc7ba693a29643348dbde94ab347f7944fc0b0db9581`
  - `PASS — 11 selftest assertion(s) checked, pinned snapshot is a git checkout isolated from live edits` (`rc=0`)
- Shard updates: added `linux_sh` and `stage0_pin_bootstrap` scope selectors, `crit_p2_b2_pin_archive_selftest` + `crit_p2_b2_full_pin_bootstrap_and_servers` (`all_required_routes`), passing selftest receipt (`executed_count=11`), `not_run` receipt (`artifact_digest=""`), and blocker `blk_p2_b2_full_pin_bootstrap_and_servers`.

### 3. `sffi_authority_census_ambient_call_gap_2026-08-24` [P3]

- `test/01_unit/compiler/tools/sffi_hir_call_rows_spec.spl` (`--mode=interpreter`): `6 total, 6 passed, 0 failed` (`rc=0`)
- `test/02_integration/compiler/sffi_hir_call_rows_spec.spl` (`--mode=interpreter`): `1 total, 1 passed, 0 failed` (`rc=0`)
- `test/03_system/compiler/sffi_ambient_census_acceptance_spec.spl` (`--mode=interpreter`): `2 total, 2 passed, 0 failed` (`rc=0`)
- `sh scripts/audit/sffi-call-authority-census.shs --summary` (`rc=0`, script `sha256: 15c1a5984daad4346cc83660d2e6a4d0908fc89bda8a08820002c109e92b1b58`):
  - `raw_call_sites`: `25507`
  - `distinct_called_symbols`: `4647`
  - `caller_files`: `3565`
  - `lexical_unsafe_call_sites`: `5701`
  - `function_unsafe_call_sites`: `2392`
  - `missing_authority_call_sites`: `15583`
  - `ambient_call_sites`: `1831`
  - `coverage`: `partial: source scanner; ambient rows lack resolved HIR owner`
- Shard updates: added `seed_interp`, `shell_census`, and `native_hir_contract` scope selectors, 5 acceptance criteria, 4 passing receipts, 1 `not_run` receipt (`artifact_digest=""`), and blocker `blk_p2_b3_native_hir_and_contract_id`.

### 4. `editor_jit_run_route_blockers_2026-05-28` [P2]

- `test/01_unit/app/editor/editor_jit_import_resolution_spec.spl` (`--mode=interpreter`): `4 total, 4 passed, 0 failed` (`rc=0`)
- `SIMPLE_LIB=src SIMPLE_EXECUTION_MODE=jit SIMPLE_JIT_STRICT=1 <tip-seed> run src/app/editor/main.spl --version` (`rc=1`):
  - Emitted `[engine-demotion] reason=hybrid-interp-splice` covering `103` `rt_*/spl_*` extern symbols.
  - Emitted 10 semantic visibility errors:
    - private fn `font_atlas_pixel_at` of `src/lib/nogc_sync_mut/text_layout/font_types.spl` not visible to `backend_directx_font.spl`, `backend_vulkan_font.spl`, `engine.spl` (3 errors).
    - private fn `font_atlas_pixel_count` of `src/lib/nogc_sync_mut/text_layout/font_types.spl` not visible to `backend_cuda.spl`, `backend_directx_font.spl`, `backend_metal_font.spl`, `backend_opencl.spl`, `backend_rocm.spl`, `backend_vulkan_font.spl`, `engine.spl` (7 errors).
- Shard updates: added `seed_interp` scope selector alongside preserved `primary` (`seed`/`jit`/`cranelift`), added `crit_p2_b4_editor_jit_import_resolution` and `crit_p2_b4_strict_jit_zero_demotion` (`all_required_routes`), added passing seed-interp receipt (`executed_count=4`) and honest `fail` receipt on `primary` (`executed_count=1`), preserved `blk_p5a_w3_thor`, and appended `blk_p2_b4_font_atlas_visibility`.
