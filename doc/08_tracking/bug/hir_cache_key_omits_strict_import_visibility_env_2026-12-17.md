# HIR cache key omits strict import and member-visibility env switches

- **ID:** `hir_cache_key_omits_strict_import_visibility_env_2026-12-17`
- **Severity:** P3
- **Found:** 2026-12-17 (independent review of PR #17941), fixed & closed 2026-12-17
- **Component:** `compiler.driver` (`src/compiler/80.driver/driver_hir_cache.spl`)
- **Status:** CLOSED

## Root Cause

HIR lowering directly consults three environment switches using exact `== "1"` checks (default off):

- `SIMPLE_STRICT_PRIVATE_IMPORTS`:
  - `src/compiler/20.hir/hir_lowering/_Items/module_import_resolution.spl:911` (`glob_private_strict` for root globs)
  - `src/compiler/20.hir/hir_lowering/_Items/module_import_resolution.spl:1587` (`[E-HIR-PRIVATE-IMPORT-001]` error vs `[W-HIR-PRIVATE-IMPORT-001]` warning)
- `SIMPLE_STRICT_IMPORTS`:
  - `src/compiler/20.hir/hir_lowering/_Items/module_import_registration.spl:1545` (`[E-HIR-UNDECL-IMPORT-001]` error vs `[W-HIR-UNDECL-IMPORT-001]` warning)
  - `src/compiler/20.hir/hir_lowering/types.spl:2068` (`[E-HIR-UNDECL-IMPORT-002]` hard error on undeclared imported type)
- `SIMPLE_HIR_ENFORCE_MEMBER_VISIBILITY`:
  - `src/compiler/20.hir/hir_lowering/types.spl:948` (`enforce_member_visibility` field)

`_hir_cache_env_switches_text_v1` in `src/compiler/80.driver/driver_hir_cache.spl` folded the staged char/match diagnostic modes (PR #17941) but omitted these three switches. As a result, a warm HIR cache populated by a default build could be reused when any of these strict flags was enabled, silently skipping the strict HIR lowering errors.

## Fix

Updated private helper `_hir_cache_env_switches_text_v1` in `src/compiler/80.driver/driver_hir_cache.spl` (no `pub` signature change) to read each switch via `env_get_opt` and fold `<NAME>=1\n` only when its value equals `"1"`:

- Unset, empty, explicit-off (`"0"`, `"false"`, `"off"`), and non-`"1"` spellings match lowering's exact `== "1"` check and keep the default HIR cache key byte-identical.
- Enabling any combination of the three switches produces 8 pairwise-distinct cache keys, and equivalent enabled configurations (e.g., enabled switch with explicit-off siblings) share one key.

## Verification

Verified serially on Windows `x86_64` with `C:/dev/keep/seeds/simple-local-20261205-lazyjit-beta.exe` (`SIMPLE_LIB=C:/dev/lanes/rel100-hir-cache-strict-keys-20261217/src`, base `283cdc5d3bf7c2b471613f586c0c39a2d77062b9`):

- Reproducer before fix: `test/01_unit/compiler/driver/hir_cache_strict_import_visibility_mode_key_spec.spl` — RED (`executed=4 passed=0 failed=4`).
- Reproducer after fix: `test/01_unit/compiler/driver/hir_cache_strict_import_visibility_mode_key_spec.spl` — GREEN (`executed=4 passed=4 failed=0`).
- Prevention after fix: `test/01_unit/compiler/driver/hir_cache_strict_import_visibility_default_key_spec.spl` — GREEN (`executed=3 passed=3 failed=0`).
- Sibling regression specs after fix:
  - `test/01_unit/compiler/driver/hir_cache_staged_diagnostic_mode_key_spec.spl` — GREEN (`executed=4 passed=4 failed=0`).
  - `test/01_unit/compiler/driver/hir_cache_staged_diagnostic_default_key_spec.spl` — GREEN (`executed=4 passed=4 failed=0`).
