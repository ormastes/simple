# Platform Module Unification (Prevention)

**Source Spec:** [platform_module_unification_prevention_spec.spl](../../../../../test/01_unit/lib/platform/platform_module_unification_prevention_spec.spl)
**Covers:** `src/lib/nogc_sync_mut/platform/__init__.spl`, `scripts/check/module_file_dir_ambiguity_baseline.txt`, `scripts/check/check-module-file-dir-ambiguity.shs`
**Tracks:** `platform_module_shadowing_and_unknown_import_segv_2026-09-01`

## Overview

Prevents re-introducing the dual `platform.spl` / `platform/__init__.spl` collision by verifying the file module deletion, `target_ext` ownership, baseline removal, and green `check-module-file-dir-ambiguity.shs` run.

## Scenarios

1. **Single Owner Invariant:** Confirms `src/lib/nogc_sync_mut/platform.spl` is absent, `platform/__init__.spl` delegates `exe_ext`/`lib_ext` to `target_exe_ext()`/`target_lib_ext()`, and `module_file_dir_ambiguity_baseline.txt` no longer grandfathers it.
2. **Gate Compliance:** Executes `scripts/check/check-module-file-dir-ambiguity.shs` and verifies `0 new, 0 stale`.
