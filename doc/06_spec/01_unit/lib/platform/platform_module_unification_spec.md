# Platform Module Unification (Reproducer)

**Source Spec:** [platform_module_unification_spec.spl](../../../../../test/01_unit/lib/platform/platform_module_unification_spec.spl)
**Covers:** `src/lib/nogc_sync_mut/platform/__init__.spl`, `src/lib/platform.spl`
**Tracks:** `platform_module_shadowing_and_unknown_import_segv_2026-09-01`

## Overview

Verifies that all host OS/arch detection, `target_ext`-delegated `exe_ext`/`lib_ext`, `resolve_command`, `temp_dir`, path re-exports, and `PlatformConfig` endian helpers resolve cleanly through `std.platform` now that `src/lib/nogc_sync_mut/platform.spl` is folded into `src/lib/nogc_sync_mut/platform/__init__.spl`.

## Scenarios

1. **Previously Shadowed Symbols Resolve:** Imports and runs `host_os`, `host_arch`, `get_host_os`, `get_host_arch`, `resolve_command`, and `temp_dir`.
2. **Co-Exported Submodule & Seam Parity:** Verifies `dir_sep`, `path_sep`, `exe_ext`, `lib_ext`, `to_native_path`, path normalization, and `PlatformConfig`.
