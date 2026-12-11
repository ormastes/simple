# module_loader_spec 9/22 and module_loader_partial_mapping_rollback_spec semantic error (2026-12-11)

**Status:** open, pre-existing. **Severity:** P3. **Area:** compiler / loader.

## Observation

- `test/01_unit/compiler/loader/module_loader_spec.spl` passes 9 of 22.
  `smf_reader_memory_binding_decode_changes_exported_set_2026-09-19.md` records
  the same failing set before and after the PR #16067 compat-loader change.
  `module_loader_load_unrunnable_jit_method_not_found_2026-08-19.md` once recorded 22/22.
- `test/01_unit/compiler/loader/module_loader_partial_mapping_rollback_spec.spl`
  stops with a spec-level semantic error before any example runs:
  `file_read_bytes(...).unwrap()` is called on an Array, not an Option
  (`error[SPL-PAT-001]`). At tip `fd1e1692036`, 0 examples executed; module_loader_spec 9/22.

Both were noted in PR prose only and never filed.

## Unblock

Rollback spec: drop the `.unwrap()` (or match the current `file_read_bytes`
return type). module_loader_spec: bisect the 13 failures from the 22/22 state.
