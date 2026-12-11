# module_loader_spec 9/22 and module_loader_partial_mapping_rollback_spec semantic error (2026-12-11)

**Status:** fixed 2026-12-12 (spec-only; no product change). **Severity:** P3. **Area:** compiler / loader.

## Observation

- `test/01_unit/compiler/loader/module_loader_spec.spl` passes 9 of 22.
  `smf_reader_memory_binding_decode_changes_exported_set_2026-09-19.md` records
  the same failing set before and after the PR #16067 compat-loader change.
  `module_loader_load_unrunnable_jit_method_not_found_2026-08-19.md` (fixed: `stats` not found on `object`) once recorded 22/22. That signature is gone. The 13 failures at tip are: 3x `function InstantiationRecord not found` in `set_metadata_for_test` (spec line 201); 4x `expected unexpected to equal <spec path>`; 4x `expected true to equal false`; 1x `expected false to equal true`; 1x `expected stale to equal hot_reload_fn`.
- `test/01_unit/compiler/loader/module_loader_partial_mapping_rollback_spec.spl`
  stops with a spec-level semantic error before any example runs:
  `file_read_bytes(...).unwrap()` is called on an Array, not an Option
  (`error[SPL-PAT-001]`). At tip `fd1e1692036`, 0 examples executed; module_loader_spec 9/22.

Both were noted in PR prose only and never filed.

## Unblock

Rollback spec: drop the `.unwrap()` (or match the current `file_read_bytes`
return type). module_loader_spec: bisect the 13 failures from the 22/22 state.

## Resolution (2026-12-12)

No failure was a loader product bug.

**module_loader_spec (9/22 -> 23/23).** The spec was rewound by the release
transplant `88aac2ffe28` ("rebase(main): transplant current main tree onto
release/1.0", the same class as
`spec_helpers_dropped_by_release_transplant_88aac2ffe28_2026-11-04.md`). The
last good version is `396b8ad7998` (23 examples); the transplant replaced it
with a pre-`6ac85dab713` copy (22 examples), losing two updates:

- `6ac85dab713` feat(loader): require explicit module load intent. `load(path)`
  now means `ModuleLoadIntent.SmfArtifact` and rejects a `.spl` source as
  `invalid SMF artifact`; source registration needs
  `load_with_intent(path, ModuleLoadIntent.SourceMetadata)`. The rewound spec
  called `load(<.spl path>)`, which caused 10 of the 13 failures:
  4x `expected unexpected to equal <spec path>`, 4x `expected true to equal false`
  and 1x `expected false to equal true` (the module was never registered, so
  unload had nothing to clear), and 1x `expected stale to equal hot_reload_fn`.
  The commit also added the example "does not silently downgrade invalid SMF
  bytes to source metadata", which the rewind dropped.
- `396b8ad7998` renamed `InstantiationRecord` to `JitInstantiatorRecord` in the
  spec, following `fa47be65946` (the de-JIT name-collision sweep). This caused the
  3x `function InstantiationRecord not found` at `set_metadata_for_test`.

Fix: restored the `396b8ad7998` content with the legacy `test/unit/` paths
rewritten to `test/01_unit/` (the legacy tree was deleted 2026-11-09).

**module_loader_partial_mapping_rollback_spec (0 executed -> 2/2).**
`file_read_bytes` returns `[u8]` (empty on failure), so `.unwrap()` was a
semantic error. The spec now uses `file_read_bytes_result` and fails the example
on `Err` rather than dropping the unwrap and passing `[]` on silently.

Rust seed `bin/local/simple test`: module_loader_spec before 9/22, after 23/23;
rollback spec before 0 executed (1 file-level failure), after 2/2.
Close evidence: reproducer `test/01_unit/compiler/loader/module_loader_spec.spl`
(23/23), prevention `test/01_unit/compiler/loader/module_load_intent_spec.spl`
(4/4, pins the explicit-intent contract the rewound spec violated); the
rollback spec `test/01_unit/compiler/loader/module_loader_partial_mapping_rollback_spec.spl`
is 2/2.
