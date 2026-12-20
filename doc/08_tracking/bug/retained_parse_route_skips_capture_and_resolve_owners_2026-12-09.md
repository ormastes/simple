# Retained parse route does not promote the capture registry or resolve memo (2026-12-09)

Status: OPEN. Found in review of the parse-fiber scope fix
(`parse_fiber_child_unscoped_tldr_render_2026-12-09.md`); not fixed there.

## Observation

`CompilerDriver.parse_exact_frontend_selected_v1`
(`src/compiler/80.driver/driver_source_parse_selected.spl`) parses inside a
transient scope, then pauses, promotes the parse result, calls
`driver_promote_retained_frontend_owners_v1` and the target receipt, and ends
the scope. It does not call:

- `flat_pool_capture_registry_promote_transient_owner_v1`
  (`_FlatAstBridge/module_assembly.spl`): the capture registry
  (`_fab_captured_paths` / `_fab_captured_keys`) gets a row from the first
  parse of every frontend cache miss (`frontend.spl:209`);
- `module_loader_resolve_promote_transient_owner_v1`
  (`core/interpreter/module_loader_resolve.spl`): the module-resolve memo.

The native-build TLDR emit (`_module_artifacts_emit_impl_v1`) and the
parse-fiber scopes promote both. On the retained route, rows those registries
gain inside the scope are not promoted before the scope ends, so they can
point into reclaimed memory.

## Affected callers

Every caller of `parse_exact_frontend_selected_v1` /
`parse_full_frontend_selected_v1` that runs on the scoped branch, including
the plain `--parse-shard` child (`SIMPLE_FILE_FIBERS=0`, used by the p3 helper
scripts and `profile-cross-language-full-matrix`).

## Not yet shown

No crash or wrong value has been attributed to this. A spec that parses two
cache-miss files through the retained route and then reads
`flat_pool_capture_already_captured` for the first one would show whether the
row survives.

## Fix direction

Promote the same owner set in the retained route's teardown as the emit and
the parse-fiber scopes do, ideally through one shared teardown helper.
