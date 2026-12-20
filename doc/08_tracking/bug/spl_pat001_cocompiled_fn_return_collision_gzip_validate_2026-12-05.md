# SPL-PAT-001 false positive: co-compiled same-named function resolves to the wrong module (gzip_validate)

- **Status:** fixed in seed source (needs seed redeploy to reach `~/.cache/simple-interim-seed`)
- **Date:** 2026-12-05
- **Component:** Rust seed, interpreter SPL-PAT-001 pre-check
  (`src/compiler_rust/compiler/src/hir/lower/option_pattern_shape_diag.rs`, `interp_ast_guard`)
- **Seen with:** deployed seed `bec67a7cec4`

## Symptom

Specs that co-compile both `std.nogc_sync_mut.compression.gzip` and
`std.common.compress.gzip` fail at LOAD with 0 examples executed:

```
error: semantic: error[SPL-PAT-001]: Option method 'is_some' requires an optional receiver, found `Array` (in function `gzip_validate`, line 120)
```

Observed on `test/03_system/security/simple_web_browser_engine_security_spec.spl`
(declared>=24, executed=0) and
`test/01_unit/lib/nogc_sync_mut/compression/gzip_rfc1951_1952_spec.spl`
(declared>=116, executed=0) and
`test/01_unit/lib/nogc_sync_mut/compression/gzip_decompress_owner_spec.spl`
(declared>=5, executed=0). These are the only three hits in a sweep of 119
specs that import gzip or common.compress.

## Root cause

`gzip_validate` calls its own module's `gzip_decompress(data: [u8]) -> [u8]?`,
which is an Option, so the source is correct. The bug is in the seed.

`check_interpreter_option_shapes` runs over the FLATTENED program
(`interpreter_eval.rs::evaluate_module_items`). Its `collect_symbols` filled
`fn_returns: HashMap<String, AstShape>` keyed by bare function name, so the
last-flattened definition won. Three co-compiled `gzip_decompress` definitions
exist. The run's own collision warning lists them as
`([u8])->Optional([u8]) vs ([u8])->[u8]`, and the `[u8]` one is
`std.common.compress.gzip`. When that module was flattened after
`compression/gzip/compress.spl`, the call `gzip_decompress(data)` inside
`gzip_validate` took the shape `Array`, and `.is_some()` was rejected.

Whether a spec hit the error depended only on import order. The untyped `data`
parameter was not the trigger: typing it as `data: [u8]` alone still reproduces
the error.

## Fix

- **Seed:** callee return shapes now resolve per owner. A name whose
  co-compiled definitions all agree still resolves globally. A name whose
  definitions disagree resolves only through the caller's own module, read
  from the flattener's `FLATTEN_MODULE_OWNER_ATTR_PREFIX` attribute. Any other
  caller gets `Unknown`, never another module's shape. A same-owner
  non-Option callee and an unambiguous non-Option callee are still rejected.
  Both cases are pinned by negative tests in
  `hir/lower/tests/option_non_option_tests.rs`.
- **Library: unchanged.** We tried typing it as `gzip_validate(data: [u8]) -> bool`
  and dropping the nil branch. That broke
  `gzip_rfc1951_1952_spec.spl:1312`, which pins `gzip_validate(nil) == false`.
  The same spec pins nil inputs for `gzip_get_metadata`, `gzip_extract_payload`
  and `gzip_is_compressed`. Removing that nil-input contract from the whole
  gzip facade is a separate change and needs an owner decision. Removing it
  would narrow nil acceptance, not widen it.

## Evidence

- Red spec: `test/01_unit/lib/nogc_sync_mut/compression/gzip_validate_cocompiled_collision_spec.spl`
  covers valid, corrupt and empty input, with `std.common.compress.gzip` co-compiled.
- Rust tests: `interp_shape_check_*` in `hir/lower/tests/option_non_option_tests.rs`.

## Follow-up

The same name-keyed pattern remains for `method_returns` and for top-level
`env` bindings in this guard. Classes are already owner-qualified before the
check (`qualify_flattened_classes_for_interpreter`), so collisions there are
less likely. No failure has been observed for them yet.
