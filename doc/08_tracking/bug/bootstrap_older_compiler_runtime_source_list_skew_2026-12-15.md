# A bootstrap stage compiler links a fixed runtime C list that can be older than the runtime tree it is pointed at

Status: OPEN. Severity: P2 (lane-only workaround: #include shim, not landable; rebuilding the stage compiler from current source is expected to fix it, not yet verified).
Reported 2026-12-15, release/1.0.0 Windows bootstrap lane (`rel100-bootstrap-closure-20261209`).
Line numbers below refer to current `origin/release/1.0.0` (`7365e0b8392`), not to the P3b base.

## Facts (observed 2026-12-15)

- A link-only rerun from the P4 debug-CLI ledger, using the P3b compiler (source base
  `89b7b4ac972`) with `SIMPLE_BOOTSTRAP_STAGE4` unset, failed with
  `LLVM native linking failed: unimplemented extern function(s)`.
- The only undefined symbol was `rt_package_chmod`.
- `rt_package_chmod` is defined in `src/runtime/runtime_package_chmod.c`, which is newer than
  the P3b compiler's source base.
- The P3b compiler compiled its own fixed set of runtime C sources for that link
  (47 `simple_rt_*` objects, an observed count; it matches neither list at `89b7b4ac972`, which has 43 core-C and 37 default), so the newer file was not among them.
- A lane-only `#include` shim, never to be landed, made the link succeed.

## Where the list lives (read from current source)

The runtime C source list is hardcoded as text-literal arrays in the compiler, not derived from
a scan of `src/runtime` or from the `--runtime-path` tree:

- `src/compiler/70.backend/backend/runtime_compiler.spl:1305`: `runtime_core_c_sources_v1()`,
  the `core-c-bootstrap` profile list (contains `runtime_package_chmod` in current source).
- `src/compiler/70.backend/backend/runtime_compiler.spl:1786`: `var sources: [text] = [...]`,
  the default list; replaced by `runtime_core_c_sources_v1()` when `core_c_profile` is true
  (around line 1788).
- `src/app/compile/native.spl:499`: a separate hardcoded `-x c src/runtime/...` list.
- `src/compiler/70.backend/backend/runtime_mingw_archive.spl:22`: per-source membership checks.

## Inference (not verified)

- The current tree carries a weak `rt_package_chmod` fallback in `runtime_core_host_services.c:165-200` for pre-`fa97ebcaa21` core-C producers (see `rc76_borrowed_slice_len_bootstrap_compat_2026-12-13.md`). It did not resolve this link. Not determined: whether the P3b run used the default list (which has never included `runtime_core_host_services`, so the symbol had no C owner before `fa97ebcaa21` and this is the pre-fix defect of `slim_stage2_link_omits_rt_package_chmod_runtime_object_2026-12-06`, not tree skew), or the core-C list with the mingw weak symbol not binding.
- A bootstrap stage compiler must therefore be built from source at least as new as the runtime
  tree it links. This is why the lane is rebuilding P3a/P3b from current source.

## Possible fixes

1. Derive the runtime C list from the `--runtime-path` tree (with an explicit exclusion set
   for vendored and non-hosted files).
2. Ship the list in the runtime bundle manifest so the runtime tree, not the compiler,
   owns it.
3. Fail early with a named diagnostic when the runtime tree contains a `runtime_*.c` that
   the compiler's list does not mention, instead of failing at link with an undefined symbol.

## Related

- Companion gap found in the same run: Windows has no Stage-4 compiler backfill capsule
  producer (`stage4_symbol_closure.spl:238`), tracked in bug windows_stage4_compiler_backfill_capsule_missing_2026-12-15.
- `doc/08_tracking/bug/rc76_borrowed_slice_len_bootstrap_compat_2026-12-13.md`
- `doc/08_tracking/bug/slim_stage2_link_omits_rt_package_chmod_runtime_object_2026-12-06.md`
- `doc/08_tracking/bug/c_runtime_source_list_parity_unchecked_2026-09-01.md` (same-commit parity gate; does not cover cross-version skew)
