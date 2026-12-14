# HIR: a public directory-sibling callable displaces an explicit `use` import

**Date:** 2026-12-12
**Severity:** P1 (blocks release/1.0.0 Phase 3a; silent wrong-callee binding when it does not ICE)
**Status:** open (wait-redeploy) — compiler fix landed upstream as `fab84a4e1bb`, not yet in the lane's Stage-2; source workaround in the affected module; other-site census re-derived 2026-12-12 (appendix)
**Found by:** release/1.0.0 bootstrap lane, P3a (`build-phase3-phase4.shs --phase=p3a --compile-mode=file`)

## Symptom

P3a compiled 1712 of 1713 modules; `lib.nogc_sync_mut.sffi.dynlib_exact_admission_v1`
failed with an ICE that blocks the link:

```
unproven-call-origin: MIR call target lacks proven source/runtime/foreign origin:
callee=file_exists fn=lib.nogc_sync_mut.sffi.dynlib_exact_admission_v1._dynlib_macos_codesign_verify_v1 ... at=?
... (every call to file_exists / file_size in the module)
```

The module imports both names explicitly:
`use std.nogc_sync_mut.io_runtime.{file_exists, file_size, env_get_nullable, process_run}`.

## Root cause

`module_build.spl` Pass 0 runs `resolve_import_symbols` (explicit `use`) and
THEN `resolve_package_sibling_symbols` (implicit directory-package
visibility). The sibling pass registers every public callable of every
sibling through `register_glob_imported_symbols_depth`, and the callable
branch of `register_imported_symbol_inner` is last-writer-wins
(`self.symbols.define(local_name, ...)`; only an exact same-owner repeat is
skipped). Private sibling callables were already barred from displacing a
binding (`glob_private_would_displace`), public ones were not.

`src/lib/nogc_sync_mut/sffi/io.spl` (a sibling of the failing module)
declares `pub fn file_exists` and `pub fn file_size`, so whenever `sffi.io`
is in the build's surface registry the explicit io_runtime binding is
replaced by the sibling's function. Consequences:

- The module's own closure never imports `sffi.io`, so a unit child that
  holds neither its HIR nor its surface has no call-origin row for it:
  `provider_callable_call_origin_v1` answers `Unknown` and the callee name
  falls back to the bare `file_exists` (12-12 run, `3/4@0+fork-m2`, FAILED).
- When a row happens to exist the build PASSES but links the WRONG function:
  the 12-11 P3a object (`5/8@0+fork-m0`, byte-identical dynlib source and
  dependencies, same Stage-2 exe) has
  `U lib.nogc_sync_mut.sffi.io.file_exists` / `U lib.nogc_sync_mut.sffi.io.file_size`
  instead of `lib.nogc_sync_mut.io_runtime.*` — the sffi.io variants skip
  `host_path_native`.
- `env_get_nullable` has no same-named sibling, so it was never affected.

The pass/fail flip between the two runs is only which modules share the
unit child; the source snapshots differ in one unrelated file
(`_MirToLlvm/core_codegen.spl`).

## Evidence

- Small native-build (entry importing only the dynlib module, sffi.io NOT in
  closure): dynlib object has `U lib.nogc_sync_mut.io_runtime.file_exists`.
- Same entry plus `use std.nogc_sync_mut.sffi.io.{dir_exists}` (sffi.io in
  closure): dynlib object has `U lib.nogc_sync_mut.sffi.io.file_exists` / `U lib.nogc_sync_mut.sffi.io.file_size` (wrong callee; PASS only because this unit held sffi.io rows).
- The `Unknown`-origin ICE itself was not reproduced in a small build (its
  unit held sffi.io rows); the wrong binding above is the deterministic
  symptom of the same root cause. A P3a resume in the lane is the
  definitive check.
- With the source workaround: same sibling-in-closure entry, dynlib object has `U lib.nogc_sync_mut.io_runtime.file_exists` / `U lib.nogc_sync_mut.io_runtime.file_size`, rc=0, 0 unproven-call-origin.

## Fix

- Compiler: already fixed on origin/release/1.0.0 by `fab84a4e1bb`
  ("preserve explicit imports over package siblings in unit-TLDR AOT",
  PR #15991, spec `explicit_import_beats_package_sibling_spec.spl`): the
  sibling pass no longer displaces a binding owned by another module
  (callables, constants, re-exports). That commit is NOT an ancestor of the
  bootstrap lane base `61e722bb96e`, and the lane's Stage-2 exe (built
  2026-12-10) predates it, so the lane still has the bug until Stage 2 is
  rebuilt from a base that contains `fab84a4e1bb`.
- Source workaround (for the pre-`fab84a4e1bb` Stage-2): the dynlib module
  imports `file_exists`/`file_size` under aliases that no sibling declares.
  Applied in [9c795c4fcf52c41a04c1a5c99bc92e0c00aab098](https://github.com/ormastes/simple/commit/9c795c4fcf52c41a04c1a5c99bc92e0c00aab098)
  (PR #16359); `recover=8401f7af6dfd233ec99ba2a972e4011bfc3f4fed` identifies
  its intended-source parent. The aliases preserve the io_runtime callees and
  remain harmless once the compiler fix is deployed.

## Workaround ownership and retirement

The compiler HIR import-resolution owner owns the root fix; the bootstrap lane
owner must rebuild and qualify Stage 2 from a source revision containing it.
This alias only avoids the defective lookup in the affected dynlib module: it
does not repair other import sites, prove the full P3a build, or qualify a new
Stage-2 producer. Keep this bug open and the workaround tagged until that
producer passes the original-form import regression; then retire the alias and
annotation in a separate narrow change. Fetching or merging the root fix alone
is not retirement evidence.

## Other sites

A static census (single-line `use X.{...}` items vs `pub fn` of the same
name in another file of the same directory, excluding the import's own
module) finds 204 sites (131 under `src/lib`). Under the pre-`fab84a4e1bb`
Stage-2 each silently binds the sibling whenever the sibling is in the
build's registry; it either links the wrong function or fails
unproven-call-origin. `process_run` in the same module matches
`sffi/system.spl` by name, but that file is not in the P3a closure.

## Appendix: other-site census re-derived 2026-12-12 (read-only, origin/release/1.0.0 a55c0475d56)

Method: every `.spl` under `src/` (vendor excluded); single-line `use M.{a, b}`
and `use M.name` items (aliased `as` items skipped, they bind another name);
a hit is an imported name that is also a `pub fn` in another `.spl` of the
importing file's own directory, excluding the import's own target module.
The census script is kept outside git; rerun it on any base to refresh counts.

Totals: **283 hits (277 unique file+name), 177 under `src/lib`**. The earlier
quick count (204 / 131) used a narrower rule; this one also counts imports
whose target only re-exports or externs the name. By comparing the target's
`pub fn` text with the sibling's:

| class | hits | meaning |
|---|---|---|
| differs, `host_path_native` on one side only | 5 | sibling is a different implementation (wrong-callee risk) |
| differs, other | 48 | bodies/signatures differ |
| identical wrapper | 2 | same text, benign |
| target has no `pub fn` of that name | 215 | re-export or extern; sibling may or may not be the same function, needs per-site check |
| target not resolved by the script | 13 | unchecked |

Pre-`fab84a4e1bb` every one binds the sibling whenever it is in the build
registry. Top high-risk sites (importer <- displacing sibling, same directory):

1. `sffi/dynlib_exact_admission_v1.spl` `process_run` <- `sffi/system.spl` (host_path_native differs; the `file_exists`/`file_size` pair of this module is already aliased)
2. `app/io/mod.spl` `dir_walk`, `is_dir`, `dir_list` <- `app/io/dir_ops.spl` (host_path_native differs)
3. `nogc_sync_mut/io/local_authority_policy_v1.spl` `file_mode_bits` <- `io/file_ops.spl` (host_path_native differs)
4. `nogc_sync_mut/process_monitor.spl` `shell_output_trimmed` <- `io_runtime.spl`
5. `nogc_sync_mut/process_monitor.spl` `is_windows`, `is_linux`, `is_macos` <- `spec.spl` (platform predicates rebound to a spec-library sibling)
6. `nogc_sync_mut/io/process_ops.spl` `is_dir` <- `io/dir_ops.spl`
7. `nogc_sync_mut/io/process_ops.spl` `getpid` <- `io/sysinfo_ops.spl`
8. `nogc_sync_mut/io/file_ops.spl` `getpid` <- `io/sysinfo_ops.spl`
9. `nogc_sync_mut/db_atomic.spl` `getpid` <- `io_runtime.spl`
10. `nogc_sync_mut/log.spl` and `oauth2.spl` `env_get` <- `rt_prims.spl`
11. `nogc_sync_mut/sffi/process_memory.spl` `process_run_timeout` <- `sffi/system.spl`
12. `nogc_sync_mut/target_ext.spl` `host_os` <- `rt_path_prims.spl`
13. `common/text_ascii.spl` `text_to_bytes` <- `common/base_encoding.spl`
14. `app/io/mod.spl` `file_read_text` <- `app/io/minimal_runtime_ops.spl`; `volatile_read_*`/`volatile_write_*` <- `app/io/volatile_ops.spl`
15. `nogc_sync_mut/sosix/windows/containment_qualify_v1.spl` `sosix_fs_grant_contained_{read,write}_v1` <- `sosix/windows/contained_write_v1.spl`

Largest displacing siblings overall: `nogc_sync_mut/io_runtime.spl` (24 hits),
`compiler/80.driver/driver_entry_closure_core.spl` (14),
`gc_async_mut/gpu/browser_engine/..._foundation_values.spl` (14),
`common/wine_nt_api_kernel32.spl` (12). Compiler-side hits
(`src/compiler/80.driver` holds most of the 33 differing non-lib hits) matter for the bootstrap lane itself.

Limits: single-line `use` only; `export fn`, `extern fn`, constants and
multi-line imports are not scanned; "differs" is textual, not semantic.
Retirement stays as above: re-run after Stage 2 is rebuilt from a base
containing `fab84a4e1bb`, and confirm the original-form imports bind the
explicit owner.
