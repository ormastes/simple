# Bug: seed JIT records a package sibling's imports as imports of the package `__init__` (2026-12-01)

Status: FIXED 2026-12-01 in the seed source (branch
`work/seed-jit-gui-callers-20261201`). The fix needs a seed built from it.

## Symptom

The hosted compositor unit (`use os.compositor.host_compositor_entry`) fell
back to the interpreter at HIR lowering:

```
[jit-fallback] HIR lowering error: ambiguous call to `getpid`: 3 co-compiled definitions ...
```

With every lowering error turned into a log line (diagnostic build), the unit
had 38 ambiguous calls, all in `src/lib/{nogc_sync_mut,nogc_async_mut}/fs/path.spl`
plus one in `linux_machine_process_origin_v1.spl` and one in
`src/os/compositor/background_motion_provider.spl`: `file_exists`, `is_dir`,
`is_windows`, `is_absolute`, `shell`, `env_get`, `dir_create`, `file_write`,
`file_read_text`, `file_copy`, `getpid`. Fixing one name only moved the error to
the next one.

## Causes

1. `pipeline/module_loader.rs` `load_matching_package_siblings` splices a
   package sibling's items under the package `__init__.spl`. The sibling's own
   `use` statements were still `UseStmt` nodes there, so the `__init__`'s strip
   pass turned them into import-binding markers OWNED BY THE `__init__`.
   - The sibling (`fs/path.spl`) had no import bindings at all, so each
     colliding name it called was "neither defined nor imported".
   - Its `use std.io.{file_exists}` overwrote `fs/__init__.spl`'s own
     `export use std.nogc_async_mut.fs.flat.{file_exists}` edge, so
     `use std.fs.{file_exists}` (background_motion_provider) walked into
     `std.io` instead of `fs.flat`.
   - The `__init__` also inherited every sibling's glob imports.
   Fix: strip the sibling under its own path before splicing.
2. `package_bare_export_definers` treated any sibling with a glob re-export
   (`pub use m.*`) as a possible definer of EVERY name. `std.io`
   (`nogc_sync_mut/io/__init__.spl`) has three such siblings
   (`linux_installed_supervisor_abi_v1`, `retained_file`,
   `windows_stdin_command_abi_v1`), so its bare `export file_exists` (sole
   definer `file_ops.spl`) recorded no edge. Fix: such a sibling is a candidate
   when it defines the name itself (the same column-0 scan as any sibling)
   or one of its glob targets might define it; an unresolvable target keeps
   it a candidate for every name (fail-closed). (The first version checked
   only the glob targets, so a glob sibling's own definition was dropped and
   the JIT bound a second definer the interpreter did not run.)
3. `fs/path.spl` (both twins) called `shell`, `env_get`, `dir_create`,
   `file_write`, `file_read_text` and `file_copy` without importing them.
   Fixed in `src/lib` by importing them (`file_copy` from its owner
   `std.io_runtime`: `std.io` exports it but no `io/` sibling defines it).
4. `getpid` reached through a glob of an `extern fn`: see
   `extern_and_simple_fn_same_name_binding_2026-12-01.md`. Pinned in `src/lib`.

## Evidence

Resolved-symbol log over the hosted compositor unit, before vs after (1 and 2):
only additions, no changed binding (the new rows are the names above, plus two
aliased imports of `crypto_sffi.spl` / `retained_file.spl` that now resolve
under their own module).

- Rust: `hir::lower::tests::package_init_reexport_tests`
  (`package_sibling_imports_are_recorded_under_the_sibling`,
  `glob_reexporting_sibling_does_not_shadow_the_real_definer`,
  `glob_reexporting_sibling_that_may_define_the_name_stays_ambiguous`,
  `glob_reexporting_sibling_that_defines_the_name_itself_stays_ambiguous`,
  `glob_reexporting_sibling_that_defines_the_name_itself_is_the_definer`), red
  with the loader changes disabled.
- Spec: `test/01_unit/os/compositor/host_compositor_jit_entry_spec.spl`
  (JIT only): red on seed `db800f2d82523104` (interpreter fallback), green on the
  staged seed, pixels equal to the interpreter's.
