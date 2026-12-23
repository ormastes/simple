# `native-build` skips a missing default source root, then fails on it

- **Date:** 2026-12-23
- **Status:** VERIFICATION PENDING
- **Severity:** P2
- **Component:** `src/app/io/_CliCompile/native_build_snapshot_roots.spl`, `src/app/io/_CliCompile/native_build_closure.spl`
- **Found in:** CI of ormastes/simple-browser, run 51134314474, and PR 23 there

Both defects concern a build without `--source` in a repository that is not the
compiler's own. Measured with rc.78 on linux-aarch64.

## 1. Missing `src/plugins`

    SCV-W-ADMISSION: default source root 'src/plugins' not present under <root>; skipped
    [first-compile-error] SOURCE_ROOT_MAPPING_MISSING: src/plugins

Admission drops the root with a warning
(`native_build_snapshot_drop_missing_default_roots_v1`). A later phase still
asks for it. Probable cause, not proven: the worker side derives the default
roots again without that filter.

## 2. A linked directory below a root is not listed

`src/compiler/` as a real directory that holds only links to directories gives

    SCV-E-ADMISSION: source-inventory-root-empty: requested --source root 'src/compiler' has no .spl/simple.sdn rows in the frozen snapshot

A root that is itself a link works. If this is intended, the message should say
that links below a root are not followed; now it suggests a stale inventory.

## Reproduce

In an empty git repository with `src/app/x.spl` and links `src/lib`,
`src/compiler` and `src/os` to a checkout of ormastes/simple:

    simple native-build .ci-probe/hello.spl -o /tmp/hello

This gives defect 1. With links inside `src/compiler/` it gives defect 2.

This short form is derived from the CI step and was not run as written. What was
run is that step, in a checkout of simple-browser: both messages above are from it.

## Workaround

Link the whole roots and add `src/plugins`, as simple-browser PR 23 does.

## Later step: refuse a missing `src/app` or `src/compiler` too

After the fix for defect 1 only a missing `src/lib` is refused; the other four
default roots give a warning that names the root. A compiler checkout that lost
`src/compiler` or `src/app` therefore still goes on. Being stricter now would
break split repositories that build their CI probe with the default roots:

- simple-erp, simple-payment, simple-restaurant: no `src/app`, no `src/compiler`
- simple-caret-suite, simple-ide: no `src/compiler`

Order: first give `native-build` explicit `--source` arguments in those five
workflows, as simple-os does; then shorten `OPTIONAL_DEFAULT_ROOTS` in
`native_build_snapshot_roots.spl` to `src/os` and `src/plugins`. The list was
read from the workflows on 2026-12-23; check it again before that step.

## Resolution (2026-12-23, source fix pending rebuilt Stage 2 verification)

1. Added `native_build_snapshot_filter_present_default_roots_v1(root, roots, emit_warning)`
   in `src/app/io/_CliCompile/native_build_snapshot_roots.spl` (with
   `native_build_snapshot_drop_missing_default_roots_v1` delegating to it with
   `emit_warning = true`), and applied it for default root lists
   (`source_dirs.len() == 0`) in both `native_build_closure_source_roots_v1` and
   `_nb_scv_freeze_v1` in `src/app/io/_CliCompile/native_build_closure.spl`.
   Explicit `--source` roots remain unfiltered.
2. Updated the `source-inventory-root-empty` diagnostic in
   `src/app/compiler_entrypoint/source_authority.spl` to note that symlinked
   directories below a root are not followed.
3. Added unit spec `test/01_unit/app/io/_CliCompile/native_build_missing_default_roots_spec.spl`
   (extended to cover non-`src/` entry `.ci-probe/hello.spl`, symlinked root
   directories, and real roots holding only symlinked subdirectories via
   `compiler_source_authority_uncovered_root_v1`).
   Verified on `linux_aarch64` (`native_build_missing_default_roots_spec.spl` 5/5,
   `closure_default_root_identity_spec.spl` 3/3,
   `native_build_positional_snapshot_spec.spl` 9/9). Status is
   `VERIFICATION PENDING` until rebuilt Stage 2 `simple native-build` is
   verified on a checkout lacking `src/plugins`.
