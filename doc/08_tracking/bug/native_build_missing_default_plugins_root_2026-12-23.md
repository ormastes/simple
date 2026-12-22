# `native-build` skips a missing default source root, then fails on it

- **Date:** 2026-12-23
- **Status:** OPEN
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
