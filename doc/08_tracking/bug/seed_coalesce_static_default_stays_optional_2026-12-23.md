# Rust seed: `opt ?? Type.empty()` can stay optional and fails Stage 2

- **Status:** open (worked around at the one failing call site)
- **Severity:** P1. It stopped Stage 2 of `release/1.0.0` on macOS and Windows.
- **Found:** 2026-12-23, macOS arm64 at `505ac18c5c0`; Windows at `38b17c1fc9b`
  (`doc/08_tracking/evidence/win_bootstrap_2026-12-23_fixed/diagnosis_01_p2_stage2_option_arg.md`)

## Symptom

Stage 2 native-build: 1859 files compiled, 1 failed:

```
driver_aot_native_output.spl: error[E1003] E-OPTION-ARG: argument 2 of
`native_direct_dependency_facts_v1` expected `ModuleSurfacesByName`, found
`ModuleSurfacesByName?` without a presence guard
```

The argument was `val surfaces = ctx.module_surfaces ?? ModuleSurfacesByName.empty()`.
It cannot be absent. The same file compiled at `72d7cd48b12`.

## Cause (partly known)

`lower_coalesce` (`src/compiler_rust/compiler/src/hir/lower/expr/control.rs`)
removes the optional from a struct result only when the default has exactly the
inner type. So the likely cause is that the static call `ModuleSurfacesByName.empty()`
is typed as something else in this file. That was not confirmed by a trace, and
the change between `72d7cd48b12` and `38b17c1fc9b` that triggers it is not
identified. The Windows lane could not reproduce it in a single small file.

## Workaround

Declare the type: `val surfaces: ModuleSurfacesByName = ...`. With it, Stage 2
on macOS arm64 compiled 1860 files, 0 failed, and was admitted (`67a0e56aaf4`,
Stage 2 sha256 `f88f7753dd2e...`).

## Next step

Trace the type of the default in this file (`SIMPLE_DEBUG_COALESCE=1` prints only
the left operand), then add a multi-file case to
`src/compiler_rust/compiler/tests/optional_call_argument.rs`.
