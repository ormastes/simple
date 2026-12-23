# Rust seed: `opt ?? Type.empty()` can stay optional and fails Stage 2

**Status:** CLOSED on 2026-12-24, checked with a seed built from 2d6841e1801. The call-site declaration stays until every
host builds with a repaired seed.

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

## Cause

In a large import closure the seed can register one declaration under two type
ids: the field annotation `ModuleSurfacesByName?` holds one, the return type of
`ModuleSurfacesByName.empty()` the other. `lower_coalesce`
(`src/compiler_rust/compiler/src/hir/lower/expr/control.rs`) removed the optional
only when the two ids were equal, so the result stayed optional. A single small
file registers the type once. Three small files are enough
(`test/fixtures/compiler/seed_coalesce_static_default/`): the struct has a `Dict` field, and the
importing file names the function that takes the struct before the struct itself.

## Repair

`TypeRegistry::same_declared_type` compares the declaration: same kind, same name
and same ordered member names. An optional fallback, or a type with another
name or other members, still keeps the wrapper.

Specs: `test/01_unit/bugs/seed_coalesce_static_default_spec.spl` and `seed_coalesce_declaration_prevention_spec.spl`.
Unit tests: `src/compiler_rust/compiler/src/hir/lower/tests/coalesce_same_declaration_tests.rs`.
A seed with the repair compiled the Stage 2 closure of `fc5e85e33e973` (before the
workaround landed) on Linux x86_64: 1831 files, 0 failed. The seed without it failed on that one file.

## Workaround

Declare the type: `val surfaces: ModuleSurfacesByName = ...`. With it, Stage 2
on macOS arm64 compiled 1860 files, 0 failed, and was admitted (`67a0e56aaf4`,
Stage 2 sha256 `f88f7753dd2e...`).

## Not fixed

The seed still registers the declaration twice. Other places that compare type ids
could be affected in the same way; they have not been surveyed.
The comparison ignores member types and generic bindings, so two same-named types
with the same member names are taken for one declaration.
