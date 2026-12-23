# SMF packaging refuses a multi-module program if one module has no code (types only)

- Status: VERIFICATION PENDING
- Severity: P2
- Owner: `src/compiler/80.driver/driver_aot_smf_output.spl` (`smf_package_spooled_parts_v1`)

## Symptom

```
$ simple compile test/fixtures/repro/vpclean_ci/directory_alias_import.spl --format=smf -o out.smf
error: SMF part lib.common.types: extracted empty code section
```

Linux aarch64, Stage 2 built from `eefba6a212f`. Two modules are enough: a program that imports a module with only
a `struct` fails, and the same program passes if the imported module has a function.

`native-build` hits the same error when it writes the `.smf` copy to its cache. It logs `phase=smf_package
state=failure` without the reason, and the native program is still built.

## Cause

The packaging loop treats a part without code as an error. That is right for the whole file and for a module that has
functions, but a module with only types has no code. The recording step already refuses a module that has functions
and no object.

## Fix

Skip a part without code, and keep the error for the case that all parts together have no code. Add an example to
`smf_multipart_packaging_spec.spl`. Let `native-build` print the reason.

## Two-module program

These two files show the fault. They were not committed as a fixture. Put both in `test/fixtures/repro/vpclean_ci/`.

`zz_types.spl`:

```
pub struct ZzP:
    a: i64
```

`zz_types_main.spl`:

```
use test.fixtures.repro.vpclean_ci.zz_types.{ZzP}

fn main():
    val p = ZzP(a: 3)
    print("t {p.a}")
```

`simple compile test/fixtures/repro/vpclean_ci/zz_types_main.spl --format=smf -o out.smf` exits 1 on Stage 2 `12300caf1aed`:
`error: SMF part test.fixtures.repro.vpclean_ci.zz_types: extracted empty code section`.

## 2026-12-23: multi-module packaging skips empty code parts

`smf_package_spooled_parts_v1` in `src/compiler/80.driver/driver_aot_smf_output.spl` now skips valid ELF64 and Mach-O
multi-module `code_only` parts whose extracted code section is empty, and fails closed if all parts combined have no
code (`smf_object_packaging_error` stays strict for single-module callers). `src/compiler/80.driver/driver_aot_pipeline.spl`
now prints the failure reason when `native-build` skips the SMF cache copy. Covered by
`test/01_unit/compiler/driver/smf_multipart_packaging_spec.spl` (5/5 PASS; sibling `smf_macho_packaging_spec.spl` 6/6,
`smf_object_spool_spec.spl` 10/10). Rebuilt Stage-2 verification of `directory_alias_import.spl --format=smf` remains
pending before closure.
