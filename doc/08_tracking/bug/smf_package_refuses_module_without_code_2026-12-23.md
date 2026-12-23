# SMF packaging refuses a multi-module program if one module has no code (types only)

- Status: open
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
