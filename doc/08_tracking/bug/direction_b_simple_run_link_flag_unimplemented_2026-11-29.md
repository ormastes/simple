# `simple run --link` CLI flag is unimplemented (`direction_b_import_roundtrip_spec`)

- Status: open
- Severity: P2 (unimplemented CLI flag blocks 1/8 scenario in `direction_b_import_roundtrip_spec.spl`)
- Found: 2026-11-29 (Windows x86_64 GNU-PE SFFI verification sweep)
- Component: `test/02_integration/sffi/direction_b_import_roundtrip_spec.spl`, `src/app/cli/` (`simple run` CLI)

## Symptom

On Windows GNU-PE with PR `#12578` (`llvm-mingw` `clang++`, `SPL_EXPORT` `__declspec(dllexport)`, `.lib` import library emission) and `SIMPLE_RUNTIME_PATH` pointing at the GNU-PE runtime bundle, all Direction A, layout, and callback SFFI roundtrip specs pass:

- `test/02_integration/sffi/direction_a_c_roundtrip_spec.spl`: `7/7 PASS`
- `test/02_integration/sffi/direction_a_cpp_roundtrip_spec.spl`: `13/13 PASS`
- `test/02_integration/sffi/layout_verification_roundtrip_spec.spl`: `18/18 PASS`
- `test/02_integration/sffi/callback_roundtrip_spec.spl`: `18/18 PASS`

However, `test/02_integration/sffi/direction_b_import_roundtrip_spec.spl` scores **7/8 PASS, 1 FAIL**.

## Cause

The single failing scenario invokes `simple run <src> --link <shared-lib>`, expecting `simple run` to pre-link or load the specified shared library when executing the Simple source. The `--link` option on `simple run` is not implemented anywhere in `src/` or `src/compiler_rust/`.

## Next Steps

- Decide whether `simple run --link <shared-lib>` should be implemented on the CLI dispatch path (interpreter/JIT shared library preload + native-run link argument forwarding) or whether `direction_b_import_roundtrip_spec.spl` should invoke the supported SFFI load/build mechanism instead.
