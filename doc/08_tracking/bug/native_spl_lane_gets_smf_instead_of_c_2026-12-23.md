# native.spl (Lane C) cannot build a program (2026-12-23)

**Status:** OPEN (P2)
**Host:** linux aarch64, seed `7822808ad2d7`.

1. **`aot_c_file` writes an SMF.** `src/compiler/80.driver/driver_api_codegen_backends.spl:24` calls `aot_options(path, output, "c")`,
   which does not set an output format. The driver returns `Success` and writes an SMF container (first bytes `SMF\0`).
   `native.spl` gives that file to clang: `source file is not valid UTF-8`.
2. **`native.spl` misreads its arguments.** `main` decides by `args[1].ends_with(".spl")` whether `args[1]` is the script. The seed
   passes `[script, source.spl, out]`, so the source is taken for the script and the output path is compiled. The user sees
   `C generation failed`, then `Cannot read "out"`.

Reproduce:

```
simple run src/app/compile/native.spl test/03_system/native/runtime_lane_value_representation.spl /abs/out --verbose            # fault 2
simple run src/app/compile/native.spl pad.spl test/03_system/native/runtime_lane_value_representation.spl /abs/out --verbose    # fault 1
```

Done when the first command builds the program and the program exits with 42.
Not known: whether the lane should be repaired or removed. No product script calls `native.spl` today.

This blocks `native_spl_lane_runtime_c_legacy_value_representation_divergence`.
