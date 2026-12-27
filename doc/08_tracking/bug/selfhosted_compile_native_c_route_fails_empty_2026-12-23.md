# Stage 2 `compile --native` fails and prints an empty error

Status: verification_pending, P2. Found 2026-12-23 (linux_aarch64). Fixed in `a581d11f48` (`compile --native` routes in-process to LLVM; explicit `aot_c_file` failures emit non-empty actionable diagnostic suggesting `--backend=llvm` or `--backend=cranelift`); awaiting P4 Stage 2 replay on `test/fixtures/repro/bugclose_c1/plain_main.spl`.

`SIMPLE_LIB=src <Stage 2> compile test/fixtures/repro/bugclose_c1/plain_main.spl --native -o out` returns 1 with `C generation failed` and no reason.
Expected: rc 0, and the program prints `hi`.

`aot_c_file` starts `<child> compile <file> --backend=c`. A self-hosted compiler cannot serve that, as in
`stage2_compile_llvm_fails_with_empty_error_2026-12-23`. Compiling in process is not enough here: `--native --backend=c` returns
`PLUG-E-NOTFOUND`, because the C backend is not part of the host-only binary.

`--backend=cranelift` works.

Proposal, not implemented: `--native` without a backend uses the default of `native-build`. That is the backend that
`simple.sdn` sets, else `llvm` (`cli_native_build_resolve_mode_v1` in `src/app/io/_CliCompile/compile_targets.spl:1753`;
`default_backend_name` for `CompilerAot` is also `llvm`). It depends on the in-process LLVM route of
`stage2_compile_llvm_fails_with_empty_error_2026-12-23`.
