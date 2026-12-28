# Stage 2 `compile --backend=llvm` fails and prints an empty error

Status: closed (fixed). Found 2026-12-23 (linux_aarch64); verified on admitted Stage 2 `rc.86` 2026-12-27 (linux_x86_64).

## Reproducer

`SIMPLE_LIB=src <Stage 2> compile test/fixtures/repro/vpclean_l3/stage2_struct_push.spl --format=native --backend=llvm -o out`

Expected: rc 0, and the program prints `a`.

## Observed

```
[ERROR] [compile] LLVM native compilation failed
[DEBUG] errors: []
[ERROR] [compile]
```

| Route | Result |
|---|---|
| `compile --backend=llvm`, Stage 2 `12300caf...` (source `eefba6a212f`), this fixture and hello world | rc 1, empty error |
| the same, hello world, Stage 2 `c977f89e...` (source `92c632e24ed`, not admitted; not evidence: built by a faulty seed) | rc 1, empty error |
| hello world without `--format`, or with `--emit=object`, `--emit=llvm-ir` or `--opt-level=none` (`12300caf...`) | rc 1, empty error |
| `compile --backend=cranelift` (`12300caf...`), fixture and hello world | rc 0, output correct |
| `native-build --backend llvm` (`12300caf...`), fixture and hello world | rc 0, output correct |

## Cause (2026-12-23)

`compile --help` lists llvm and shows an example, so the route is meant to work. There are two faults.

1. **The route starts another compiler.** `aot_native_file_with_backend`, as `driver_api.spl` exports it, runs
   `<child> compile <file> --backend=llvm --native ...` (`driver_public_compile_backends.spl`). A self-hosted compiler cannot serve this:

   | Stage 2 `12300caf...` | Child | Result |
   |---|---|---|
   | file named `stage2-w9`, no `bin/simple` in the directory | `bin/simple`, does not exist | empty error |
   | the same, an unsuffixed `ld.lld` first on PATH | the same | empty error |
   | the same file named `simple`, or `SIMPLE_BINARY` set to itself | itself | `compile delegation loop detected` |
   | `SIMPLE_BINARY` set to a script that prints a message and exits 7 | the script | that message |
   | `SIMPLE_BINARY` set to the Rust seed | the seed | `native backend 'llvm' is not available in this build` |

   The dispatcher (`src/app/io/_CliCompile/compile_opt_and_driver.spl`) has a route that compiles in process. The same
   Stage 2 takes it with two other forms, and both fail:

   | Form | Result |
   |---|---|
   | `--backend=llvm --layout-optimize` | rc 1, llc: `invalid redefinition of function '__simple_main'`; the module defines `main` twice |
   | `--backend=llvm-lib` | rc 1, `PLUG-E-NOTFOUND`: not in the installed backend composition |

   The second `main` came from `--layout-optimize` alone (`selfhosted_inprocess_llvm_compile_defines_main_twice_2026-12-23`). With `--mcdc-mode=static-off`, which adds no
   instrumentation, the same Stage 2 compiles in process and four programs build and print the right output.

   **Fixed in the source:** plain `--backend=llvm` takes the in-process route. Options that it
   cannot carry are refused: `--lto`, `--march`, `--target` without `--xray`, `--emit` except an executable, `--coverage-output`. `--release-optimized` prints that only `-O3` applies.
   Spec: `test/01_unit/app/compile/llvm_compile_in_process_spec.spl`. Open until a Stage 2 built from the change passes the reproducer.
2. **The reason was lost.** A child that cannot start, or is killed, may leave no output, or only an unrelated warning, and
   the exit code was not reported. In the source every failure of a delegated compile now names the child and its exit code,
   with its output if there is any. Spec: `test/01_unit/compiler/driver/compile_delegation_guard_spec.spl`.
   Not yet run on a Stage 2 built from the change.

Lane R1 saw the same empty error for its own programs with both Stage 2 files and `ld.lld` first on PATH.
