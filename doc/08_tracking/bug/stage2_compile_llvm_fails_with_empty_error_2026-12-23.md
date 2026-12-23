# Stage 2 `compile --backend=llvm` fails and prints an empty error

Status: open. Found 2026-12-23 (linux_aarch64).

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
| the same, hello world, Stage 2 `c977f89e...` (source `92c632e24ed`, not admitted) | rc 1, empty error |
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

   Still open. `driver_api_native_single.spl` has a function of the same name that compiles in process; whether the
   CLI can use it was not tried.
2. **The reason was lost.** A child that cannot start leaves no output, and the exit code was not reported. Fixed in
   source: the error now names the child and its exit code. Spec: `test/01_unit/compiler/driver/compile_delegation_guard_spec.spl`.
   Not yet run on a Stage 2 built from the fix.

Lane R1 saw the same empty error for its own programs with both Stage 2 files and `ld.lld` first on PATH.
