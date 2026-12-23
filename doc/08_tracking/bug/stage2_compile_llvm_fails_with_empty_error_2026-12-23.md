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
| the same, hello world, Stage 2 `c977f89e...` (source `92c632e24ed`, not admitted; not evidence: built by a faulty seed) | rc 1, empty error |
| hello world without `--format`, or with `--emit=object`, `--emit=llvm-ir` or `--opt-level=none` (`12300caf...`) | rc 1, empty error |
| `compile --backend=cranelift` (`12300caf...`), fixture and hello world | rc 0, output correct |
| `native-build --backend llvm` (`12300caf...`), fixture and hello world | rc 0, output correct |

## What is known

`compile --help` lists llvm and shows an example, so the route is meant to work. There are two faults: the compile fails,
and the reason is lost. `src/app/compile/native.spl` prints what `aot_native_file_with_backend` returns, and that text
is empty. The failing phase is not known.
