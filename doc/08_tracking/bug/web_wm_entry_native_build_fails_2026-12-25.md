# The web window manager entry program does not build natively

- **Status:** open (P2)
- **Found:** 2026-12-25 at `434c1cd960` plus the change of #20672

## What was run (Linux x86_64)

`src/app/ui/backend_entry_web.spl` starts from source. A native build does not get through:

1. The normal route refuses the Rust seed as its worker: `native-build worker binary is unavailable`. This host has no self-hosted
   compiler.
2. With the seed's own builder (`SIMPLE_NATIVE_BUILD_RUST=1`, cranelift) 795 files compile and 2 fail with `E-OPTION-ARG`:
   `src/lib/common/ui/patch_wire.spl` and `src/lib/common/ui/snapshot_wire.spl`.
3. With those two changed for the test only, the link stops at 272 missing runtime symbols, many of them `rt_cuda_*`.

Peak memory was about 3.3 GB.

Not known: whether a self-hosted compiler shows the same two errors, and whether they are faults of the files or of the seed's check
(`seed_option_arg_false_positive_on_optional_param_2026-12-15.md` describes a false report of this kind).

## To close

Build with a self-hosted compiler first. If the two errors remain, fix them. Then find why the program needs the CUDA symbols.
