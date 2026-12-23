# Compiler bug checks, lane C1, second batch (2026-12-23)

Host: linux_aarch64. Compiler: the admitted Stage 2 S2A, sha256 `12300caf1aed9aeed21b232843595e7bdff750f95257bca5766b48df645b4eb7`,
source `eefba6a212f834f738da33261ca7a7b9d0d8344f`. Programs are in `test/fixtures/repro/bugclose_c1/`.

## Unimplemented extern (`native_build_fabricates_weak_stub_for_unimplemented_extern_2026-08-18`)

`native-build --backend llvm`:

| Entry | `SIMPLE_LINK_RECEIPT` | Output before | Result |
|---|---|---|---|
| `absent_extern.spl` | 1 | none | rc 1, names `lane_c1_absent_function`, no output file |
| `absent_extern.spl` | 1 | a working program | rc 1, program unchanged and still runs |
| `absent_extern.spl` | 0 | a working program | rc 1, program unchanged and still runs |
| `link_receipt_program.spl`, three times | 1 | none, own output, own output with a byte added | rc 0, right program each time, no receipt hit |

The unchanged program does not show the row-11 rollback: `native-build` links to a
temporary name, so a failed link does not touch the old program. The missing hit is
`native_build_link_receipt_never_hits_2026-12-23`.

## NVFS driver (`stage2_nvfs_posix_driver_dbfs_namespace_and_lambda_slot_mir_2026-12-17`)

`nvfs_posix_driver_probe.spl`: LLVM `native-build` rc 0 (113 modules), run rc 0, 13 of
13 lines equal to the seed's output. The full Stage 2 matrix and Stage 4 were not run.

## Empty error of `compile --backend=llvm` (`stage2_compile_llvm_fails_with_empty_error_2026-12-23`)

S2A on `test/fixtures/repro/vpclean_l3/stage2_struct_push.spl`: the table in the bug doc. A script in place of the
child compiler received `compile <file> --backend=llvm --native --opt-level=3 --release -o <out>`.
`compile_delegation_guard_spec` on the seed: 8/8; the new example fails on the source without the fix.

## Empty error of `native-build --emit-object` without a linker

A `--emit-object` build with only `ld.lld-23` on PATH failed with `emit-object relocatable link failed (ld.lld): ` and
no reason. This is a different defect from the one above. The error now names the linker, its exit code and
`SIMPLE_RELOCATABLE_LD`. `native_relocatable_link_spec` on the seed: both new examples pass. One older example,
`rejects unsupported COFF partial-link architectures`, fails with and without this change: it expects ARM64 COFF to be
refused, and the source now supports it. The new text was not run on a Stage 2.
