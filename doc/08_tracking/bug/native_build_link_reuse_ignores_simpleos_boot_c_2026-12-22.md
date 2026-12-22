# native-build restores an old SimpleOS kernel after a boot C change

**Status:** open. Found 2026-12-22.

**Owner:** compiler driver, `src/compiler/80.driver/driver_build/` and
`src/app/cli/native_build_warm_receipt.spl`.

After an edit to `examples/09_embedded/simple_os/arch/arm64/boot/baremetal_stubs.c`
only, `native-build` exits 0 and writes the previous kernel. The edit is not in
the output, and nothing says so except a log line.

## Observed

The admitted Stage 2 compiler (sha256 `77ef6faed7fd5554...`) built an ARM64
guest. An array case was then added to `rt_native_eq` in the boot C file. Each
rebuild below still had the old function (checked with `llvm-objdump`):

1. A plain rebuild logged `[native-build-warm] exact final artifact restored`.
2. With `warm-artifact-v2` deleted, it logged `direct-cache-hit ... output restored`.
3. With `SIMPLE_DIRECT_FAST_PATH=0` as well, it logged `40 reused / 0 rebuilt / link=reused`.

Only deleting this output's entry under
`~/.cache/simple/v1/projects/*/file-worker-incremental/` produced a new link.
That cache is outside `--cache-dir`, so a fresh `--cache-dir` does not help.

## Cause

`src/compiler/70.backend/backend/simpleos_native_linkers.spl` compiles the boot C
during the link. The reuse checks compare Simple objects, arguments and hosted
runtime inputs, not those C files. The x86_64 and riscv64 lanes also compile boot
C during the link, so they are probably affected; they were not tested.

## Fix

Include the digest of each file that the SimpleOS linkers compile or read (boot
C, headers, assembly and the linker script) in all three reuse checks.
