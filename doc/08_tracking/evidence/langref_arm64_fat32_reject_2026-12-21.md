# ARM64 VirtIO FAT32 write-admission refusal, 2026-12-21

The stock workload exited 0 at 14:21:39 UTC on WSL2 `ubuntu-p2`,
kernel 6.18.58.1 and Linux x86-64. Source commit
`67516bae4e4c8aa66fe37677790e504cda200499` has tree
`7142baa0f40ae7490540873d841721629d5d15c3`. Ubuntu Clang 18.1.3 built the
`aarch64-none-elf` fixture with LLD 18.1.3 on the toolchain path. QEMU 8.2.2 booted it
on `virt` with Cortex-A57 and modern VirtIO block. dosfstools 4.2
and mtools 4.0.43 created the 64 MiB FAT32 disk and the probe file.

The guest called the production `arm64_preopen_fat32_sector` owner.
It emitted the positive errno for a negative return value only after
checking that the next allocatable file descriptor slot was unchanged. The host checked both
VirtIO device flags and the guest marker, then compared the entire
disk image with that case's pre-boot image. The read-only case also
used a dirty secondary FAT and checked that the device returned
`EROFS` despite the invalid FAT metadata.

| Case | Expected and observed errno | Read-only / flush | Post-run image SHA-256 |
| --- | --- | --- | --- |
| `dirty` | 22 (EINVAL) | 0 / 1 | `c583d181a5b0dca1ea673cb279f764d9cde6b4da0060387d72658bb5bb404766` |
| `hard-error` | 22 (EINVAL) | 0 / 1 | `cf17412704d3a386f64076664c91176a26726fc05e80a3990b20d3b4d5b7675d` |
| `alias` | 22 (EINVAL) | 0 / 1 | `04a4bfbff43946bc84ffb3e7f31a4e9091893e501605e6d32e7393dd24443b05` |
| `bpb` | 22 (EINVAL) | 0 / 1 | `44cf118c8722b247bc5d5c8c97d15a8b9931e269b49c0f430535f1bbca539a45` |
| `readonly` | 30 (EROFS) | 1 / 1 | `c583d181a5b0dca1ea673cb279f764d9cde6b4da0060387d72658bb5bb404766` |
| `no-flush` | 95 (EOPNOTSUPP) | 0 / 0 | `9f98e4dadd614fc222688bfa8a637efac3c64fec2e7289422f3d607062ec3659` |

GNU time measured 16.30 s elapsed and 912,764 KiB peak RSS across
the stock compile and six boots. The ELF header reported AArch64
and entry address `0x40000000`. This evidence covers the production
ARM64 C/CRT path against an emulated VirtIO device. Shipped Simple,
NVMe board firmware and hardware storage remain separate gates.

## Replay

Run from a Git checkout with the tested release commit, on Linux with
Clang, LLD, QEMU AArch64, dosfstools, mtools and GNU time installed.

```sh
set -eu
rev=67516bae4e4c8aa66fe37677790e504cda200499
run=$(mktemp -d /dev/shm/langref-arm64-fat32-reject.XXXXXX)
mkdir "$run/source" "$run/tmp" "$run/out"
git archive "$rev" -- examples/09_embedded/simple_os/arch/arm64 \
    examples/09_embedded/simple_os/arch/common \
    examples/09_embedded/simple_os/arch/shared/crypto_common.h \
    scripts/check/check-simpleos-arm64-fat32-reject.shs \
    test/fixtures/os/arm64_fat32_reject.c >"$run/source.tar"
tar -xf "$run/source.tar" -C "$run/source"
cd "$run/source"
PATH=/usr/lib/llvm-18/bin:/usr/sbin:/usr/bin:/bin LC_ALL=C \
    TMPDIR="$run/tmp" OUT_DIR="$run/out" CLANG=/usr/bin/clang-18 \
    QEMU_SYSTEM_AARCH64=/usr/bin/qemu-system-aarch64 \
    timeout -k 5 100 /usr/bin/time -v -o "$run/stock.time" \
    sh scripts/check/check-simpleos-arm64-fat32-reject.shs \
    >"$run/stock.log" 2>&1
```

## Recorded identifiers

The raw transcript, six serial logs, 64-input Git blob list, target
ELF and file hashes are retained under
`C:/dev/wt/langref-probes/arm64-fat32-reject-67516`. The stock command's
`expected.img` is reused between cases. The six rows above record the
post-run image hashes. The disk images were left in volatile WSL tmpfs.
The gate compared each image before starting the next case.

| Item | SHA-256 |
| --- | --- |
| `source.tar` | `a07deb2b113f7f55f3069f2ff6af5435d974c2deaeb20e7a340eb62c504ff245` |
| `cases/probe.elf` | `16b2f6d50ba1b044fed8d043c515f7b4a2a2272b5fe1de17efd8b7e673ab476a` |
| `stock.log` | `194c8e1531243230e3e75f4441df60d1ee45bba1da18ba43f4d3fc8111fb3387` |
| `stock.time` | `c31eca7afca22446aa5d92a8a6b115892b7c840d7f8918b33f37a2da6be54a1f` |
| `cases.sha256` | `5669088a74df5732e093bd5031b8e2becde13668fa06285ea41878e1a2737487` |
| `work-files.sha256` | `1b34ff90fca3639e413f4617403908ae8dc720ba2d6cca4dba520db32f30624e` |
| `/usr/bin/clang-18` | `8ef402d453d1ba4902e4ee0f0f847f6cfa01400c95aa43c24e97818b9c0e3f45` |
| `/usr/lib/llvm-18/bin/ld.lld` | `7ad9a0e8fe6d0e79b71172d731e33872c0274e49fceb7b516d774876d5a58ade` |
| `/usr/bin/qemu-system-aarch64` | `b511b60cc31479b71dfdd589e6c981ae37b20ef0e75adc5a57bb0d6737e9b30c` |
| `/usr/sbin/mkfs.vfat` | `46e35f0cfe7ad5e63080dee3ed9a7e775950b1aca27246478b894704fef0065c` |
| `/usr/bin/mcopy` | `4c8364b843223f44f008fa48f97ce48cce615799ac3d254069cff777d9110e0b` |
| `/usr/bin/python3` | `e50d468e8b0adfb05733f5b87b3cff34829c4a8c1aea50c865aa8bdfe4bb150f` |
| `/usr/bin/time` | `3b11dec50514a8473e9f6efa7a34d584d0657538c09988f61b72d38ad4991a10` |
