# SimpleOS QEMU foundation measurements

On 2026-12-20, the Linux AArch64 host ran QEMU 8.2.2 with a cached toolchain.
The observations below cover firmware startup and host device availability.
The [ordered guest acceptance plan](../../03_plan/sys_test/rv64_ssh_live_login_in_qemu.md)
still requires PID1, guest network traffic, session recovery and a presented frame.

## RV64 early boot

From the repository root on Linux with Python 3.11 or later, put the QEMU
wrapper on PATH and pass the OpenSBI payload built with the SimpleOS probe.

```sh
export PATH="$HOME/.cache/simple/storage/toolchains/qemu/bin:$PATH"
python3 scripts/bench/simpleos_rv64_early_boot.py build/opensbi-rel100-dec20/build/platform/generic/firmware/fw_payload.bin
```

The benchmark starts a fresh virt machine with one RV64 CPU, 256 MiB and
TCG per launch. It discards one warm-up and measures monotonic host time
from process creation through the complete serial line
`[probe] SIMPLEOS-RV64-REALFW-BOOT-OK`. It reads Linux VmHWM before
terminating each emulator. A missing marker fails the run within a
10-second observation window per launch. Output goes to stdout as SDN.

Firmware SHA-256 was `03e9d5b2f28a42da98a320df02b3de86f255f17dd12a4f7f4d49fb4d1bf876ff`.

| Launch | Elapsed ms | QEMU peak RSS KiB |
| --- | ---: | ---: |
| 1 | 59.613 | 45928 |
| 2 | 56.170 | 45928 |
| 3 | 62.975 | 45624 |

Median elapsed time was 59.613 ms. This small sample includes emulator startup
and ends before user services. TCG timing depends on the host.
[QEMU firmware selection](https://www.qemu.org/docs/master/system/target-riscv.html)
and [TCG timing](https://www.qemu.org/docs/master/devel/tcg-icount.html).

## User networking

Host forwarding worked on the cached x86_64, AArch64 and RV64 emulators.
A loopback host listener establishes forwarding availability only. Guest
acceptance requires correlated VirtIO TX/RX and a response from the intended
service. [QEMU user network forwarding](https://www.qemu.org/docs/master/system/invocation.html).

## Display

With QEMU_MODULE_DIR pointing to the cached QEMU module directory,
the host exposed virtio-gpu-pci for 2D. The cache lacked GL/EGL support.
Require guest scanout and CPU pixel parity independently. Keep accelerated
rendering unqualified until the corresponding backend runs and produces
a measured frame. [QEMU VirtIO GPU backends](https://www.qemu.org/docs/master/system/devices/virtio/virtio-gpu.html).
