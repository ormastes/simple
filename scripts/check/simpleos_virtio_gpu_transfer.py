"""Exercise 2D transfer responses on QEMU's modern VirtIO-MMIO GPU with qtest."""

import os
import signal
import struct
import subprocess
import time


def command(vm, request):
    print(request, file=vm.stdin, flush=True)
    response = vm.stdout.readline().strip()
    if response != "OK" and not response.startswith("OK "):
        raise RuntimeError(f"{request} returned {response!r}")
    return response[3:]


def exercise(vm):
    def read32(address):
        return int(command(vm, f"readl {address:#x}"), 16)

    def register(offset, value):
        command(vm, f"writel {gpu + offset:#x} {value:#x}")

    def write(address, data):
        command(vm, f"write {address:#x} {len(data)} 0x{data.hex()}")

    gpu = next((base for base in range(0x0A000000, 0x0A004000, 0x200)
                if read32(base + 8) == 16), None)
    if gpu is None or read32(gpu + 4) != 2:
        raise RuntimeError("modern VirtIO-MMIO GPU missing")
    desc, avail, used, tx, rx = range(0x41000000, 0x41005000, 4096)
    register(0x70, 0)
    register(0x70, 1)
    register(0x70, 3)
    # Negotiate VERSION_1 only and configure the first control queue.
    for page in (1, 0):
        register(0x24, page)
        register(0x20, page)
    register(0x70, 11)
    register(0x30, 0)
    register(0x38, 8)
    register(0x80, desc)
    register(0x90, avail)
    register(0xA0, used)
    register(0x44, 1)
    register(0x70, 15)
    if read32(gpu + 0x70) != 15:
        raise RuntimeError("GPU did not accept driver features")

    def submit(index, opcode, payload, expected=0x1100):
        request = struct.pack("<6I", opcode, 0, 0, 0, 0, 0) + payload
        write(tx, request)
        write(rx, bytes(24))
        write(desc, struct.pack("<QIHHQIHH", tx, len(request), 1, 1, rx, 24, 2, 0))
        write(avail, struct.pack("<HH", 0, index) + bytes(index * 2))
        register(0x50, 0)
        for _ in range(1000):
            if read32(used) >> 16 == index:
                break
            time.sleep(0.001)
        else:
            raise TimeoutError(f"no completion for opcode {opcode:#x}")
        response = read32(rx)
        if response != expected:
            raise RuntimeError(f"opcode {opcode:#x} returned {response:#x}, expected {expected:#x}")
        print(f"opcode={opcode:#x} response={response:#x}")

    # Repeat the same transfer before and after creating a backed resource.
    transfer = struct.pack("<IIIIQII", 0, 0, 32, 32, 0, 42, 0)
    submit(1, 0x105, transfer, expected=0x1203)
    submit(2, 0x101, struct.pack("<IIII", 42, 1, 32, 32))
    submit(3, 0x106, struct.pack("<IIQII", 42, 1, 0x42000000, 4096, 0))
    submit(4, 0x105, transfer)
    submit(5, 0x104, struct.pack("<IIIIII", 0, 0, 32, 32, 42, 0))


def deadline(signum, frame):
    raise TimeoutError("qtest GPU probe exceeded 15 seconds")


if __name__ == "__main__":
    qemu = os.environ.get("QEMU_SYSTEM_AARCH64", "qemu-system-aarch64")
    args = [qemu, "-machine", "virt", "-m", "256M", "-S", "-display", "none",
            "-nodefaults", "-global", "virtio-mmio.force-legacy=false",
            "-device", "virtio-gpu-device", "-qtest", "stdio", "-qtest-log", os.devnull]
    signal.signal(signal.SIGALRM, deadline)
    with subprocess.Popen(args, stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True) as vm:
        signal.alarm(15)
        try:
            exercise(vm)
        finally:
            signal.alarm(0)
            vm.kill()
    print("PASS — QEMU distinguished invalid and backed 2D transfers")
