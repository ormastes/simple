#!/usr/bin/env python3
"""Measure Linux host time and QEMU RSS through the RV64 firmware probe."""

import argparse
import hashlib
import os
from pathlib import Path
import select
import statistics
import subprocess
import time

MARKER = b"[probe] SIMPLEOS-RV64-REALFW-BOOT-OK"


def measure(command):
    start = time.monotonic_ns()
    deadline = start + 10_000_000_000
    with subprocess.Popen(command, stdout=subprocess.PIPE) as guest:
        try:
            pending = b""
            while True:
                remaining = (deadline - time.monotonic_ns()) / 1e9
                if remaining <= 0 or not select.select([guest.stdout], [], [], remaining)[0]:
                    raise TimeoutError("RV64 probe timed out after 10 seconds")
                chunk = os.read(guest.stdout.fileno(), 4096)
                if not chunk:
                    raise RuntimeError("QEMU exited before RV64 probe completion")
                lines = (pending + chunk).split(b"\n")
                pending = lines.pop()
                if len(pending) > 128:
                    pending = b"!"
                if any(line.rstrip(b"\r") == MARKER for line in lines):
                    elapsed = (time.monotonic_ns() - start) / 1e6
                    status = Path(f"/proc/{guest.pid}/status").read_text()
                    for line in status.splitlines():
                        if line.startswith("VmHWM:"):
                            return elapsed, int(line.split()[1])
                    raise RuntimeError("Linux VmHWM unavailable")
        finally:
            guest.terminate()
            try:
                guest.wait(timeout=2)
            except subprocess.TimeoutExpired:
                guest.kill()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("firmware", type=Path)
    parser.add_argument("--qemu", default="qemu-system-riscv64")
    args = parser.parse_args()
    with args.firmware.open("rb") as firmware:
        digest = hashlib.file_digest(firmware, "sha256").hexdigest()
    command = [args.qemu, "-machine", "virt", "-cpu", "rv64", "-accel", "tcg",
               "-m", "256M", "-smp", "1", "-display", "none", "-serial", "stdio",
               "-monitor", "none", "-bios", str(args.firmware)]
    measure(command)
    samples = [measure(command) for _ in range(3)]
    print(f'firmware_sha256: "{digest}"')
    print("samples |elapsed_ms, peak_rss_kib|")
    for elapsed, rss in samples:
        print(f"    {elapsed:.3f}, {rss}")
    print(f"median_ms: {statistics.median(t for t, _ in samples):.3f}")
    print(f"max_rss_kib: {max(rss for _, rss in samples)}")


if __name__ == "__main__":
    main()
