"""Check repeated fragmented TCP requests through both VirtIO MMIO transports."""
import os
from pathlib import Path
import secrets
import select
import socket
import subprocess
import sys
import tempfile
import time

tools = Path.home() / ".cache/simple/storage/toolchains/qemu"
qemu = os.getenv("QEMU_RV64", tools / "bin/qemu-system-riscv64")
bios = os.getenv("OPENSBI", tools / "root/usr/lib/riscv64-linux-gnu/opensbi/generic/fw_jump.bin")


def check(legacy, log):
    with socket.socket() as sock:
        sock.bind(("127.0.0.1", 0))
        addr = sock.getsockname()
    with subprocess.Popen([
        qemu, "-M", "virt", "-cpu", "rv64", "-m", "512M", "-bios", bios,
        "-device", f"loader,file={sys.argv[1]}", "-display", "none",
        "-monitor", "none", "-serial", f"file:{log}", "-no-reboot",
        "-global", f"virtio-mmio.force-legacy={legacy}",
        "-netdev", f"user,id=n0,restrict=on,hostfwd=tcp:127.0.0.1:{addr[1]}-:2222",
        "-device", "virtio-net-device,netdev=n0",
    ]) as vm:
        try:
            deadline = time.monotonic() + 8
            while not log.exists() or b"TCP ready" not in log.read_bytes():
                if vm.poll() is not None or time.monotonic() > deadline:
                    raise RuntimeError(log.read_bytes()[-300:] if log.exists() else "boot failed")
                time.sleep(.05)
            expected = b"MMIO v1" if legacy == "true" else b"MMIO v2"
            if expected not in log.read_bytes():
                raise RuntimeError("wrong transport")
            for _ in range(12):
                data = secrets.token_hex(12).encode()
                with socket.create_connection(addr, timeout=4) as client:
                    client.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
                    client.sendall(data[:7])
                    if select.select([client], [], [], 0.05)[0]:
                        raise RuntimeError("guest replied before the request terminator")
                    client.sendall(data[7:] + b"\r")
                    if select.select([client], [], [], 0.02)[0]:
                        raise RuntimeError("guest replied before the final LF")
                    client.sendall(b"\n")
                    with client.makefile("rb") as reply:
                        if reply.read(len(data)) != data:
                            raise RuntimeError("incorrect echo")
            print(f"PASS legacy={legacy}, 12 fragmented TCP echoes")
        finally:
            vm.kill()


with tempfile.TemporaryDirectory() as tmp:
    for mode in ("false", "true"):
        check(mode, Path(tmp) / mode)
