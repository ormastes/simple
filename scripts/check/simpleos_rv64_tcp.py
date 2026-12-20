"""Check a sustained TCP burst and fragmented requests on both MMIO transports."""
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


def check_burst(addr):
    payload = b"".join(f"{index:04d}:{secrets.token_hex(90)}\n".encode()
                       for index in range(64))
    if len(payload) <= 4096:
        raise RuntimeError("burst must exceed the guest receive ring")
    with socket.create_connection(addr, timeout=6) as client:
        client.sendall(payload)
        client.shutdown(socket.SHUT_WR)
        received = bytearray()
        try:
            while len(received) < len(payload):
                data = client.recv(len(payload) - len(received))
                if not data:
                    break
                received.extend(data)
        except TimeoutError as error:
            raise RuntimeError(f"burst timed out after {len(received)}/{len(payload)} bytes") from error
        if received != payload:
            offset = next((i for i, (a, b) in enumerate(zip(received, payload)) if a != b),
                          len(received))
            raise RuntimeError(f"incorrect burst at byte {offset}, received "
                               f"{len(received)}/{len(payload)} bytes")
        if client.recv(1):
            raise RuntimeError("guest sent excess burst data")
    return len(payload)


def wait_for_marker(vm, log, marker):
    deadline = time.monotonic() + 2
    while marker not in log.read_bytes():
        if vm.poll() is not None or time.monotonic() > deadline:
            raise RuntimeError(f"missing guest marker {marker!r}")
        time.sleep(.01)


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
            if b"TCP admission OK" not in log.read_bytes():
                raise RuntimeError("guest admission check missing")
            with socket.create_connection(addr, timeout=6) as first, \
                    socket.create_connection(addr, timeout=6) as second:
                peers = [(first, b"first\n"), (second, b"second\n")]
                for client, line in peers:
                    client.sendall(line)
                for client, line in reversed(peers):
                    with client.makefile("rb") as reader:
                        if reader.readline(256) != line or reader.read(1):
                            raise RuntimeError("incorrect peer response")
            print(f"PASS legacy={legacy}, accept queue and two concurrent peers")
            if "--admission-only" in sys.argv[2:]:
                return
            count = check_burst(addr)
            wait_for_marker(vm, log, b"TCP burst done")
            print(f"PASS legacy={legacy}, {count} ordered TCP bytes in one connection")
            if "--sustained-only" in sys.argv[2:]:
                return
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
                        if reply.read(len(data)) != data or reply.read(1):
                            raise RuntimeError("incorrect echo")
            wait_for_marker(vm, log, b"TCP done")
            print(f"PASS legacy={legacy}, 12 fragmented TCP echoes")
        finally:
            vm.kill()


with tempfile.TemporaryDirectory() as tmp:
    for mode in ("false", "true"):
        check(mode, Path(tmp) / mode)
