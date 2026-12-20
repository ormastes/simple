"""Check RV64 QEMU TCP streams, inbound loss and VirtIO queue wrap."""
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


def exchange(addr, connection, lines, deadline, log):
    payload = b"".join(f"{connection:02x}:{line:06d}:{(line*7919+connection):0170x}\n".encode()
                       for line in range(lines))
    sent = 0
    seen = 0
    with socket.create_connection(addr, timeout=4) as client:
        client.setblocking(False)
        while True:
            if b"soak failure" in log.read_bytes():
                raise RuntimeError(f"stream {connection} after {seen} bytes: {log.read_bytes()[-120:]!r}")
            left = deadline - time.monotonic()
            if left <= 0:
                raise TimeoutError(f"stream {connection} sent {sent}; echoed {seen}/{len(payload)}")
            readable, writable, _ = select.select(
                [client], [client] if sent < len(payload) else [], [], min(left, 0.5)
            )
            if writable:
                count = client.send(payload[sent:sent+32768])
                sent += count
            if readable:
                data = client.recv(65536)
                if not data:
                    if seen != len(payload) or sent != len(payload):
                        raise RuntimeError(f"early EOF stream {connection} echoed {seen}/{len(payload)}")
                    return seen
                if payload[seen:seen+len(data)] != data:
                    mismatch = next((i for i, (a, b) in enumerate(zip(
                        payload[seen:seen+len(data)], data)) if a != b), 0)
                    raise RuntimeError(f"stream {connection} ordering/content mismatch at {seen+mismatch}")
                seen += len(data)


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


def wait_for_marker(vm, log, marker, timeout=2):
    deadline = time.monotonic() + timeout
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
            if "--line-boundaries-only" in sys.argv[2:]:
                with socket.create_connection(addr, timeout=6) as client:
                    client.sendall(b"AA\rAA\nBBBB\r\nX\r\r\nCCCC\n\r")
                    wait_for_marker(vm, log, b"TCP invalid CR isolated", timeout=5)
                    wait_for_marker(vm, log, b"TCP partial CR timed out", timeout=10)
                    client.sendall(b"discard\nDDDD\r\n")
                    wait_for_marker(vm, log, b"TCP timeout recovered", timeout=5)
                print(f"PASS legacy={legacy}, invalid CR and partial timeout recovery")
                return
            if "--line-framing-only" in sys.argv[2:]:
                with socket.create_connection(addr, timeout=4) as client:
                    client.sendall(b"A" * 255 + b"\r\n" + b"D" * 256)
                    wait_for_marker(vm, log, b"TCP oversized rejected")
                    client.sendall(b"tail\nBBBB\nprefix\x00discard\nCCCC\n")
                    wait_for_marker(vm, log, b"TCP framing recovered")
                print(f"PASS legacy={legacy}, line capacity, delayed tail and embedded NUL")
                return
            if sys.argv[2:] in (["--soak-modern"], ["--soak-only"]):
                start = time.monotonic()
                total = sum(exchange(addr, stream, 32768 if not stream else 2048, start + 30, log)
                            for stream in range(17))
                wait_for_marker(vm, log, b"TCP soak done")
                print(f"PASS legacy={legacy}, 17 streams, {total} bytes each way in "
                      f"{time.monotonic() - start:.3f}s")
                return
            if "--tx-window-only" in sys.argv[2:]:
                expected = bytes(i & 255 for i in range(17000))
                for window in (17, 0):
                    with socket.create_connection(addr, timeout=12) as client:
                        with client.makefile("rb") as reply:
                            if reply.read(len(expected) + 1) != expected:
                                raise RuntimeError(f"wrong stream for initial window {window}")
                wait_for_marker(vm, log, b"TCP window done")
                print(f"PASS legacy={legacy}, TX pressure, small/zero windows and sequence wrap")
                return
            if "--tx-loss-only" in sys.argv[2:]:
                start = time.monotonic()
                for verdict in (b"TCP TX PSH recovered", b"TCP TX PSH timeout released",
                                b"TCP TX FIN recovered"):
                    data = secrets.token_bytes(64)
                    with socket.create_connection(addr, timeout=12) as client:
                        client.sendall(data.hex().encode() + b"\n")
                        if verdict == b"TCP TX PSH timeout released":
                            wait_for_marker(vm, log, verdict, timeout=12)
                            if select.select([client], [], [], 0)[0] and client.recv(1):
                                raise RuntimeError("unexpected data when every PSH was dropped")
                        else:
                            with client.makefile("rb") as reply:
                                if reply.read(len(data) + 1) != data:
                                    raise RuntimeError(f"incorrect echo or EOF for {verdict!r}")
                            wait_for_marker(vm, log, verdict)
                print(f"PASS legacy={legacy}, TX PSH and FIN recovery plus bounded loss "
                      f"timeout in {time.monotonic() - start:.3f}s")
                return
            if "--loss-only" in sys.argv[2:]:
                with socket.create_connection(addr, timeout=12) as client:
                    wait_for_marker(vm, log, b"TCP drop ready")
                    line = secrets.token_hex(32).encode()
                    start = time.monotonic()
                    client.sendall(line + b"\n")
                    wait_for_marker(vm, log, b"TCP RX dropped")
                    with client.makefile("rb") as reply:
                        if reply.read(65) != line:
                            raise RuntimeError("incorrect echo after RX loss")
                    wait_for_marker(vm, log, b"TCP RX recovered")
                    print(f"PASS legacy={legacy}, one RX loss recovered in "
                          f"{time.monotonic() - start:.3f}s")
                return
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
    modes = ("false",) if sys.argv[2:] == ["--soak-modern"] else ("false", "true")
    for mode in modes:
        check(mode, Path(tmp) / mode)
