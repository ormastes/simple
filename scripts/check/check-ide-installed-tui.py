#!/usr/bin/env python3
"""Linux PH-09 TUI baseline. Pass the installed ide or simple_ide executable."""

import argparse
import hashlib
import os
from pathlib import Path
import pty
import re
import secrets
import select
import subprocess
import tempfile
import termios
import time


def exercise(binary, directory, expected_line, edit):
    profile = ["--profile", "studio"] if edit else []
    master, slave = pty.openpty()
    termios.tcsetwinsize(slave, (32, 132))
    try:
        proc = subprocess.Popen(
            [binary, "--tui", *profile, "note.md"],
            cwd=directory, stdin=slave, stdout=slave, stderr=slave,
            env=dict(os.environ, TERM="xterm-256color", HOME=str(directory)),
        )
    except Exception:
        os.close(master)
        raise
    finally:
        os.close(slave)

    def observe(marker, keys=b""):
        if keys:
            os.write(master, keys)
        deadline = time.monotonic() + 10
        data = b""
        while time.monotonic() < deadline:
            if not select.select([master], [], [], 0.25)[0]:
                continue
            try:
                block = os.read(master, 16384)
            except OSError:
                break
            if not block:
                break
            data = (data + block)[-65536:]
            if marker in re.sub(rb"\x1b\[[0-9;?]*[a-zA-Z]", b"", data):
                return
        raise RuntimeError(f"missing {marker!r}, terminal tail {data[-300:]!r}")

    try:
        observe(expected_line)
        if edit:
            observe(b"markdown-language inactive", b":ext markdown-language\r")
            observe(b"markdown: toggle bold", b":bold\r")
            observe(b"markdown-language active", b":ext markdown-language\r")
            observe(b"saved", b":w\r")
        else:
            observe(b"markdown-language active", b":ext markdown-language\r")
        os.write(master, b":q!\r")
        if proc.wait(timeout=5) != 0:
            raise RuntimeError(f"IDE exit {proc.returncode}")
    finally:
        os.close(master)
        if proc.poll() is None:
            proc.kill()
            proc.wait()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    binary = parser.parse_args().binary.resolve(strict=True)
    with binary.open("rb") as artifact:
        if artifact.read(4) != b"\x7fELF":
            parser.error("expected a native Linux IDE executable")
        artifact.seek(0)
        digest = hashlib.file_digest(artifact, "sha256").hexdigest()
    with tempfile.TemporaryDirectory(prefix="ide-tui-") as tmp:
        directory = Path(tmp)
        note = directory / "note.md"
        suffix = b" note " + secrets.token_hex(6).encode()
        initial = b"sample" + suffix
        edited = b"**sample**" + suffix
        note.write_bytes(initial + b"\n")
        exercise(binary, directory, initial, True)
        if note.read_bytes() != edited + b"\n":
            raise RuntimeError("saved bytes differ from expected Markdown edit")
        exercise(binary, directory, edited, False)
    print(f"PASS installed IDE TUI open, lazy bold, save and reopen {binary} sha256={digest}")


if __name__ == "__main__":
    main()
