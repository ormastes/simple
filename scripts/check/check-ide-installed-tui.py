#!/usr/bin/env python3
"""Linux PH-09 TUI baseline. Pass the installed ide or simple_ide executable."""

import argparse
import errno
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


def exercise(binary, directory, expected_line, edited_line=None):
    profile = ["--profile", "studio"] if edited_line is not None else []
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

    def read_output():
        try:
            return os.read(master, 16384)
        except OSError as error:
            if error.errno != errno.EIO:
                raise
            return b""

    def observe(*markers, keys=b""):
        if keys:
            os.write(master, keys)
        deadline = time.monotonic() + 10
        data = b""
        while time.monotonic() < deadline:
            if not select.select([master], [], [], 0.25)[0]:
                continue
            block = read_output()
            if not block:
                break
            data = (data + block)[-65536:]
            visible = re.sub(rb"\x1b\[[0-9;?]*[a-zA-Z]", b"", data)
            if all(marker in visible for marker in markers):
                return
        raise RuntimeError(f"missing {markers!r}, terminal tail {data[-300:]!r}")

    try:
        observe(expected_line)
        if edited_line is not None:
            observe(b"markdown-language inactive", keys=b":ext markdown-language\r")
            observe(edited_line, b"markdown: toggle bold", keys=b":bold\r")
            observe(b"markdown-language active", keys=b":ext markdown-language\r")
            observe(b"saved", keys=b":w\r")
        else:
            observe(b"markdown-language active", keys=b":ext markdown-language\r")
        os.write(master, b":q!\r")
        deadline = time.monotonic() + 5
        while proc.poll() is None and time.monotonic() < deadline:
            if select.select([master], [], [], 0.25)[0] and not read_output():
                break
        if proc.wait(timeout=max(0, deadline - time.monotonic())) != 0:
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
        exercise(binary, directory, initial, edited)
        if note.read_bytes() != edited + b"\n":
            raise RuntimeError("saved bytes differ from expected Markdown edit")
        exercise(binary, directory, edited)
    print(f"PASS installed IDE TUI open, lazy bold, save and reopen {binary} sha256={digest}")


if __name__ == "__main__":
    main()
