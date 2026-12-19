"""Exercise the legacy counter app over a Linux PTY.

Usage: python3 test/01_unit/scripts/legacy_counter_pty_test.py INTERPRETER [ARG ...]
"""

import os
from pathlib import Path
import select
import subprocess
import sys
import tempfile
import time
import unittest

if os.name != "posix":
    raise unittest.SkipTest("legacy counter PTY test requires a POSIX host (pty, termios)")

import pty
import termios


ROOT = Path(__file__).resolve().parents[3]
EXAMPLE = ROOT / "src/compiler_rust/lib/std/examples/ui_counter_app.spl"


def run_counter(command, burst=False):
    master, slave = pty.openpty()
    with tempfile.TemporaryFile() as stderr:
        try:
            original = termios.tcgetattr(slave)
            child = subprocess.Popen(
                [*command, str(EXAMPLE)],
                cwd=ROOT,
                env={**os.environ, "SIMPLE_LIB": "src"},
                stdin=slave,
                stdout=slave,
                stderr=stderr,
            )
            screen = bytearray()

            def await_screen(*labels, after=0):
                deadline = time.monotonic() + 12
                while not all(label in screen[after:] for label in labels):
                    remaining = deadline - time.monotonic()
                    if remaining <= 0:
                        raise AssertionError(f"Timed out waiting for {labels!r}")
                    if select.select([master], [], [], min(remaining, 0.1))[0]:
                        screen.extend(os.read(master, 65536))
                    elif child.poll() is not None:
                        raise AssertionError(f"App exited before displaying {labels!r}")

            try:
                await_screen(b"Current Count: 0", b"Step Size: 1")
                input_flags = termios.ICANON | termios.ECHO
                assert original[3] & input_flags == input_flags
                assert termios.tcgetattr(slave)[3] & input_flags == 0

                if burst:
                    # A batched step click, increment and lone Esc must be
                    # consumed as three events, with no lost trailing byte.
                    os.write(master, b"\x1b[<0;10;5M=\x1b")
                    await_screen(b"Current Count: 10", b"Counter app exited successfully")
                    assert child.wait(timeout=5) == 0
                    assert termios.tcgetattr(slave) == original
                    return

                after = len(screen)
                os.write(master, b"5")
                await_screen(b"Step Size: 5", after=after)
                after = len(screen)
                os.write(master, b"+")
                await_screen(b"Current Count: 5", after=after)

                after = len(screen)
                os.write(master, b"\x1b[<0;2;3M")
                await_screen(b"Current Count: 0", after=after)

                after = len(screen)
                os.write(master, b"q")
                await_screen(b"Counter app exited successfully", after=after)
                assert child.wait(timeout=5) == 0
                assert termios.tcgetattr(slave) == original
            except (AssertionError, OSError, subprocess.TimeoutExpired):
                stderr.seek(0)
                print(f"Captured stderr: {stderr.read()[-6000:]!r}", file=sys.stderr)
                print(f"Captured screen: {screen[-6000:]!r}", file=sys.stderr)
                raise
            finally:
                if child.poll() is None:
                    child.kill()
                    child.wait()
        finally:
            os.close(master)
            os.close(slave)


if __name__ == "__main__":
    if len(sys.argv) < 2:
        raise SystemExit(__doc__)
    run_counter(sys.argv[1:])
    run_counter(sys.argv[1:], burst=True)
    print("legacy counter PTY test passed")
