#!/usr/bin/env python3
"""Exercise the Linux supervisor with real process sessions and deadlines."""

import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time


supervisor = Path(__file__).resolve().parents[1] / "phase-ladder-linux-deadline.py"


def invoke(work, remaining, command):
    receipt = work / "build.env"
    deadline = int(time.clock_gettime(time.CLOCK_BOOTTIME)) + remaining
    result = subprocess.run(
        [sys.executable, str(supervisor), str(deadline), str(receipt), *command],
        cwd=work,
        check=False,
        timeout=25,
    )
    fields = dict(line.split("=", 1) for line in receipt.read_text().splitlines())
    assert fields["quiescent"] == "1", fields
    assert int(fields["exit_status"]) == result.returncode, fields
    return result.returncode, fields["status"]


with tempfile.TemporaryDirectory(prefix="phase-ladder-deadline-") as temp:
    work = Path(temp)
    assert invoke(work, -1, ["sh", "-c", "touch unexpected"]) == (124, "timeout")
    assert not (work / "unexpected").exists()
    assert invoke(work, 10, ["setsid", "sh", "-c", "exit 7"]) == (7, "complete")

    launch_worker = """
import subprocess
child = subprocess.Popen(['sh', '-c', 'trap "" TERM; exec sleep 60'], start_new_session=True)
with open('worker.pid', 'w') as record:
    print(child.pid, file=record)
child.wait()
"""
    assert invoke(work, 3, [sys.executable, "-c", launch_worker]) == (124, "timeout")
    worker_pid = (work / "worker.pid").read_text().strip()
    assert not os.path.exists(f"/proc/{worker_pid}"), "detached worker was not reaped"

print("PASS: Linux ladder deadline, exit propagation and detached worker cleanup")
