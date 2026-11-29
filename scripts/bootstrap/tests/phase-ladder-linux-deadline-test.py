#!/usr/bin/env python3
"""Exercise the Linux supervisor with real process sessions and deadlines."""

import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time


supervisor = Path(__file__).resolve().parents[1] / "phase-ladder-linux-deadline.py"


def supervisor_command(work, remaining, command):
    deadline = int(time.clock_gettime(time.CLOCK_BOOTTIME)) + remaining
    return [sys.executable, str(supervisor), str(deadline), str(work / "build.env"), *command]


def checked_receipt(work, exit_code):
    receipt = work / "build.env"
    fields = dict(line.split("=", 1) for line in receipt.read_text().splitlines())
    assert fields["quiescent"] == "1", fields
    assert int(fields["exit_status"]) == exit_code, fields
    return exit_code, fields["status"]


def invoke(work, remaining, command):
    result = subprocess.run(
        supervisor_command(work, remaining, command),
        cwd=work,
        check=False,
        timeout=25,
    )
    return checked_receipt(work, result.returncode)


def check_worker_reaped(work):
    marker = work / "worker.pid"
    worker_pid = marker.read_text().strip()
    assert worker_pid.isdecimal(), worker_pid
    assert not os.path.exists(f"/proc/{worker_pid}"), "detached worker was not reaped"
    marker.unlink()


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
"""
    wait_for_worker = [sys.executable, "-c", launch_worker + "child.wait()\n"]
    assert invoke(work, 3, wait_for_worker) == (124, "timeout")
    check_worker_reaped(work)

    assert invoke(work, 20, [sys.executable, "-c", launch_worker]) == (125, "leftover-workers")
    check_worker_reaped(work)

    process = subprocess.Popen(supervisor_command(work, 25, wait_for_worker), cwd=work)
    try:
        marker = work / "worker.pid"
        ready_deadline = time.monotonic() + 10
        while not marker.exists() or not marker.read_text().strip():
            assert process.poll() is None and time.monotonic() < ready_deadline, "worker did not start"
            time.sleep(0.05)
        process.terminate()
        assert checked_receipt(work, process.wait(timeout=18)) == (143, "interrupted")
        check_worker_reaped(work)
    finally:
        if process.poll() is None:
            process.terminate()
            process.wait(timeout=18)

print("PASS: Linux ladder deadline, exit propagation, interruption and detached worker cleanup")
