#!/usr/bin/env python3
"""Own a hosted Linux ladder build until exit, its deadline or a stop request."""

import ctypes
import os
from pathlib import Path
import signal
import subprocess
import sys
import time


def uptime():
    # Match the boot clock used by the workflow's /proc/uptime timestamp.
    return time.clock_gettime(time.CLOCK_BOOTTIME)


def direct_children():
    return [int(pid) for pid in Path("/proc/thread-self/children").read_text().split()]


def signal_children(child_pids, sig):
    # Only this single-threaded supervisor reaps these direct children. An
    # exited child remains ours until waitpid, so its PID cannot be recycled.
    for child_pid in child_pids:
        try:
            os.kill(child_pid, sig)
        except ProcessLookupError:
            pass


def reap_children():
    while True:
        try:
            pid, _ = os.waitpid(-1, os.WNOHANG)
        except ChildProcessError:
            return True
        if pid == 0:
            return False


def stop_children():
    signal_children(direct_children(), signal.SIGTERM)
    grace_end = time.monotonic() + 5
    while time.monotonic() < grace_end:
        if reap_children():
            return True
        time.sleep(0.1)

    # As each parent dies, detached descendants are adopted here. Signal only
    # those owned children on each pass, then reap them before returning.
    kill_end = time.monotonic() + 10
    while time.monotonic() < kill_end:
        signal_children(direct_children(), signal.SIGKILL)
        if reap_children():
            return True
        time.sleep(0.1)
    return False


def run(deadline, command):
    libc = ctypes.CDLL(None, use_errno=True)
    pr_set_child_subreaper = 36
    if libc.prctl(pr_set_child_subreaper, 1, 0, 0, 0) != 0:
        raise OSError(ctypes.get_errno(), "cannot register Linux build subreaper")

    interrupted = 0

    def request_stop(signum, _frame):
        nonlocal interrupted
        interrupted = signum

    for signum in (signal.SIGINT, signal.SIGTERM, signal.SIGHUP):
        signal.signal(signum, request_stop)

    if uptime() >= deadline:
        return "timeout", 124, True

    child = subprocess.Popen(command)
    while not interrupted and uptime() < deadline:
        result = child.poll()
        if result is not None:
            exit_code = result if result >= 0 else 128 - result
            if reap_children():
                return "complete", exit_code, True
            return "leftover-workers", exit_code or 125, stop_children()
        time.sleep(0.1)

    if interrupted:
        return "interrupted", 128 + interrupted, stop_children()
    return "timeout", 124, stop_children()


def main():
    deadline, receipt, *command = sys.argv[1:]
    status, exit_code, quiescent = run(int(deadline), command)
    if not quiescent:
        exit_code = 125
    Path(receipt).write_text(f"status={status}\nexit_status={exit_code}\nquiescent={int(quiescent)}\n")
    print(f"phase-ladder: Linux build {status}, exit={exit_code}, quiescent={int(quiescent)}", flush=True)
    return exit_code


if __name__ == "__main__":
    sys.exit(main())
