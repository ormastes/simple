"""Measure one benchmark process and retain its merged output."""

import os
from pathlib import Path
import re
import subprocess
import sys
import time


def child_usage(pid):
    if os.name != "nt":
        import resource

        usage = resource.getrusage(resource.RUSAGE_CHILDREN)
        peak = usage.ru_maxrss
        if sys.platform == "darwin":
            peak = (peak + 1023) // 1024
        return peak, round(usage.ru_utime * 1_000_000), round(usage.ru_stime * 1_000_000), "waited_children"

    import ctypes
    from ctypes import wintypes

    class ProcessMemoryCounters(ctypes.Structure):
        _fields_ = [
            ("size", wintypes.DWORD),
            ("page_faults", wintypes.DWORD),
            ("peak_working_set", ctypes.c_size_t),
            ("working_set", ctypes.c_size_t),
            ("pool_and_pagefile_usage", ctypes.c_size_t * 6),
        ]

    open_process = ctypes.windll.kernel32.OpenProcess
    open_process.argtypes = (wintypes.DWORD, wintypes.BOOL, wintypes.DWORD)
    open_process.restype = wintypes.HANDLE
    close_handle = ctypes.windll.kernel32.CloseHandle
    close_handle.argtypes = (wintypes.HANDLE,)
    get_memory = ctypes.windll.psapi.GetProcessMemoryInfo
    get_memory.argtypes = (
        wintypes.HANDLE, ctypes.POINTER(ProcessMemoryCounters), wintypes.DWORD
    )
    get_times = ctypes.windll.kernel32.GetProcessTimes
    filetime_pointer = ctypes.POINTER(wintypes.FILETIME)
    get_times.argtypes = (wintypes.HANDLE, *(filetime_pointer,) * 4)
    get_times.restype = wintypes.BOOL
    query_process_memory = 0x0400 | 0x0010  # PROCESS_QUERY_INFORMATION | PROCESS_VM_READ
    handle = open_process(query_process_memory, False, pid)
    if not handle:
        return None, None, None, "unavailable"

    counters = ProcessMemoryCounters()
    counters.size = ctypes.sizeof(counters)
    try:
        peak = user_us = system_us = None
        if get_memory(handle, ctypes.byref(counters), counters.size):
            peak = (counters.peak_working_set + 1023) // 1024
        created, exited, kernel, user = (wintypes.FILETIME() for _ in range(4))
        if get_times(handle, ctypes.byref(created), ctypes.byref(exited),
                     ctypes.byref(kernel), ctypes.byref(user)):
            user_us = ((user.dwHighDateTime << 32) | user.dwLowDateTime) // 10
            system_us = ((kernel.dwHighDateTime << 32) | kernel.dwLowDateTime) // 10
        return peak, user_us, system_us, "process_only" if user_us is not None else "unavailable"
    finally:
        close_handle(handle)


def coordinator_coverage(log_path, pid, started_ms, ended_ms):
    pattern = re.compile(
        r"^\[build-trace\] \+\d+ms coordinator:span "
        r"phase=[a-z_]+ pid=(\d+) start_ms=(\d+) end_ms=(\d+)\s*$"
    )
    spans = []
    with open(log_path, encoding="utf-8", errors="replace") as log:
        for line in log:
            match = pattern.match(line)
            if match is None or int(match[1]) != pid:
                continue
            start, end = int(match[2]), int(match[3])
            if not started_ms <= start <= end <= ended_ms:
                return "unavailable", "unavailable"
            spans.append((start, end))
    if not spans:
        return "unavailable", "unavailable"

    covered = 0
    right = started_ms
    for start, end in sorted(spans):
        if end > right:
            covered += end - max(start, right)
            right = end
    return covered, ended_ms - started_ms - covered


def main(args):
    usage = "usage: profile_build_process.py [--usage-receipt PATH] LOG EXE [ARG ...]"
    receipt = None
    if args[:1] == ["--usage-receipt"]:
        if len(args) < 4:
            sys.exit(usage)
        receipt = Path(args[1])
        args = args[2:]
    if len(args) < 2:
        sys.exit(usage)
    peak_rss = user_us = system_us = pid = None
    cpu_scope = "unavailable"
    with open(args[0], "wb") as log:
        start = time.monotonic_ns()
        try:
            child = subprocess.Popen(args[1:], stdout=log, stderr=subprocess.STDOUT)
        except OSError as error:
            stop = time.monotonic_ns()
            log.write(f"Could not launch {args[1]}: {error}\n".encode())
            rc = 127
        else:
            with child:
                rc = child.wait()
                stop = time.monotonic_ns()
                pid = child.pid
                peak_rss, user_us, system_us, cpu_scope = child_usage(pid)

    wall_us = (stop - start) // 1000
    rss_value = peak_rss if peak_rss else "unavailable"
    if receipt is not None:
        start_ms, stop_ms = start // 1_000_000, stop // 1_000_000
        covered, outside = "unavailable", "unavailable"
        if pid is not None and os.environ.get("SIMPLE_BUILD_TRACE") == "1":
            covered, outside = coordinator_coverage(args[0], pid, start_ms, stop_ms)
        receipt.write_text(
            "schema: build-process-usage-v1\n"
            f"pid: {pid if pid is not None else 'unavailable'}\n"
            f"wall_us: {wall_us}\npeak_rss_kib: {rss_value}\nexit_status: {rc}\n"
            f"cpu_scope: {cpu_scope}\n"
            f"user_cpu_us: {user_us if user_us is not None else 'unavailable'}\n"
            f"system_cpu_us: {system_us if system_us is not None else 'unavailable'}\n"
            f"start_monotonic_ms: {start_ms}\nend_monotonic_ms: {stop_ms}\n"
            f"coordinator_union_ms: {covered}\noutside_coordinator_ms: {outside}\n",
            encoding="utf-8",
        )
    print(wall_us, rss_value, rc)


if __name__ == "__main__":
    main(sys.argv[1:])
