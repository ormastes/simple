"""Measure one benchmark process and retain its merged output."""

import os
from pathlib import Path
import re
import subprocess
import sys
import time
import tempfile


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



COORDINATOR_SPAN = re.compile(
    r"^\[build-trace\] \+\d+ms coordinator:span "
    r"phase=([a-z_]+) pid=(\d+) start_ms=(\d+) end_ms=(\d+)\s*$"
)
CLOCK_HEADER = re.compile(r"^\[build-trace-clock\] pid=([1-9]\d*) origin_monotonic_ms=(\d+)$")
TRACE_MARKER = re.compile(r"^\[build-trace\] \+(\d+)ms ([\w:]+)(?: |$)")
WORKER_PHASES = (
    ("worker_setup", "worker:start", "driver:compile:start"),
    ("source_loading", "driver:compile:start", "driver:load_sources:done"),
    ("parsing", "driver:stage_parse:start", "driver:parse:done"),
    ("hir_lowering", "driver:stage_lower_hir:start", "driver:stage_lower_hir:done"),
    ("link_driver", "driver:link:start", "driver:link:done"),
    ("worker_completion", "driver:link:done", "worker:done"),
)


def interval_coverage(spans, started_ms, ended_ms):
    if not spans or any(not started_ms <= start <= end <= ended_ms for start, end in spans):
        return "unavailable", "unavailable"
    covered = 0
    right = started_ms
    for start, end in sorted(spans):
        if end > right:
            covered += end - max(start, right)
            right = end
    return covered, ended_ms - started_ms - covered


def coordinator_spans(log_path, pid):
    spans = set()
    with open(log_path, encoding="utf-8", errors="replace") as log:
        for line in log:
            match = COORDINATOR_SPAN.match(line)
            if match is not None and int(match[2]) == pid:
                spans.add((pid, match[1], int(match[3]), int(match[4])))
    return sorted(spans)


def read_worker_spans(trace_base, root_pid, started_ms, ended_ms):
    paths = sorted(trace_base.parent.glob(f"{trace_base.name}.*"))
    if not paths:
        return "unavailable", [], 0
    processes = set()
    spans = []
    workers = 0
    try:
        for path in paths:
            with path.open(encoding="utf-8") as trace:
                header = CLOCK_HEADER.fullmatch(trace.readline().rstrip("\r\n"))
                if header is None:
                    return "missing_clock_header", [], 0
                pid, origin = map(int, header.groups())
                if path.suffix != f".{pid}" or pid in processes:
                    return "invalid_clock_pid", [], 0
                if not started_ms <= origin <= ended_ms:
                    return "clock_outside_process_bounds", [], 0
                processes.add(pid)
                markers = {}
                for line in trace:
                    if line.startswith("[build-trace-clock]"):
                        return "duplicate_clock_header", [], 0
                    marker = TRACE_MARKER.match(line)
                    if marker is None:
                        continue
                    absolute = origin + int(marker[1])
                    if not started_ms <= origin <= absolute <= ended_ms:
                        return "clock_outside_process_bounds", [], 0
                    markers.setdefault(marker[2], []).append(absolute)
                if "worker:start" not in markers:
                    continue
                if pid == root_pid:
                    return "unexpected_root_worker", [], 0
                workers += 1
                if len(markers["worker:start"]) != 1:
                    return "invalid_worker_origin", [], 0
                worker_start = markers["worker:start"][0]
                completions = markers.get("worker:done", [])
                if len(completions) > 1 or (completions and completions[0] < worker_start):
                    return "invalid_worker_completion", [], 0
                worker_end = completions[0] if completions else ended_ms
                for phase, begin, finish in WORKER_PHASES:
                    starts, stops = markers.get(begin, []), markers.get(finish, [])
                    if (len(starts) == len(stops) == 1
                            and worker_start <= starts[0] <= stops[0] <= worker_end):
                        spans.append((pid, phase, starts[0], stops[0]))
    except (OSError, UnicodeError):
        return "unreadable", [], 0
    if root_pid not in processes:
        return "missing_root_clock", [], 0
    return "available", sorted(spans), workers


def main(args):
    usage = "usage: profile_build_process.py [--usage-receipt PATH [--phase-receipt PATH]] LOG EXE [ARG ...]"
    receipt = None
    phase_receipt = None
    if args[:1] == ["--usage-receipt"]:
        if len(args) < 4:
            sys.exit(usage)
        receipt = Path(args[1])
        args = args[2:]
    if args[:1] == ["--phase-receipt"]:
        if len(args) < 4 or receipt is None:
            sys.exit(usage)
        phase_receipt = Path(args[1])
        args = args[2:]
    if len(args) < 2:
        sys.exit(usage)
    peak_rss = user_us = system_us = pid = None
    cpu_scope = "unavailable"
    trace_directory = None
    trace_base = None
    launch_options = {}
    if phase_receipt is not None and os.environ.get("SIMPLE_BUILD_TRACE") == "1":
        trace_directory = Path(tempfile.mkdtemp(prefix="simple-build-trace-", dir=phase_receipt.parent))
        trace_base = trace_directory / "phases"
        launch_options["env"] = dict(os.environ, SIMPLE_BUILD_TRACE_FILE=str(trace_base))
    with open(args[0], "wb") as log:
        start = time.monotonic_ns()
        try:
            child = subprocess.Popen(args[1:], stdout=log, stderr=subprocess.STDOUT, **launch_options)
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
            parent = coordinator_spans(args[0], pid)
            covered, outside = interval_coverage([(start, end) for _, _, start, end in parent],
                                                 start_ms, stop_ms)
        else:
            parent = []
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
    if phase_receipt is not None:
        status, worker, worker_count = "unavailable", [], 0
        if trace_base is not None and pid is not None:
            status, worker, worker_count = read_worker_spans(trace_base, pid, start_ms, stop_ms)
        spans = parent + worker
        union, unattributed = "unavailable", "unavailable"
        if status == "available":
            # The parent relay can omit console lines that its tee retained.
            # Only use this file after checking the root's clock and PID.
            root_trace = trace_base.with_suffix(f".{pid}")
            try:
                retained_parent = coordinator_spans(root_trace, pid)
            except OSError:
                retained_parent = []
            spans = sorted(set(parent + retained_parent)) + worker
            union, unattributed = interval_coverage([(start, end) for _, _, start, end in spans],
                                                    start_ms, stop_ms)
        rows = ["schema: build-process-phase-coverage-v1",
                f"worker_trace_status: {status}", f"root_pid: {pid or 'unavailable'}",
                f"start_monotonic_ms: {start_ms}", f"end_monotonic_ms: {stop_ms}",
                f"worker_processes: {worker_count if status == 'available' else 'unavailable'}",
                f"raw_trace_directory: {trace_directory.name if trace_directory else 'unavailable'}",
                f"phase_union_ms: {union}", f"unattributed_ms: {unattributed}",
                "spans |pid, phase, start_monotonic_ms, end_monotonic_ms|"]
        rows.extend(f"    {process}, {phase}, {start}, {stop}"
                    for process, phase, start, stop in spans)
        phase_receipt.write_text("\n".join(rows) + "\n", encoding="utf-8")
    print(wall_us, rss_value, rc)


if __name__ == "__main__":
    main(sys.argv[1:])
