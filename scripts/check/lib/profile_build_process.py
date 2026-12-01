"""Measure one benchmark process and retain its merged output."""

import os
import subprocess
import sys
import time


def child_peak_rss_kib(pid):
    if os.name != "nt":
        import resource

        peak = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
        return (peak + 1023) // 1024 if sys.platform == "darwin" else peak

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
    query_process_memory = 0x0400 | 0x0010  # PROCESS_QUERY_INFORMATION | PROCESS_VM_READ
    handle = open_process(query_process_memory, False, pid)
    if not handle:
        return None

    counters = ProcessMemoryCounters()
    counters.size = ctypes.sizeof(counters)
    try:
        if get_memory(handle, ctypes.byref(counters), counters.size):
            return (counters.peak_working_set + 1023) // 1024
        return None
    finally:
        close_handle(handle)


peak_rss = None
with open(sys.argv[1], "wb") as log:
    start = time.perf_counter_ns()
    try:
        child = subprocess.Popen(sys.argv[2:], stdout=log, stderr=subprocess.STDOUT)
    except OSError as error:
        stop = time.perf_counter_ns()
        log.write(f"Could not launch {sys.argv[2]}: {error}\n".encode())
        rc = 127
    else:
        with child:
            rc = child.wait()
            stop = time.perf_counter_ns()
            peak_rss = child_peak_rss_kib(child.pid)

print((stop - start) // 1000, peak_rss if peak_rss else "unavailable", rc)
