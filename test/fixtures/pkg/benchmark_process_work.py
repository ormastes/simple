"""Optional independent Windows child process work observation.

Only the benchmark's own directly spawned child is queried. No descendant,
system-wide, disk-only or package-internal stage counts are implied.
"""
import argparse
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time


def require_provider():
    if os.name != "nt" or sys.implementation.name != "cpython":
        raise RuntimeError("process-work observation requires Windows CPython")


def _query_windows_child(child):
    # Retain the Popen-owned handle even after completion. Opening by PID
    # after the exit would risk measuring a different process (PID reuse).
    import ctypes
    from ctypes import wintypes as w

    class MemoryCounters(ctypes.Structure):
        _fields_ = [("cb", w.DWORD), ("PageFaultCount", w.DWORD)] + [
            (name, ctypes.c_size_t) for name in (
                "PeakWorkingSetSize", "WorkingSetSize", "QuotaPeakPagedPoolUsage",
                "QuotaPagedPoolUsage", "QuotaPeakNonPagedPoolUsage",
                "QuotaNonPagedPoolUsage", "PagefileUsage", "PeakPagefileUsage")]

    class IoCounters(ctypes.Structure):
        _fields_ = [(name, ctypes.c_uint64) for name in (
            "ReadOperationCount", "WriteOperationCount", "OtherOperationCount",
            "ReadTransferCount", "WriteTransferCount", "OtherTransferCount")]

    handle = w.HANDLE(int(child._handle))
    kernel = ctypes.WinDLL("kernel32", use_last_error=True)
    psapi = ctypes.WinDLL("psapi", use_last_error=True)
    times = kernel.GetProcessTimes
    times.argtypes = [w.HANDLE] + [ctypes.POINTER(w.FILETIME)] * 4
    times.restype = w.BOOL
    create, exit_time, cpu_kernel, cpu_user = (w.FILETIME() for _ in range(4))
    if not times(handle, ctypes.byref(create), ctypes.byref(exit_time),
                 ctypes.byref(cpu_kernel), ctypes.byref(cpu_user)):
        raise ctypes.WinError(ctypes.get_last_error())
    memory_fn = psapi.GetProcessMemoryInfo
    memory_fn.argtypes = [w.HANDLE, ctypes.POINTER(MemoryCounters), w.DWORD]
    memory_fn.restype = w.BOOL
    memory = MemoryCounters()
    memory.cb = ctypes.sizeof(memory)
    if not memory_fn(handle, ctypes.byref(memory), memory.cb):
        raise ctypes.WinError(ctypes.get_last_error())
    if memory.PeakWorkingSetSize <= 0:
        raise RuntimeError("Windows process peak working set unavailable")
    io_fn = kernel.GetProcessIoCounters
    io_fn.argtypes = [w.HANDLE, ctypes.POINTER(IoCounters)]
    io_fn.restype = w.BOOL
    io = IoCounters()
    if not io_fn(handle, ctypes.byref(io)):
        raise ctypes.WinError(ctypes.get_last_error())

    def ns(filetime):
        return (filetime.dwHighDateTime << 32 | filetime.dwLowDateTime) * 100

    return {"cpu_kernel_ns": ns(cpu_kernel), "cpu_user_ns": ns(cpu_user),
            "peak_working_set_bytes": memory.PeakWorkingSetSize,
            "io_read_operations": io.ReadOperationCount,
            "io_write_operations": io.WriteOperationCount,
            "io_other_operations": io.OtherOperationCount,
            "io_read_transfer_bytes": io.ReadTransferCount,
            "io_write_transfer_bytes": io.WriteTransferCount,
            "io_other_transfer_bytes": io.OtherTransferCount}


def run_observed(command, *, cwd, env, timeout, started_ns=None):
    """Run one Windows child, preserving the original handle until queried.

    Captured-output completion is the wall-time boundary; querying the
    process lifetime counters takes place afterward.
    """
    require_provider()
    if started_ns is None:
        started_ns = time.perf_counter_ns()
    with subprocess.Popen(command, cwd=cwd, env=env, stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE, text=True) as child:
        try:
            stdout, stderr = child.communicate(timeout=timeout)
        except subprocess.TimeoutExpired:
            child.kill()
            child.communicate()
            raise
        elapsed_ns = time.perf_counter_ns() - started_ns
        work = _query_windows_child(child)
        return elapsed_ns, subprocess.CompletedProcess(
            command, child.returncode, stdout, stderr), work


def self_check():
    require_provider()
    n = 4 * 1024 * 1024
    with tempfile.TemporaryDirectory(prefix="pkg-process-work-") as directory:
        root = Path(directory)
        child_code = (
            "import pathlib,time; "
            "p=pathlib.Path('work.bin'); data=b'x'*" + str(n) + "; "
            "p.write_bytes(data); assert p.read_bytes()==data; "
            "start=time.process_time(); "
            "exec('while time.process_time()-start < 0.04: pass'); "
            "print('controlled-work')")
        elapsed, result, work = run_observed([sys.executable, "-c", child_code],
                                            cwd=root, env=os.environ, timeout=10)
        assert result.returncode == 0 and result.stdout.strip() == "controlled-work"
        assert result.stderr == "" and elapsed > 0
        assert (root / "work.bin").stat().st_size == n
        assert work["peak_working_set_bytes"] >= n
        assert work["cpu_kernel_ns"] + work["cpu_user_ns"] > 0
        assert work["io_read_operations"] > 0 and work["io_write_operations"] > 0
        assert work["io_read_transfer_bytes"] >= n and work["io_write_transfer_bytes"] >= n
        try:
            run_observed([sys.executable, "-c", "import time; time.sleep(30)"],
                         cwd=root, env=os.environ, timeout=0.1)
        except subprocess.TimeoutExpired:
            pass
        else:
            raise AssertionError("observed child ignored timeout")
    print("PASS controlled Windows process CPU, peak working set and I/O observations")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-check", action="store_true", required=True)
    parser.parse_args()
    self_check()
