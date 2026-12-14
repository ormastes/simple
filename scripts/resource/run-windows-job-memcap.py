#!/usr/bin/env python3
"""Run a Windows child command inside a Win32 Job Object hard commit cap.

Creates the child process suspended, assigns it to a Job Object configured with
JOB_OBJECT_LIMIT_PROCESS_MEMORY | JOB_OBJECT_LIMIT_JOB_MEMORY |
JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE (extended limit class 9), resumes execution,
and kills the entire job tree on timeout or parent exit.
"""

from __future__ import annotations

import argparse
import ctypes
from ctypes import wintypes
import os
import subprocess
import sys


CREATE_SUSPENDED = 0x00000004
JOB_OBJECT_EXTENDED_LIMIT_INFORMATION_CLASS = 9
JOB_OBJECT_LIMIT_PROCESS_MEMORY = 0x00000100
JOB_OBJECT_LIMIT_JOB_MEMORY = 0x00000200
JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE = 0x00002000
WAIT_OBJECT_0 = 0x00000000
WAIT_TIMEOUT = 0x00000102
INFINITE = 0xFFFFFFFF


class _IO_COUNTERS(ctypes.Structure):
    _fields_ = [
        ("ReadOperationCount", ctypes.c_uint64),
        ("WriteOperationCount", ctypes.c_uint64),
        ("OtherOperationCount", ctypes.c_uint64),
        ("ReadTransferCount", ctypes.c_uint64),
        ("WriteTransferCount", ctypes.c_uint64),
        ("OtherTransferCount", ctypes.c_uint64),
    ]


class _JOBOBJECT_BASIC_LIMIT_INFORMATION(ctypes.Structure):
    _fields_ = [
        ("PerProcessUserTimeLimit", ctypes.c_int64),
        ("PerJobUserTimeLimit", ctypes.c_int64),
        ("LimitFlags", wintypes.DWORD),
        ("MinimumWorkingSetSize", ctypes.c_size_t),
        ("MaximumWorkingSetSize", ctypes.c_size_t),
        ("ActiveProcessLimit", wintypes.DWORD),
        ("Affinity", ctypes.c_size_t),
        ("PriorityClass", wintypes.DWORD),
        ("SchedulingClass", wintypes.DWORD),
    ]


class _JOBOBJECT_EXTENDED_LIMIT_INFORMATION(ctypes.Structure):
    _fields_ = [
        ("BasicLimitInformation", _JOBOBJECT_BASIC_LIMIT_INFORMATION),
        ("IoInfo", _IO_COUNTERS),
        ("ProcessMemoryLimit", ctypes.c_size_t),
        ("JobMemoryLimit", ctypes.c_size_t),
        ("PeakProcessMemoryUsed", ctypes.c_size_t),
        ("PeakJobMemoryUsed", ctypes.c_size_t),
    ]


class _STARTUPINFOW(ctypes.Structure):
    _fields_ = [
        ("cb", wintypes.DWORD),
        ("lpReserved", wintypes.LPWSTR),
        ("lpDesktop", wintypes.LPWSTR),
        ("lpTitle", wintypes.LPWSTR),
        ("dwX", wintypes.DWORD),
        ("dwY", wintypes.DWORD),
        ("dwXSize", wintypes.DWORD),
        ("dwYSize", wintypes.DWORD),
        ("dwXCountChars", wintypes.DWORD),
        ("dwYCountChars", wintypes.DWORD),
        ("dwFillAttribute", wintypes.DWORD),
        ("dwFlags", wintypes.DWORD),
        ("wShowWindow", wintypes.WORD),
        ("cbReserved2", wintypes.WORD),
        ("lpReserved2", ctypes.POINTER(ctypes.c_byte)),
        ("hStdInput", wintypes.HANDLE),
        ("hStdOutput", wintypes.HANDLE),
        ("hStdError", wintypes.HANDLE),
    ]


class _PROCESS_INFORMATION(ctypes.Structure):
    _fields_ = [
        ("hProcess", wintypes.HANDLE),
        ("hThread", wintypes.HANDLE),
        ("dwProcessId", wintypes.DWORD),
        ("dwThreadId", wintypes.DWORD),
    ]


def _setup_kernel32():
    k32 = ctypes.WinDLL("kernel32", use_last_error=True)
    k32.CreateJobObjectW.argtypes = [ctypes.c_void_p, wintypes.LPCWSTR]
    k32.CreateJobObjectW.restype = wintypes.HANDLE
    k32.SetInformationJobObject.argtypes = [
        wintypes.HANDLE, ctypes.c_int, ctypes.c_void_p, wintypes.DWORD
    ]
    k32.SetInformationJobObject.restype = wintypes.BOOL
    k32.QueryInformationJobObject.argtypes = [
        wintypes.HANDLE, ctypes.c_int, ctypes.c_void_p, wintypes.DWORD, ctypes.POINTER(wintypes.DWORD)
    ]
    k32.QueryInformationJobObject.restype = wintypes.BOOL
    k32.CreateProcessW.argtypes = [
        wintypes.LPCWSTR, wintypes.LPWSTR, ctypes.c_void_p, ctypes.c_void_p,
        wintypes.BOOL, wintypes.DWORD, ctypes.c_void_p, wintypes.LPCWSTR,
        ctypes.POINTER(_STARTUPINFOW), ctypes.POINTER(_PROCESS_INFORMATION),
    ]
    k32.CreateProcessW.restype = wintypes.BOOL
    k32.AssignProcessToJobObject.argtypes = [wintypes.HANDLE, wintypes.HANDLE]
    k32.AssignProcessToJobObject.restype = wintypes.BOOL
    k32.ResumeThread.argtypes = [wintypes.HANDLE]
    k32.ResumeThread.restype = wintypes.DWORD
    k32.WaitForSingleObject.argtypes = [wintypes.HANDLE, wintypes.DWORD]
    k32.WaitForSingleObject.restype = wintypes.DWORD
    k32.GetExitCodeProcess.argtypes = [wintypes.HANDLE, ctypes.POINTER(wintypes.DWORD)]
    k32.GetExitCodeProcess.restype = wintypes.BOOL
    k32.TerminateJobObject.argtypes = [wintypes.HANDLE, wintypes.UINT]
    k32.TerminateJobObject.restype = wintypes.BOOL
    k32.CloseHandle.argtypes = [wintypes.HANDLE]
    k32.CloseHandle.restype = wintypes.BOOL
    return k32


def run_capped_windows(cmd: list[str], max_mem_mib: int, timeout_seconds: int) -> tuple[int, int, bool]:
    """Execute cmd inside a hard commit-capped Win32 Job Object.

    Returns (exit_code, peak_job_commit_bytes, timed_out).
    """
    if os.name != "nt":
        raise RuntimeError("run-windows-job-memcap.py requires Windows")
    if max_mem_mib < 16 or max_mem_mib > 262144:
        raise ValueError(f"max_mem_mib out of range [16, 262144]: {max_mem_mib}")

    k32 = _setup_kernel32()
    limit_bytes = max_mem_mib * 1024 * 1024

    job = k32.CreateJobObjectW(None, None)
    if not job:
        raise ctypes.WinError(ctypes.get_last_error())

    pi = _PROCESS_INFORMATION()
    try:
        info = _JOBOBJECT_EXTENDED_LIMIT_INFORMATION()
        info.BasicLimitInformation.LimitFlags = (
            JOB_OBJECT_LIMIT_PROCESS_MEMORY
            | JOB_OBJECT_LIMIT_JOB_MEMORY
            | JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE
        )
        info.ProcessMemoryLimit = limit_bytes
        info.JobMemoryLimit = limit_bytes
        ok = k32.SetInformationJobObject(
            job,
            JOB_OBJECT_EXTENDED_LIMIT_INFORMATION_CLASS,
            ctypes.byref(info),
            ctypes.sizeof(info),
        )
        if not ok:
            raise ctypes.WinError(ctypes.get_last_error())

        cmdline = subprocess.list2cmdline(cmd)
        si = _STARTUPINFOW()
        si.cb = ctypes.sizeof(si)
        ok = k32.CreateProcessW(
            None,
            ctypes.create_unicode_buffer(cmdline),
            None,
            None,
            True,
            CREATE_SUSPENDED,
            None,
            None,
            ctypes.byref(si),
            ctypes.byref(pi),
        )
        if not ok:
            raise ctypes.WinError(ctypes.get_last_error())

        try:
            if not k32.AssignProcessToJobObject(job, pi.hProcess):
                err = ctypes.get_last_error()
                k32.TerminateJobObject(job, 125)
                raise ctypes.WinError(err)

            if k32.ResumeThread(pi.hThread) == 0xFFFFFFFF:
                err = ctypes.get_last_error()
                k32.TerminateJobObject(job, 125)
                raise ctypes.WinError(err)
            k32.CloseHandle(pi.hThread)
            pi.hThread = None

            wait_ms = INFINITE if timeout_seconds <= 0 else int(timeout_seconds * 1000)
            wait_rc = k32.WaitForSingleObject(pi.hProcess, wait_ms)
            timed_out = False
            exit_code = 125
            if wait_rc == WAIT_TIMEOUT:
                timed_out = True
                k32.TerminateJobObject(job, 124)
                k32.WaitForSingleObject(pi.hProcess, 5000)
                exit_code = 124
            elif wait_rc == WAIT_OBJECT_0:
                raw_code = wintypes.DWORD(0)
                if k32.GetExitCodeProcess(pi.hProcess, ctypes.byref(raw_code)):
                    exit_code = int(raw_code.value)
            else:
                k32.TerminateJobObject(job, 125)

            peak_info = _JOBOBJECT_EXTENDED_LIMIT_INFORMATION()
            ret_len = wintypes.DWORD(0)
            peak_bytes = 0
            if k32.QueryInformationJobObject(
                job,
                JOB_OBJECT_EXTENDED_LIMIT_INFORMATION_CLASS,
                ctypes.byref(peak_info),
                ctypes.sizeof(peak_info),
                ctypes.byref(ret_len),
            ):
                peak_bytes = int(peak_info.PeakJobMemoryUsed)
            return exit_code, peak_bytes, timed_out
        finally:
            if pi.hThread:
                k32.CloseHandle(pi.hThread)
            if pi.hProcess:
                k32.CloseHandle(pi.hProcess)
    finally:
        k32.TerminateJobObject(job, 0)
        k32.CloseHandle(job)


def _selftest() -> int:
    rc, peak_bytes, timed_out = run_capped_windows(
        [sys.executable, "-c", "x = bytearray(2 * 1024 * 1024 * 1024); print(len(x))"],
        max_mem_mib=256,
        timeout_seconds=30,
    )
    peak_mib = peak_bytes / (1024 * 1024)
    if timed_out or rc == 0 or peak_mib > 320:
        print(
            f"[job-memcap selftest] FAIL: rc={rc} peak_mib={peak_mib:.2f} timed_out={timed_out}",
            file=sys.stderr,
        )
        return 1
    print(f"[job-memcap selftest] PASS: capped 2 GiB alloc (rc={rc}, peak={peak_mib:.2f} MiB)")
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Execute a command inside a hard Windows Job Object commit limit."
    )
    parser.add_argument("--max-mem-mib", type=int, default=12288)
    parser.add_argument("--timeout-seconds", type=int, default=300)
    parser.add_argument("--quiet-summary", action="store_true")
    parser.add_argument("--selftest", action="store_true")
    parser.add_argument("cmd", nargs=argparse.REMAINDER)
    args = parser.parse_args()

    if args.selftest:
        return _selftest()

    cmd = list(args.cmd)
    if cmd and cmd[0] == "--":
        cmd = cmd[1:]
    if not cmd:
        parser.error("command is required after --")

    rc, peak_bytes, timed_out = run_capped_windows(
        cmd, args.max_mem_mib, args.timeout_seconds
    )
    if not args.quiet_summary:
        peak_mib = peak_bytes / (1024 * 1024)
        print(
            f"[job-memcap] exit={rc} peak_commit_mib={peak_mib:.2f} limit_mib={args.max_mem_mib} timed_out={timed_out}",
            file=sys.stderr,
        )
    return rc


if __name__ == "__main__":
    raise SystemExit(main())
