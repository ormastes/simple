#!/usr/bin/env python3
"""Measure a process without timing a shell, tool discovery, or fixture preparation."""

import argparse
import math
import os
import signal
import statistics
import subprocess
import sys
import tempfile
import time

OBSERVER_POLL_SECONDS = 0.001


class ObserverUnavailable(RuntimeError):
    pass


def run_milestone_sample(command, stdin, expected_stdout, expected_stderr, expected_exit, timeout):
    """Observe exact output and direct-child exit independently, without reader threads."""
    if expected_stdout is None or expected_stderr is None:
        raise ValueError("milestone-expectations-required")
    expected = {"stdout": expected_stdout, "stderr": expected_stderr}
    seen = {name: 0 for name in expected}
    mismatch = {name: False for name in expected}
    first_byte = useful_output = complete = None
    # An inherited input file avoids blocking on a child that never reads stdin.
    # Input preparation is deliberately outside the observer timing interval.
    with tempfile.TemporaryFile() as input_file:
        input_file.write(stdin)
        input_file.seek(0)
        start = time.monotonic_ns()
        with subprocess.Popen(command, stdin=input_file, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                              start_new_session=os.name == "posix") as process:
            streams = {"stdout": process.stdout.fileno(), "stderr": process.stderr.fileno()}
            try:
                for fd in streams.values():
                    os.set_blocking(fd, False)
            except (AttributeError, NotImplementedError, OSError) as error:
                stop_child(process)
                raise ObserverUnavailable("nonblocking-pipe-unsupported") from error
            try:
                while streams or complete is None:
                    now = time.monotonic_ns()
                    if (now - start) / 1_000_000_000 >= timeout:
                        raise subprocess.TimeoutExpired(command, timeout)
                    if complete is None and process.poll() is not None:
                        complete = time.monotonic_ns() - start
                    progressed = False
                    for name, fd in list(streams.items()):
                        try:
                            chunk = os.read(fd, 65536)
                        except (BlockingIOError, InterruptedError):
                            continue
                        progressed = True
                        if not chunk:
                            del streams[name]
                            continue
                        observed = time.monotonic_ns() - start
                        if name == "stdout" and first_byte is None:
                            first_byte = observed
                        end = seen[name] + len(chunk)
                        if end > len(expected[name]) or expected[name][seen[name]:end] != chunk:
                            mismatch[name] = True
                        seen[name] = end
                        if (name == "stdout" and expected_stdout and useful_output is None
                                and end == len(expected_stdout) and not mismatch[name]):
                            useful_output = observed
                    if (streams or complete is None) and not progressed:
                        time.sleep(OBSERVER_POLL_SECONDS)
            except (OSError, subprocess.TimeoutExpired):
                stop_child(process)
                raise
            status = process.returncode
    if status != expected_exit:
        raise ValueError(f"exit:{status}")
    for name in expected:
        if mismatch[name] or seen[name] != len(expected[name]):
            raise ValueError(f"{name}-mismatch")
    if complete <= 0:
        raise ValueError("non-positive-clock-interval")
    # Bytes observed at/after observed direct exit might be buffered output, or
    # might have been written by a descendant sharing the pipe. Keep the raw
    # diagnostic timestamps but never admit them as attributable milestones.
    def admitted(value):
        if value is None:
            return None
        return "unavailable-after-exit" if value >= complete else value

    attributed_first = admitted(first_byte)
    attributed_useful = admitted(useful_output)
    attribution = "not-applicable" if not expected_stdout else "observed-before-exit"
    if attributed_first == "unavailable-after-exit" or attributed_useful == "unavailable-after-exit":
        attribution = "ambiguous-after-exit"
    return {
        "complete_ns": complete,
        "first_byte_ns": attributed_first,
        "useful_output_ns": attributed_useful,
        "observed_first_byte_ns": first_byte,
        "observed_useful_output_ns": useful_output,
        "output_attribution": attribution,
    }


def run_sample(command, stdin, expected_stdout, expected_stderr, expected_exit, timeout):
    # Resolve input bytes and command arguments before entering here.
    start = time.monotonic_ns()
    with subprocess.Popen(
        command, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
        start_new_session=os.name == "posix",
    ) as process:
        try:
            stdout, stderr = process.communicate(input=stdin, timeout=timeout)
        except subprocess.TimeoutExpired:
            stop_child(process)
            raise
        elapsed = time.monotonic_ns() - start
        status = process.returncode
    if status != expected_exit:
        raise ValueError(f"exit:{status}")
    if expected_stdout is not None and stdout != expected_stdout:
        raise ValueError("stdout-mismatch")
    if expected_stderr is not None and stderr != expected_stderr:
        raise ValueError("stderr-mismatch")
    if elapsed <= 0:
        raise ValueError("non-positive-clock-interval")
    return elapsed



def stop_child(process):
    # The direct child and its descendants are in an owned process group on
    # POSIX. Windows currently guarantees cleanup of the direct child only.
    try:
        if os.name == "posix":
            os.killpg(process.pid, signal.SIGKILL)
        else:
            process.kill()
    except ProcessLookupError:
        pass
    process.wait()


def gnu_time_rss(command, stdin, expected_stdout, expected_stderr, expected_exit, timeout):
    """Independent GNU time observation; never included in the timing interval."""
    if os.name != "posix" or not os.access("/usr/bin/time", os.X_OK):
        return "unavailable"
    # On POSIX, the collector and its descendant run in one owned group.
    # Temporary output files avoid a stalled drain after a timed-out child.
    with tempfile.TemporaryDirectory() as directory:
        path = os.path.join(directory, "peak")
        try:
            with tempfile.TemporaryFile() as input_file, tempfile.TemporaryFile() as stdout, tempfile.TemporaryFile() as stderr:
                input_file.write(stdin)
                input_file.seek(0)
                process = subprocess.Popen(
                    ["/usr/bin/time", "-q", "-f", "%M", "-o", path, "--", *command],
                    stdin=input_file, stdout=stdout, stderr=stderr, start_new_session=True,
                )
                try:
                    status = process.wait(timeout=timeout)
                except subprocess.TimeoutExpired:
                    stop_child(process)
                    return "unavailable"
                if status != expected_exit:
                    return "unavailable"
                stdout.seek(0)
                stderr.seek(0)
                if expected_stdout is not None and stdout.read() != expected_stdout:
                    return "unavailable"
                if expected_stderr is not None and stderr.read() != expected_stderr:
                    return "unavailable"
            with open(path, encoding="ascii") as stream:
                value = stream.read().strip()
        except (OSError, UnicodeError):
            return "unavailable"
    # A zero peak is not an available process memory observation.
    return value if value.isdecimal() and int(value) > 0 else "unavailable"


def empty_lifecycle_observation(collector):
    return {
        "memory_status": "unavailable",
        "memory_collector": collector,
        "peak_lifecycle_rss_kib": "unavailable",
        "peak_working_set_bytes": "unavailable",
        "peak_pagefile_usage_bytes": "unavailable",
    }


def windows_counter_observation(counters):
    """Keep the two Windows API counters distinct and reject invalid zero values."""
    result = empty_lifecycle_observation("windows-GetProcessMemoryInfo")
    if counters is None:
        return result
    workingset, pagefile = counters
    if workingset > 0:
        result["peak_working_set_bytes"] = workingset
    if pagefile > 0:
        result["peak_pagefile_usage_bytes"] = pagefile
    if workingset > 0 and pagefile > 0:
        result["memory_status"] = "valid"
    elif workingset > 0 or pagefile > 0:
        result["memory_status"] = "partial"
    return result


def windows_peak_counters(process):
    """Read actual lifecycle high-water counters using the retained child handle."""
    import ctypes
    from ctypes import wintypes

    class Counters(ctypes.Structure):
        _fields_ = [("cb", wintypes.DWORD), ("PageFaultCount", wintypes.DWORD)] + [
            (name, ctypes.c_size_t) for name in (
                "PeakWorkingSetSize", "WorkingSetSize", "QuotaPeakPagedPoolUsage",
                "QuotaPagedPoolUsage", "QuotaPeakNonPagedPoolUsage",
                "QuotaNonPagedPoolUsage", "PagefileUsage", "PeakPagefileUsage",
                "PrivateUsage",
            )
        ]

    try:
        query = ctypes.WinDLL("psapi", use_last_error=True).GetProcessMemoryInfo
        query.argtypes = [wintypes.HANDLE, ctypes.POINTER(Counters), wintypes.DWORD]
        query.restype = wintypes.BOOL
        counters = Counters()
        counters.cb = ctypes.sizeof(counters)
        if not query(int(process._handle), ctypes.byref(counters), counters.cb):
            return None
        return int(counters.PeakWorkingSetSize), int(counters.PeakPagefileUsage)
    except (OSError, AttributeError, TypeError, ValueError):
        return None


def windows_lifecycle_memory(command, stdin, expected_stdout, expected_stderr, expected_exit, timeout):
    """Separate direct child run; verify outputs before accepting any memory data."""
    result = empty_lifecycle_observation("windows-GetProcessMemoryInfo")
    try:
        # Windows communicate() drains pipes with reader threads. A descendant
        # inheriting an output handle can keep those threads blocked after the
        # timed-out direct child is killed. Separate files need no reader drain.
        with tempfile.TemporaryFile() as input_file, tempfile.TemporaryFile() as stdout, tempfile.TemporaryFile() as stderr:
            input_file.write(stdin)
            input_file.seek(0)
            with subprocess.Popen(command, stdin=input_file, stdout=stdout, stderr=stderr) as process:
                try:
                    status = process.wait(timeout=timeout)
                except subprocess.TimeoutExpired:
                    stop_child(process)
                    return result
                if status != expected_exit:
                    return result
                stdout.seek(0)
                stderr.seek(0)
                if expected_stdout is not None and stdout.read() != expected_stdout:
                    return result
                if expected_stderr is not None and stderr.read() != expected_stderr:
                    return result
                # Popen retains the process handle until cleanup. A post-exit API
                # failure is unavailable, not a zero peak or a synthetic observation.
                return windows_counter_observation(windows_peak_counters(process))
    except OSError:
        return result


def collect_lifecycle_memory(command, stdin, expected_stdout, expected_stderr, expected_exit, timeout):
    if os.name == "nt":
        return windows_lifecycle_memory(command, stdin, expected_stdout, expected_stderr, expected_exit, timeout)
    if sys.platform.startswith("linux"):
        result = empty_lifecycle_observation("gnu-time-child-lifecycle")
        rss = gnu_time_rss(command, stdin, expected_stdout, expected_stderr, expected_exit, timeout)
        if rss != "unavailable":
            result["memory_status"] = "valid"
            result["peak_lifecycle_rss_kib"] = rss
        return result
    return empty_lifecycle_observation("unsupported-host")


def run_write_error_check(command, stdin, expected_stderr, expected_exit, timeout):
    """Correctness-only run with an actual non-writable inherited stdout handle."""
    with tempfile.TemporaryDirectory() as directory:
        path = os.path.join(directory, "unwritable-stdout")
        with open(path, "wb"):
            pass
        with open(path, "rb") as stdout, tempfile.TemporaryFile() as input_file, tempfile.TemporaryFile() as stderr:
            input_file.write(stdin)
            input_file.seek(0)
            with subprocess.Popen(command, stdin=input_file, stdout=stdout, stderr=stderr,
                                  start_new_session=os.name == "posix") as process:
                try:
                    status = process.wait(timeout=timeout)
                except subprocess.TimeoutExpired:
                    stop_child(process)
                    raise
            if status != expected_exit:
                raise ValueError(f"exit:{status}")
            stderr.seek(0)
            if stderr.read() != expected_stderr:
                raise ValueError("stderr-mismatch")
            stdout.seek(0)
            if stdout.read(1):
                raise ValueError("stdout-write-unexpected")
    return status


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--runs", type=int, default=1)
    parser.add_argument("--timeout", type=float, default=30)
    parser.add_argument("--format", choices=("ms-ceil", "mean-ms", "samples", "lifecycle-samples", "milestone-samples", "write-error-check"), required=True)
    parser.add_argument("--stdin-hex", type=bytes.fromhex, default=b"")
    parser.add_argument("--stdout-hex", type=bytes.fromhex)
    parser.add_argument("--stderr-hex", type=bytes.fromhex)
    parser.add_argument("--exit-code", type=int, default=0)
    parser.add_argument("command", nargs=argparse.REMAINDER)
    args = parser.parse_args()
    command = args.command
    if command[:1] == ["--"]:
        command = command[1:]
    if args.runs < 1 or not math.isfinite(args.timeout) or args.timeout <= 0 or not command:
        parser.error("positive runs, timeout and a direct command are required")
    if args.format == "milestone-samples" and (args.stdout_hex is None or args.stderr_hex is None):
        parser.error("milestone-samples requires --stdout-hex and --stderr-hex")
    if args.format == "write-error-check" and (args.runs != 1 or args.exit_code == 0
                                                or args.stderr_hex is None or args.stdout_hex):
        parser.error("write-error-check requires one run, nonzero expected exit, exact stderr and no expected stdout bytes")
    try:
        if args.format == "write-error-check":
            status = run_write_error_check(command, args.stdin_hex, args.stderr_hex, args.exit_code, args.timeout)
            print(f"status=complete exit_code={status} stdout_target=unwritable")
            return 0
        sample_fn = run_milestone_sample if args.format == "milestone-samples" else run_sample
        samples = [
            sample_fn(command, args.stdin_hex, args.stdout_hex, args.stderr_hex, args.exit_code, args.timeout)
            for _ in range(args.runs)
        ]
    except ObserverUnavailable as error:
        print(f"status=unavailable reason={error}")
        return 2
    except FileNotFoundError:
        print("status=unavailable reason=executable-not-found")
        return 2
    except OSError:
        print("status=failed reason=launch-error")
        return 1
    except subprocess.TimeoutExpired:
        print("status=failed reason=timeout")
        return 1
    except ValueError as error:
        print(f"status=failed reason={error}")
        return 1

    if args.format == "milestone-samples":
        def seconds(value):
            if value is None:
                return "not-applicable"
            return value if isinstance(value, str) else f"{value / 1_000_000_000:.9f}"
        for number, sample in enumerate(samples, 1):
            print(f"sample={number} complete_s={seconds(sample['complete_ns'])} "
                  f"first_byte_s={seconds(sample['first_byte_ns'])} "
                  f"useful_output_s={seconds(sample['useful_output_ns'])} "
                  f"observed_first_byte_s={seconds(sample['observed_first_byte_ns'])} "
                  f"observed_useful_output_s={seconds(sample['observed_useful_output_ns'])} "
                  f"output_attribution={sample['output_attribution']} observer=nonblocking-pipe-poll "
                  f"observer_poll_us={int(OBSERVER_POLL_SECONDS * 1_000_000)}")
    elif args.format == "ms-ceil":
        for elapsed in samples:
            print((elapsed + 999_999) // 1_000_000)
    elif args.format == "mean-ms":
        print(f"{statistics.mean(samples) / 1_000_000:.3f}")
    elif args.format == "lifecycle-samples":
        for number, elapsed in enumerate(samples, 1):
            observed = collect_lifecycle_memory(command, args.stdin_hex, args.stdout_hex,
                                                args.stderr_hex, args.exit_code, args.timeout)
            fields = " ".join(f"{key}={value}" for key, value in observed.items())
            print(f"sample={number} elapsed_s={elapsed / 1_000_000_000:.9f} {fields}")
    else:
        # Keep the legacy field spelling for the normalized exporter. RSS is
        # collected in a separate run with GNU time and can be unavailable.
        for number, elapsed in enumerate(samples, 1):
            rss = gnu_time_rss(command, args.stdin_hex, args.stdout_hex, args.stderr_hex, args.exit_code, args.timeout)
            print(f"sample={number} elapsed_s={elapsed / 1_000_000_000:.9f} max_rss_kb={rss}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
