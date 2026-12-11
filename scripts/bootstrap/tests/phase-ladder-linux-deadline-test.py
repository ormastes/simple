#!/usr/bin/env python3
"""Exercise the Linux supervisor telemetry/guardrails (portable) and process sessions (Linux)."""

import importlib.util
import io
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time


supervisor = Path(__file__).resolve().parents[1] / "phase-ladder-linux-deadline.py"


def load_supervisor_module():
    spec = importlib.util.spec_from_file_location("phase_ladder_linux_deadline", supervisor)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


def write_meminfo(path, mem_avail_kib, mem_free_kib, swap_total_kib, swap_free_kib):
    path.write_text(
        f"MemTotal:       16777216 kB\n"
        f"MemFree:        {mem_free_kib} kB\n"
        f"MemAvailable:   {mem_avail_kib} kB\n"
        f"SwapTotal:      {swap_total_kib} kB\n"
        f"SwapFree:       {swap_free_kib} kB\n",
        encoding="utf-8",
    )


def write_fake_proc_tree(proc_root):
    # PID 100 -> child 101 -> child 102; total VmRSS = 1500000 + 300000 + 450000 = 2250000 KiB
    nodes = [
        (100, 1500000, [101]),
        (101, 300000, [102]),
        (102, 450000, []),
    ]
    for pid, rss_kib, children in nodes:
        pid_dir = proc_root / str(pid)
        task_dir = pid_dir / "task" / str(pid)
        task_dir.mkdir(parents=True, exist_ok=True)
        (pid_dir / "status").write_text(f"Name:\tsimple\nVmRSS:\t{rss_kib} kB\n", encoding="utf-8")
        (task_dir / "children").write_text(" ".join(str(c) for c in children), encoding="utf-8")


def parse_receipt(path):
    return dict(line.split("=", 1) for line in path.read_text(encoding="utf-8").splitlines() if line)


def test_normal_periodic_telemetry_sampling(mod):
    with tempfile.TemporaryDirectory(prefix="phase-ladder-telemetry-") as temp:
        work = Path(temp)
        meminfo = work / "meminfo"
        write_meminfo(meminfo, 8388608, 2097152, 55574528, 54525952)

        fake_proc = work / "proc"
        write_fake_proc_tree(fake_proc)
        assert mod.collect_tree_rss_kib([100], proc_root=fake_proc) == 2250000

        log_path = work / "nested" / "resource-samples.log"
        cfg = mod.load_resource_config(
            env={
                "PHASE_LADDER_SAMPLE_INTERVAL_S": "0.04",
                "PHASE_LADDER_RESOURCE_LOG": str(log_path),
                "PHASE_LADDER_MIN_DISK_MIB": "1536",
                "PHASE_LADDER_MIN_AVAIL_MEM_SWAP_MIB": "512",
            }
        )
        assert cfg.sample_interval_s == 0.04
        assert cfg.resource_log == log_path
        assert cfg.min_disk_mib == 1536
        assert cfg.min_avail_mem_swap_mib == 512

        stdout_buf = io.StringIO()
        disk_values = {".": 20480, "/fake/tmp": 18432}
        monitor = mod.ResourceMonitor(
            cfg,
            meminfo_path=meminfo,
            disk_free_fn=lambda p: disk_values[str(p)],
            tree_rss_fn=lambda _pids: mod.collect_tree_rss_kib([100], proc_root=fake_proc),
            cwd=".",
            tmpdir="/fake/tmp",
            stdout=stdout_buf,
        )

        status, exit_code, quiescent, reason = mod.run(
            time.monotonic() + 15,
            [sys.executable, "-c", "import time; time.sleep(0.22)"],
            resource_monitor=monitor,
            uptime_fn=time.monotonic,
            enable_subreaper=False,
            poll_interval_s=0.02,
            install_signal_handlers=False,
        )
        assert (status, exit_code, quiescent, reason) == ("complete", 0, True, None), (
            status,
            exit_code,
            quiescent,
            reason,
        )

        receipt = work / "receipt.env"
        mod.write_receipt(receipt, status, exit_code, quiescent, starvation_reason=reason)
        fields = parse_receipt(receipt)
        assert fields == {"status": "complete", "exit_status": "0", "quiescent": "1"}, fields

        lines = log_path.read_text(encoding="utf-8").splitlines()
        assert len(lines) >= 2, lines
        for line in lines:
            assert "MemAvailable=8192" in line, line
            assert "MemFree=2048" in line, line
            assert "SwapTotal=54272" in line, line
            assert "SwapFree=53248" in line, line
            assert "disk_free_mib=18432" in line, line
            assert "cwd_disk_free_mib=20480" in line, line
            assert "tmpdir_disk_free_mib=18432" in line, line
            assert "tree_rss_kib=2250000" in line, line
            assert "event=resource-starvation-guard" not in line, line

        out_text = stdout_buf.getvalue()
        assert "[phase-ladder-telemetry]" in out_text, out_text
        assert "MemAvailable=8192MiB" in out_text, out_text
        assert "SwapFree=53248/54272MiB" in out_text, out_text
        assert "disk_free_mib=18432" in out_text, out_text
        assert "tree_rss_kib=2250000" in out_text, out_text


def test_pre_starvation_disk_threshold_trigger(mod):
    with tempfile.TemporaryDirectory(prefix="phase-ladder-disk-guard-") as temp:
        work = Path(temp)
        meminfo = work / "meminfo"
        write_meminfo(meminfo, 8388608, 2097152, 8388608, 8388608)

        log_path = work / "resource-samples.log"
        cfg = mod.load_resource_config(
            env={
                "PHASE_LADDER_SAMPLE_INTERVAL_S": "0.02",
                "PHASE_LADDER_RESOURCE_LOG": str(log_path),
            }
        )
        stdout_buf = io.StringIO()
        monitor = mod.ResourceMonitor(
            cfg,
            meminfo_path=meminfo,
            disk_free_fn=lambda _p: 1024,
            tree_rss_fn=lambda _pids: 512000,
            cwd=".",
            tmpdir="",
            stdout=stdout_buf,
        )

        started = time.monotonic()
        status, exit_code, quiescent, reason = mod.run(
            time.monotonic() + 30,
            [sys.executable, "-c", "import time; time.sleep(30)"],
            resource_monitor=monitor,
            uptime_fn=time.monotonic,
            enable_subreaper=False,
            poll_interval_s=0.02,
            install_signal_handlers=False,
        )
        elapsed = time.monotonic() - started
        assert elapsed < 10.0, f"child was not terminated promptly: elapsed={elapsed:.2f}s"
        assert status == "resource-starvation-guard", status
        assert exit_code == 125, exit_code
        assert quiescent is True, quiescent
        assert reason == "disk_free_mib=1024<min_disk_mib=1536", reason

        receipt = work / "receipt.env"
        mod.write_receipt(receipt, status, exit_code, quiescent, starvation_reason=reason)
        fields = parse_receipt(receipt)
        assert fields == {
            "status": "resource-starvation-guard",
            "exit_status": "125",
            "quiescent": "1",
            "starvation_reason": "disk_free_mib=1024<min_disk_mib=1536",
        }, fields

        log_text = log_path.read_text(encoding="utf-8")
        assert "event=resource-starvation-guard" in log_text, log_text
        assert "starvation_reason=disk_free_mib=1024<min_disk_mib=1536" in log_text, log_text
        assert "[phase-ladder-telemetry] resource-starvation-guard" in stdout_buf.getvalue()


def test_pre_starvation_mem_swap_threshold_trigger(mod):
    with tempfile.TemporaryDirectory(prefix="phase-ladder-mem-guard-") as temp:
        work = Path(temp)
        meminfo = work / "meminfo"
        # MemAvailable=256 MiB + SwapFree=128 MiB => 384 MiB < 512 MiB default floor
        write_meminfo(meminfo, 262144, 65536, 1048576, 131072)

        log_path = work / "resource-samples.log"
        cfg = mod.load_resource_config(
            env={
                "PHASE_LADDER_SAMPLE_INTERVAL_S": "0.02",
                "PHASE_LADDER_RESOURCE_LOG": str(log_path),
            }
        )
        stdout_buf = io.StringIO()
        monitor = mod.ResourceMonitor(
            cfg,
            meminfo_path=meminfo,
            disk_free_fn=lambda _p: 20480,
            tree_rss_fn=lambda _pids: 2400000,
            cwd=".",
            tmpdir="",
            stdout=stdout_buf,
        )

        started = time.monotonic()
        status, exit_code, quiescent, reason = mod.run(
            time.monotonic() + 30,
            [sys.executable, "-c", "import time; time.sleep(30)"],
            resource_monitor=monitor,
            uptime_fn=time.monotonic,
            enable_subreaper=False,
            poll_interval_s=0.02,
            install_signal_handlers=False,
        )
        elapsed = time.monotonic() - started
        assert elapsed < 10.0, f"child was not terminated promptly: elapsed={elapsed:.2f}s"
        assert status == "resource-starvation-guard", status
        assert exit_code == 125, exit_code
        assert quiescent is True, quiescent
        assert reason == "avail_mem_swap_mib=384<min_avail_mem_swap_mib=512", reason

        receipt = work / "receipt.env"
        mod.write_receipt(receipt, status, exit_code, quiescent, starvation_reason=reason)
        fields = parse_receipt(receipt)
        assert fields["status"] == "resource-starvation-guard", fields
        assert fields["exit_status"] == "125", fields
        assert fields["quiescent"] == "1", fields
        assert fields["starvation_reason"] == "avail_mem_swap_mib=384<min_avail_mem_swap_mib=512", fields

        log_text = log_path.read_text(encoding="utf-8")
        assert "event=resource-starvation-guard" in log_text, log_text
        assert "starvation_reason=avail_mem_swap_mib=384<min_avail_mem_swap_mib=512" in log_text, log_text


def test_zero_thresholds_disable_pre_starvation_abort(mod):
    with tempfile.TemporaryDirectory(prefix="phase-ladder-disable-guard-") as temp:
        work = Path(temp)
        meminfo = work / "meminfo"
        # Critically low mem+swap (64 MiB) and disk (64 MiB), both disabled by threshold 0
        write_meminfo(meminfo, 32768, 16384, 65536, 32768)

        log_path = work / "resource-samples.log"
        cfg = mod.load_resource_config(
            env={
                "PHASE_LADDER_SAMPLE_INTERVAL_S": "0.03",
                "PHASE_LADDER_RESOURCE_LOG": str(log_path),
                "PHASE_LADDER_MIN_DISK_MIB": "0",
                "PHASE_LADDER_MIN_AVAIL_MEM_SWAP_MIB": "0",
            }
        )
        assert cfg.min_disk_mib == 0
        assert cfg.min_avail_mem_swap_mib == 0

        stdout_buf = io.StringIO()
        monitor = mod.ResourceMonitor(
            cfg,
            meminfo_path=meminfo,
            disk_free_fn=lambda _p: 64,
            tree_rss_fn=lambda _pids: 102400,
            cwd=".",
            tmpdir="",
            stdout=stdout_buf,
        )

        status, exit_code, quiescent, reason = mod.run(
            time.monotonic() + 15,
            [sys.executable, "-c", "import time; time.sleep(0.15)"],
            resource_monitor=monitor,
            uptime_fn=time.monotonic,
            enable_subreaper=False,
            poll_interval_s=0.02,
            install_signal_handlers=False,
        )
        assert (status, exit_code, quiescent, reason) == ("complete", 0, True, None), (
            status,
            exit_code,
            quiescent,
            reason,
        )
        log_text = log_path.read_text(encoding="utf-8")
        assert "MemAvailable=32" in log_text, log_text
        assert "disk_free_mib=64" in log_text, log_text
        assert "event=resource-starvation-guard" not in log_text, log_text


def test_portable_disk_free_mib(mod):
    with tempfile.TemporaryDirectory(prefix="phase-ladder-disk-real-") as temp:
        free_mib = mod.get_disk_free_mib(temp)
        assert isinstance(free_mib, int) and free_mib >= 0, free_mib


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


def run_linux_session_tests():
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


def main():
    mod = load_supervisor_module()
    unit_tests = [
        test_normal_periodic_telemetry_sampling,
        test_pre_starvation_disk_threshold_trigger,
        test_pre_starvation_mem_swap_threshold_trigger,
        test_zero_thresholds_disable_pre_starvation_abort,
        test_portable_disk_free_mib,
    ]
    for fn in unit_tests:
        fn(mod)
    print(f"PASS: {len(unit_tests)}/{len(unit_tests)} portable resource telemetry & pre-starvation guardrail tests")

    if sys.platform.startswith("linux"):
        run_linux_session_tests()
        print("PASS: Linux ladder deadline, exit propagation, interruption and detached worker cleanup")
    else:
        print(f"SKIP: Linux subreaper/setsid session integration tests (host platform={sys.platform})")


if __name__ == "__main__":
    main()
