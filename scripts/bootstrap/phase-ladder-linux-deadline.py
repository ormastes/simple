#!/usr/bin/env python3
"""Own a hosted Linux ladder build until exit, its deadline or a stop request."""

import ctypes
from dataclasses import dataclass
from datetime import datetime, timezone
import os
from pathlib import Path
import shutil
import signal
import subprocess
import sys
import time


DEFAULT_SAMPLE_INTERVAL_S = 10.0
DEFAULT_RESOURCE_LOG = "build/ladder/resource-samples.log"
DEFAULT_MIN_DISK_MIB = 1536
DEFAULT_MIN_AVAIL_MEM_SWAP_MIB = 512


@dataclass(frozen=True)
class ResourceConfig:
    sample_interval_s: float = DEFAULT_SAMPLE_INTERVAL_S
    resource_log: Path = Path(DEFAULT_RESOURCE_LOG)
    min_disk_mib: int = DEFAULT_MIN_DISK_MIB
    min_avail_mem_swap_mib: int = DEFAULT_MIN_AVAIL_MEM_SWAP_MIB


def _parse_float_env(env, key, default):
    raw = env.get(key)
    if raw is None or not str(raw).strip():
        return default
    try:
        value = float(str(raw).strip())
    except ValueError:
        return default
    return value if value >= 0.0 else default


def _parse_int_env(env, key, default):
    raw = env.get(key)
    if raw is None or not str(raw).strip():
        return default
    try:
        value = int(str(raw).strip())
    except ValueError:
        return default
    return value if value >= 0 else default


def load_resource_config(env=None):
    source = os.environ if env is None else env
    raw_log = source.get("PHASE_LADDER_RESOURCE_LOG")
    log_path = Path(raw_log.strip()) if raw_log and raw_log.strip() else Path(DEFAULT_RESOURCE_LOG)
    return ResourceConfig(
        sample_interval_s=_parse_float_env(source, "PHASE_LADDER_SAMPLE_INTERVAL_S", DEFAULT_SAMPLE_INTERVAL_S),
        resource_log=log_path,
        min_disk_mib=_parse_int_env(source, "PHASE_LADDER_MIN_DISK_MIB", DEFAULT_MIN_DISK_MIB),
        min_avail_mem_swap_mib=_parse_int_env(
            source, "PHASE_LADDER_MIN_AVAIL_MEM_SWAP_MIB", DEFAULT_MIN_AVAIL_MEM_SWAP_MIB
        ),
    )


def parse_meminfo(path="/proc/meminfo"):
    """Parse Linux /proc/meminfo fields into MiB (plus raw KiB for headroom checks)."""
    try:
        text = Path(path).read_text(encoding="utf-8", errors="replace")
    except OSError:
        return None

    kib_values = {}
    wanted = ("MemAvailable", "MemFree", "SwapTotal", "SwapFree")
    for line in text.splitlines():
        if ":" not in line:
            continue
        key, rest = line.split(":", 1)
        if key not in wanted:
            continue
        parts = rest.split()
        if not parts:
            continue
        try:
            amount = int(parts[0])
        except ValueError:
            continue
        unit = parts[1].lower() if len(parts) > 1 else "kb"
        if unit == "b":
            amount = amount // 1024
        elif unit in ("mb", "mib"):
            amount = amount * 1024
        elif unit in ("gb", "gib"):
            amount = amount * 1024 * 1024
        kib_values[key] = amount

    if not kib_values:
        return None

    mem_avail_kib = kib_values.get("MemAvailable")
    mem_free_kib = kib_values.get("MemFree")
    swap_total_kib = kib_values.get("SwapTotal")
    swap_free_kib = kib_values.get("SwapFree")

    avail_mem_swap_kib = None
    if mem_avail_kib is not None:
        avail_mem_swap_kib = mem_avail_kib + (swap_free_kib or 0)

    return {
        "MemAvailable": None if mem_avail_kib is None else mem_avail_kib // 1024,
        "MemFree": None if mem_free_kib is None else mem_free_kib // 1024,
        "SwapTotal": None if swap_total_kib is None else swap_total_kib // 1024,
        "SwapFree": None if swap_free_kib is None else swap_free_kib // 1024,
        "avail_mem_swap_mib": None if avail_mem_swap_kib is None else avail_mem_swap_kib // 1024,
        "avail_mem_swap_kib": avail_mem_swap_kib,
    }


def get_disk_free_mib(path):
    """Return free disk space in MiB using os.statvfs on POSIX or shutil.disk_usage fallback."""
    try:
        if hasattr(os, "statvfs"):
            st = os.statvfs(path)
            free_bytes = st.f_bavail * st.f_frsize
        else:
            free_bytes = shutil.disk_usage(path).free
    except OSError:
        return None
    return free_bytes // (1024 * 1024)


def collect_disk_free_mib(cwd=".", tmpdir=None, disk_free_fn=None):
    reader = get_disk_free_mib if disk_free_fn is None else disk_free_fn
    cwd_free = reader(cwd)
    resolved_tmpdir = os.environ.get("TMPDIR") if tmpdir is None else tmpdir
    tmpdir_free = None
    if resolved_tmpdir:
        if disk_free_fn is not None or os.path.exists(resolved_tmpdir):
            tmpdir_free = reader(resolved_tmpdir)
    candidates = [v for v in (cwd_free, tmpdir_free) if v is not None]
    disk_free = min(candidates) if candidates else None
    return disk_free, cwd_free, tmpdir_free


def read_proc_vm_rss_kib(pid, proc_root="/proc"):
    """Read VmRSS in KiB from /proc/<pid>/status."""
    status_path = Path(proc_root) / str(pid) / "status"
    try:
        text = status_path.read_text(encoding="utf-8", errors="replace")
    except OSError:
        return 0
    for line in text.splitlines():
        if line.startswith("VmRSS:"):
            parts = line.split()
            if len(parts) >= 2:
                try:
                    return int(parts[1])
                except ValueError:
                    return 0
    return 0


def collect_descendant_pids(root_pids, proc_root="/proc"):
    """Collect root_pids and all descendant PIDs via /proc/<pid>/task/*/children."""
    proc_base = Path(proc_root)
    visited = set()
    queue = []
    for pid in root_pids:
        try:
            pid_int = int(pid)
        except (TypeError, ValueError):
            continue
        if pid_int > 0 and pid_int not in visited:
            visited.add(pid_int)
            queue.append(pid_int)

    while queue:
        pid = queue.pop(0)
        pid_dir = proc_base / str(pid)
        child_files = []
        task_dir = pid_dir / "task"
        try:
            for tid_entry in task_dir.iterdir():
                child_files.append(tid_entry / "children")
        except OSError:
            pass
        direct_children_file = pid_dir / "children"
        if direct_children_file.is_file():
            child_files.append(direct_children_file)

        for child_file in child_files:
            try:
                raw = child_file.read_text(encoding="utf-8", errors="replace")
            except OSError:
                continue
            for token in raw.split():
                try:
                    child_pid = int(token)
                except ValueError:
                    continue
                if child_pid > 0 and child_pid not in visited:
                    visited.add(child_pid)
                    queue.append(child_pid)
    return visited


def collect_tree_rss_kib(root_pids, proc_root="/proc"):
    """Sum VmRSS (KiB) across root_pids and all descendant PIDs."""
    pids = collect_descendant_pids(root_pids, proc_root=proc_root)
    return sum(read_proc_vm_rss_kib(pid, proc_root=proc_root) for pid in pids)


def _fmt_val(value):
    return "na" if value is None else str(value)


def _default_utc_now():
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


class ResourceMonitor:
    """Periodic host/process-tree resource sampler and pre-starvation guardrail."""

    def __init__(
        self,
        config,
        *,
        meminfo_path=None,
        proc_root="/proc",
        disk_free_fn=None,
        tree_rss_fn=None,
        cwd=".",
        tmpdir=None,
        clock_fn=time.monotonic,
        now_utc_fn=_default_utc_now,
        stdout=None,
    ):
        self.config = config
        self.meminfo_path = (
            os.environ.get("PHASE_LADDER_MEMINFO_PATH", "/proc/meminfo")
            if meminfo_path is None
            else meminfo_path
        )
        self.proc_root = proc_root
        self.disk_free_fn = disk_free_fn
        self.tree_rss_fn = tree_rss_fn
        self.cwd = cwd
        self.tmpdir = tmpdir
        self.clock_fn = clock_fn
        self.now_utc_fn = now_utc_fn
        self.stdout = sys.stdout if stdout is None else stdout
        self._next_sample_at = self.clock_fn()

    def collect_snapshot(self, root_pids):
        mem = parse_meminfo(self.meminfo_path) or {}
        disk_free_mib, cwd_disk_free_mib, tmpdir_disk_free_mib = collect_disk_free_mib(
            cwd=self.cwd,
            tmpdir=self.tmpdir,
            disk_free_fn=self.disk_free_fn,
        )
        if self.tree_rss_fn is not None:
            tree_rss_kib = int(self.tree_rss_fn(root_pids))
        else:
            tree_rss_kib = collect_tree_rss_kib(root_pids, proc_root=self.proc_root)

        return {
            "ts": self.now_utc_fn(),
            "MemAvailable": mem.get("MemAvailable"),
            "MemFree": mem.get("MemFree"),
            "SwapTotal": mem.get("SwapTotal"),
            "SwapFree": mem.get("SwapFree"),
            "avail_mem_swap_mib": mem.get("avail_mem_swap_mib"),
            "avail_mem_swap_kib": mem.get("avail_mem_swap_kib"),
            "disk_free_mib": disk_free_mib,
            "cwd_disk_free_mib": cwd_disk_free_mib,
            "tmpdir_disk_free_mib": tmpdir_disk_free_mib,
            "tree_rss_kib": tree_rss_kib,
        }

    def format_log_line(self, snapshot, *, event=None, starvation_reason=None):
        parts = [f"ts={snapshot['ts']}"]
        if event:
            parts.append(f"event={event}")
        if starvation_reason:
            parts.append(f"starvation_reason={starvation_reason}")
        parts.extend(
            [
                f"MemAvailable={_fmt_val(snapshot['MemAvailable'])}",
                f"MemFree={_fmt_val(snapshot['MemFree'])}",
                f"SwapTotal={_fmt_val(snapshot['SwapTotal'])}",
                f"SwapFree={_fmt_val(snapshot['SwapFree'])}",
                f"avail_mem_swap_mib={_fmt_val(snapshot['avail_mem_swap_mib'])}",
                f"disk_free_mib={_fmt_val(snapshot['disk_free_mib'])}",
                f"cwd_disk_free_mib={_fmt_val(snapshot['cwd_disk_free_mib'])}",
                f"tmpdir_disk_free_mib={_fmt_val(snapshot['tmpdir_disk_free_mib'])}",
                f"tree_rss_kib={_fmt_val(snapshot['tree_rss_kib'])}",
            ]
        )
        return " ".join(parts)

    def _append_log_line(self, line):
        try:
            self.config.resource_log.parent.mkdir(parents=True, exist_ok=True)
            with self.config.resource_log.open("a", encoding="utf-8") as handle:
                handle.write(line + "\n")
                handle.flush()
        except OSError:
            pass

    def _emit_stdout(self, message):
        try:
            print(message, file=self.stdout, flush=True)
        except OSError:
            pass

    def check_starvation(self, snapshot):
        reasons = []
        min_disk = self.config.min_disk_mib
        disk_free = snapshot.get("disk_free_mib")
        if min_disk > 0 and disk_free is not None and disk_free < min_disk:
            reasons.append(f"disk_free_mib={disk_free}<min_disk_mib={min_disk}")

        min_mem_swap = self.config.min_avail_mem_swap_mib
        avail_kib = snapshot.get("avail_mem_swap_kib")
        avail_mib = snapshot.get("avail_mem_swap_mib")
        if min_mem_swap > 0 and avail_kib is not None and avail_kib < min_mem_swap * 1024:
            reasons.append(f"avail_mem_swap_mib={avail_mib}<min_avail_mem_swap_mib={min_mem_swap}")

        return ";".join(reasons) if reasons else None

    def sample(self, root_pids):
        snapshot = self.collect_snapshot(root_pids)
        self._append_log_line(self.format_log_line(snapshot))
        self._emit_stdout(
            "[phase-ladder-telemetry] "
            f"ts={snapshot['ts']} "
            f"MemAvailable={_fmt_val(snapshot['MemAvailable'])}MiB "
            f"MemFree={_fmt_val(snapshot['MemFree'])}MiB "
            f"SwapFree={_fmt_val(snapshot['SwapFree'])}/{_fmt_val(snapshot['SwapTotal'])}MiB "
            f"disk_free_mib={_fmt_val(snapshot['disk_free_mib'])} "
            f"tree_rss_kib={_fmt_val(snapshot['tree_rss_kib'])}"
        )
        return snapshot

    def record_starvation(self, snapshot, reason):
        self._append_log_line(
            self.format_log_line(snapshot, event="resource-starvation-guard", starvation_reason=reason)
        )
        self._emit_stdout(
            "[phase-ladder-telemetry] resource-starvation-guard "
            f"reason={reason} "
            f"MemAvailable={_fmt_val(snapshot['MemAvailable'])}MiB "
            f"SwapFree={_fmt_val(snapshot['SwapFree'])}MiB "
            f"disk_free_mib={_fmt_val(snapshot['disk_free_mib'])} "
            f"tree_rss_kib={_fmt_val(snapshot['tree_rss_kib'])}"
        )

    def maybe_sample(self, root_pids):
        if self.config.sample_interval_s <= 0:
            return None, None
        now = self.clock_fn()
        if now < self._next_sample_at:
            return None, None
        self._next_sample_at = now + self.config.sample_interval_s
        snapshot = self.sample(root_pids)
        return snapshot, self.check_starvation(snapshot)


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


def _stop_single_process(child):
    """Portable fallback used by non-Linux unit tests."""
    if child.poll() is not None:
        return True
    try:
        child.terminate()
    except OSError:
        pass
    try:
        child.wait(timeout=5)
        return True
    except subprocess.TimeoutExpired:
        pass
    try:
        child.kill()
    except OSError:
        pass
    try:
        child.wait(timeout=10)
        return True
    except subprocess.TimeoutExpired:
        return child.poll() is not None


def write_receipt(receipt_path, status, exit_code, quiescent, starvation_reason=None):
    lines = [
        f"status={status}",
        f"exit_status={exit_code}",
        f"quiescent={int(bool(quiescent))}",
    ]
    if starvation_reason:
        lines.append(f"starvation_reason={starvation_reason}")
    target = Path(receipt_path)
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_text("\n".join(lines) + "\n", encoding="utf-8")


def run(
    deadline,
    command,
    *,
    resource_monitor=None,
    uptime_fn=None,
    enable_subreaper=True,
    stop_children_fn=None,
    reap_children_fn=None,
    direct_children_fn=None,
    poll_interval_s=0.1,
    install_signal_handlers=True,
):
    is_linux = sys.platform.startswith("linux")
    if enable_subreaper:
        libc = ctypes.CDLL(None, use_errno=True)
        pr_set_child_subreaper = 36
        if libc.prctl(pr_set_child_subreaper, 1, 0, 0, 0) != 0:
            raise OSError(ctypes.get_errno(), "cannot register Linux build subreaper")

    interrupted = 0

    def request_stop(signum, _frame):
        nonlocal interrupted
        interrupted = signum

    if install_signal_handlers:
        handled_signals = [signal.SIGINT, signal.SIGTERM]
        if hasattr(signal, "SIGHUP"):
            handled_signals.append(signal.SIGHUP)
        for signum in handled_signals:
            signal.signal(signum, request_stop)

    now_uptime = uptime if uptime_fn is None else uptime_fn
    if now_uptime() >= deadline:
        return "timeout", 124, True, None

    monitor = ResourceMonitor(load_resource_config()) if resource_monitor is None else resource_monitor

    child = subprocess.Popen(command)

    if stop_children_fn is not None:
        stop_fn = stop_children_fn
    elif is_linux:
        stop_fn = stop_children
    else:
        stop_fn = lambda: _stop_single_process(child)

    if reap_children_fn is not None:
        reap_fn = reap_children_fn
    elif is_linux:
        reap_fn = reap_children
    else:
        reap_fn = lambda: child.poll() is not None

    if direct_children_fn is not None:
        children_fn = direct_children_fn
    elif is_linux:
        children_fn = direct_children
    else:
        children_fn = lambda: [child.pid]

    def current_root_pids():
        pids = {child.pid}
        try:
            pids.update(children_fn())
        except OSError:
            pass
        return pids

    while not interrupted and now_uptime() < deadline:
        result = child.poll()
        if result is not None:
            exit_code = result if result >= 0 else 128 - result
            if reap_fn():
                return "complete", exit_code, True, None
            return "leftover-workers", exit_code or 125, stop_fn(), None

        if monitor is not None:
            snapshot, starvation_reason = monitor.maybe_sample(current_root_pids())
            if starvation_reason:
                monitor.record_starvation(snapshot, starvation_reason)
                return "resource-starvation-guard", 125, stop_fn(), starvation_reason

        time.sleep(poll_interval_s)

    if interrupted:
        return "interrupted", 128 + interrupted, stop_fn(), None
    return "timeout", 124, stop_fn(), None


def main(argv=None):
    args = sys.argv[1:] if argv is None else list(argv)
    deadline, receipt, *command = args
    status, exit_code, quiescent, starvation_reason = run(int(deadline), command)
    if not quiescent:
        exit_code = 125
    write_receipt(receipt, status, exit_code, quiescent, starvation_reason=starvation_reason)
    extra = f", starvation_reason={starvation_reason}" if starvation_reason else ""
    print(
        f"phase-ladder: Linux build {status}, exit={exit_code}, quiescent={int(bool(quiescent))}{extra}",
        flush=True,
    )
    return exit_code


if __name__ == "__main__":
    sys.exit(main())
