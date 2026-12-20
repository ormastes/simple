"""Keep only portable verified Windows runtime cache inputs between CI runners."""
import argparse
from itertools import count
import os
import re
import stat
import tempfile
from pathlib import Path


def plain(info, kind):
    return kind(info.st_mode) and not (
        getattr(info, "st_file_attributes", 0) & stat.FILE_ATTRIBUTE_REPARSE_POINT
    )


def project_runtime_cache(workspace):
    # A restored archive can contain symlinks or Windows directory junctions.
    # Inspect one level at a time. Move rejected entries without following them.
    ladder = workspace / "build/ladder"
    root = ladder / "cache/runtime-objects-v1"
    for component in (workspace / "build", ladder, ladder / "cache"):
        try:
            if not plain(component.lstat(), stat.S_ISDIR):
                raise ValueError(f"invalid ladder directory: {component}")
        except FileNotFoundError:
            return 0, 0
    try:
        root_is_directory = plain(root.lstat(), stat.S_ISDIR)
    except FileNotFoundError:
        return 0, 0

    # Same volume for atomic moves. Outside the restore/save and upload paths.
    # The temporary directory is deleted on exit after all entries are detached.
    retained_bytes = 0
    retained_files = 0
    with tempfile.TemporaryDirectory(prefix=".runtime-cache-filter-", dir=ladder) as scratch:
        rejected = Path(scratch)
        slot = count()
        if not root_is_directory:
            root.rename(rejected / "root")
            return 0, 0
        for entry in root.iterdir():
            if entry.name not in ("objects", "keys") or not plain(entry.lstat(), stat.S_ISDIR):
                entry.rename(rejected / str(next(slot)))
                continue
            pattern = r"[0-9a-f]{64}" if entry.name == "objects" else r"[0-9a-f]{64}(?:\.deps\.sdn)?"
            for row in entry.iterdir():
                info = row.lstat()
                if re.fullmatch(pattern, row.name) and plain(info, stat.S_ISREG):
                    retained_files += 1
                    retained_bytes += info.st_size
                else:
                    row.rename(rejected / str(next(slot)))
    return retained_files, retained_bytes


def complete_essentials(ladder, platform):
    # Exactly one produced handoff. A successful ladder exit also permits
    # partial essentials, whose original diagnostic cache must stay intact.
    try:
        for directory in (ladder.parent, ladder, ladder / "out"):
            if not plain(directory.lstat(), stat.S_ISDIR):
                return False
        handoffs = list((ladder / "out").glob(platform + "-p*"))
        if len(handoffs) != 1:
            return False
        handoff = handoffs[0]
        for directory in (handoff, handoff / "essentials"):
            if not plain(directory.lstat(), stat.S_ISDIR):
                return False
        for record in (handoff / "PHASE", handoff / "essentials/STATUS"):
            if not plain(record.lstat(), stat.S_ISREG):
                return False
        phase = (handoff / "PHASE").read_text().strip()
        status = (handoff / "essentials/STATUS").read_text().splitlines()
    except (OSError, UnicodeError):
        return False
    if phase not in ("1", "2", "3", "4") or handoff.name != f"{platform}-p{phase}":
        return False
    threshold = os.environ.get("PHASE_LADDER_ESSENTIALS_FROM", "3") or "3"
    if not threshold.isdecimal():
        return False
    state = "ok" if int(phase) >= int(threshold) else f"not-built: phase {phase} is below {threshold}"
    names = ("simple_cli", "simple_test_runner", "simple_build_runner")
    if sorted(status) != sorted(f"{name}={state}" for name in names):
        return False
    required = [handoff / "simple.exe"]
    if state == "ok":
        required.extend(handoff / "essentials" / (name + ".exe") for name in names)
    try:
        for binary in required:
            info = binary.lstat()
            if not plain(info, stat.S_ISREG) or not info.st_size:
                return False
    except OSError:
        return False
    return True


def before_diagnostics(workspace, platform):
    ladder = workspace / "build/ladder"
    if not complete_essentials(ladder, platform):
        return "deferred"
    evidence = ladder / "evidence"
    if not plain(evidence.lstat(), stat.S_ISDIR):
        raise ValueError("invalid ladder evidence directory")
    files, size = project_runtime_cache(workspace)
    before = removed = "unavailable"
    if os.environ.get("METRICS_FROM_OWNED_RUNTIME_ROOT") == "true":
        try:
            metrics = (evidence / "windows-rung-metrics.sdn").read_text().splitlines()
        except (OSError, UnicodeError):
            metrics = []
        matches = [match[1] for line in metrics
                   if (match := re.fullmatch(r"runtime_cache_regular_file_bytes_after: ([0-9]+)", line))]
        if len(matches) == 1 and int(matches[0]) >= size and "supervised_exit_status: 0" in metrics:
            before = matches[0]
            removed = str(int(before) - size)
    with tempfile.NamedTemporaryFile(mode="w", dir=evidence, delete=False) as receipt:
        receipt.write("schema: windows-runtime-cache-projection-v1\n")
        receipt.write("root: build/ladder/cache/runtime-objects-v1\n")
        receipt.write(f"regular_file_bytes_before: {before}\nregular_file_bytes_removed: {removed}\n")
        receipt.write(f"regular_files_retained: {files}\nregular_file_bytes_retained: {size}\n")
    os.replace(receipt.name, evidence / "windows-runtime-cache-projection.sdn")
    return "projected"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--before-diagnostics", choices=("windows-x86_64", "windows-x86_64-msvc"))
    args = parser.parse_args()
    if args.before_diagnostics:
        print(before_diagnostics(Path.cwd(), args.before_diagnostics))
    else:
        project_runtime_cache(Path.cwd())
