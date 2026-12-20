"""Retain the native-build stderr spills reported by one tool attempt."""

from collections import Counter
import hashlib
import os
from pathlib import Path
import re
import stat
import sys

SPILL_PREFIX = "[native-build] FULL stderr"
SPILL_REPORT = re.compile(r"\[native-build\] FULL stderr \(([0-9]{1,12}) bytes\) saved to: ([^\x00-\x1f]+)")
SPILL_NAME = re.compile(r"native-build-stderr-[0-9]+-[0-9]+\.log")
SAVE_FAILED = "[native-build] WARNING: could not save full stderr "
TRUNCATED = "[native-build] TRUNCATED:"
MAX_FILES = 16
MAX_FILE_BYTES = 8 * 1024 * 1024
MAX_TOTAL_BYTES = 32 * 1024 * 1024


def reparse_point(info):
    return bool(getattr(info, "st_file_attributes", 0) & stat.FILE_ATTRIBUTE_REPARSE_POINT)


def require_real_directory(path):
    absolute = path.absolute()
    info = absolute.lstat()
    if not stat.S_ISDIR(info.st_mode) or reparse_point(info) or absolute.resolve(strict=True) != absolute:
        raise ValueError("expected a real attempt directory")
    return absolute


def read_spill(path, expected_size):
    try:
        info = path.lstat()
    except FileNotFoundError:
        return None, "missing"
    if not stat.S_ISREG(info.st_mode) or reparse_point(info) or info.st_nlink != 1:
        return None, "not_regular"
    if info.st_size != expected_size:
        return None, "size_mismatch"
    with path.open("rb") as stream:
        opened = os.fstat(stream.fileno())
        if not os.path.samestat(info, opened) or opened.st_size != expected_size:
            return None, "changed"
        data = stream.read(expected_size + 1)
        final = path.lstat()
        if len(data) != expected_size or not os.path.samestat(info, final) or final.st_size != expected_size:
            return None, "changed"
    return data, None


def collect(root, build_log, output, build_exit):
    root = require_real_directory(root)
    require_real_directory(output.parent.parent)
    output.parent.mkdir(exist_ok=True)
    require_real_directory(output.parent)
    output.mkdir()

    rejected = Counter()
    seen = {}
    retained = []
    reported = truncated = total = 0
    with build_log.open(encoding="utf-8", errors="replace") as log:
        for raw in log:
            line = raw.rstrip("\r\n")
            if line.startswith(TRUNCATED):
                truncated += 1
            if line.startswith(SAVE_FAILED):
                reported += 1
                rejected["spill_write_failed"] += 1
                continue
            if not line.startswith(SPILL_PREFIX):
                continue
            reported += 1
            report = SPILL_REPORT.fullmatch(line)
            if report is None:
                rejected["malformed_report"] += 1
                continue
            size = int(report[1])
            candidate = Path(report[2])
            if not SPILL_NAME.fullmatch(candidate.name):
                rejected["malformed_path"] += 1
                continue
            if not candidate.is_absolute() or ".." in candidate.parts or candidate.parent != root:
                rejected["outside_attempt"] += 1
                continue

            if candidate in seen:
                if size != seen[candidate]:
                    rejected["conflicting_size"] += 1
                continue
            seen[candidate] = size
            if len(retained) >= MAX_FILES or size > MAX_FILE_BYTES or total + size > MAX_TOTAL_BYTES:
                rejected["limit"] += 1
                continue

            try:
                data, reason = read_spill(root / candidate.name, size)
            except OSError:
                rejected["unreadable"] += 1
                continue
            if reason:
                rejected[reason] += 1
                continue
            with (output / candidate.name).open("xb") as destination:
                destination.write(data)
            retained.append((candidate.name, size, hashlib.sha256(data).hexdigest()))
            total += size

    if truncated > reported:
        rejected["unreported_truncation"] += truncated - reported

    rows = [
        "schema: native-build-spill-retention-v1",
        f"build_exit: {build_exit}",
        f"reported_records: {reported}",
    ]
    for index, (name, size, digest) in enumerate(retained):
        rows.extend([f"spill_{index}:", f'  file: "{name}"', f"  bytes: {size}", f"  sha256: {digest}"])
    rows.extend(f"rejected_{reason}: {count}" for reason, count in sorted(rejected.items()))
    rows.extend([
        f"retained_files: {len(retained)}",
        f"retained_bytes: {total}",
        f"skipped_files: {sum(rejected.values())}",
        f"complete: {str(not rejected).lower()}",
    ])
    with (output / "retention.sdn").open("x", encoding="utf-8", newline="\n") as receipt:
        receipt.write("\n".join(rows) + "\n")
    print(f"Native build spill retention: {len(retained)} files; {sum(rejected.values())} rejected records")


if __name__ == "__main__":
    try:
        collect(Path(sys.argv[1]), Path(sys.argv[2]), Path(sys.argv[3]), int(sys.argv[4]))
    except (OSError, ValueError) as error:
        print(f"Native build spill retention failed: {error}", file=sys.stderr)
        raise SystemExit(1) from None
