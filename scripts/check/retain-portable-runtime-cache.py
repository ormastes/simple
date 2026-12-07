"""Keep only portable verified Windows runtime cache inputs between CI runners."""
from itertools import count
import re
import stat
import tempfile
from pathlib import Path


def plain(path, kind):
    info = path.lstat()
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
            if not plain(component, stat.S_ISDIR):
                raise ValueError(f"invalid ladder directory: {component}")
        except FileNotFoundError:
            return
    try:
        root_is_directory = plain(root, stat.S_ISDIR)
    except FileNotFoundError:
        return

    # Same volume for atomic moves. Outside the restore/save and upload paths.
    # The temporary directory is deleted on exit after all entries are detached.
    with tempfile.TemporaryDirectory(prefix=".runtime-cache-filter-", dir=ladder) as scratch:
        rejected = Path(scratch)
        slot = count()
        if not root_is_directory:
            root.rename(rejected / "root")
            return
        for entry in root.iterdir():
            if entry.name not in ("objects", "keys") or not plain(entry, stat.S_ISDIR):
                entry.rename(rejected / str(next(slot)))
                continue
            pattern = r"[0-9a-f]{64}" if entry.name == "objects" else r"[0-9a-f]{64}(?:\.deps\.sdn)?"
            for row in entry.iterdir():
                if not re.fullmatch(pattern, row.name) or not plain(row, stat.S_ISREG):
                    row.rename(rejected / str(next(slot)))


if __name__ == "__main__":
    project_runtime_cache(Path.cwd())
