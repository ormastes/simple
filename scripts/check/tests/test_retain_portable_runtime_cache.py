"""Exercise cross-run Windows runtime cache projection with equal-stat changed input."""
import hashlib
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HELPER = Path(__file__).resolve().parents[1] / "retain-portable-runtime-cache.py"


def digest(data):
    return hashlib.sha256(data).hexdigest()


def project(workspace):
    subprocess.run([sys.executable, "-I", str(HELPER)], cwd=workspace, check=True, timeout=15)


def main():
    with tempfile.TemporaryDirectory() as temporary:
        workspace = Path(temporary)
        root = workspace / "build/ladder/cache/runtime-objects-v1"
        project(workspace)  # A fresh runner need not have a runtime object cache.
        dep = workspace / "runtime.h"
        dep.write_bytes(b"#define ABI 1\n")
        old_digest = digest(dep.read_bytes())
        timestamp = 1_600_000_000_000_000_000
        os.utime(dep, ns=(timestamp, timestamp))
        old = dep.stat()
        obj = b"retained runtime object"
        sha = digest(obj)
        key = digest(b"compile plan")
        portable = {
            f"objects/{sha}": obj,
            f"keys/{key}": f"simple-runtime-object-index-v1\n{key}\n{sha}\n".encode(),
            f"keys/{key}.deps.sdn": f"sha256: {old_digest}\n".encode(),
        }
        local = {
            "tc-stat/file-dep.v1": f"{old.st_size}\n{old.st_mtime_ns}\n{old_digest}".encode(),
            f"keys/bundle-{key}.v1": f"{old.st_size}\t{int(old.st_mtime)}\t{old_digest}\t{dep}".encode(),
            f"bundle-objs/{sha}.obj": obj,
            f"entry-{key}/simple_entry.obj": obj,
            "objects/unfinished.tmp": obj,
            "keys/unrecognized": obj,
            "archive.a": obj,
        }
        for name, data in {**portable, **local}.items():
            path = root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(data)

        dep.write_bytes(b"#define ABI 2\n")
        os.utime(dep, ns=(timestamp, timestamp))
        assert (dep.stat().st_size, dep.stat().st_mtime_ns) == (old.st_size, old.st_mtime_ns)
        assert digest(dep.read_bytes()) != old_digest
        project(workspace)
        assert {p.relative_to(root).as_posix(): p.read_bytes()
                for p in root.rglob("*") if p.is_file()} == portable
        assert dep.read_bytes() == b"#define ABI 2\n"
    print("portable runtime cache projection passed")


if __name__ == "__main__":
    main()
