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


def early(workspace, owned):
    env = {**os.environ, "PHASE_LADDER_ESSENTIALS_FROM": "3",
           "METRICS_FROM_OWNED_RUNTIME_ROOT": "true" if owned else "false"}
    return subprocess.run([sys.executable, "-I", str(HELPER), "--before-diagnostics", "windows-x86_64"],
                          cwd=workspace, env=env, check=True, timeout=15,
                          capture_output=True, text=True).stdout.strip()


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
        ladder = workspace / "build/ladder"
        evidence = ladder / "evidence"
        evidence.mkdir()
        handoff = ladder / "out/windows-x86_64-p3"
        essentials = handoff / "essentials"
        essentials.mkdir(parents=True)
        (handoff / "PHASE").write_text("3")
        (handoff / "simple.exe").write_bytes(b"fixture compiler")
        assert early(workspace, True) == "deferred"
        status = essentials / "STATUS"
        names = ("simple_cli", "simple_test_runner", "simple_build_runner")
        for name in names:
            (essentials / (name + ".exe")).write_bytes(b"fixture essential")
        status.write_text("simple_cli=ok\nsimple_test_runner=failed\nsimple_build_runner=ok\n")
        assert early(workspace, True) == "deferred"
        assert (root / "archive.a").is_file()
        status.write_text("".join(f"{name}=ok\n" for name in names))
        before = sum(map(len, portable.values())) + sum(map(len, local.values()))
        retained = sum(map(len, portable.values()))
        (evidence / "windows-rung-metrics.sdn").write_text(
            f"supervised_exit_status: 0\nruntime_cache_regular_file_bytes_after: {before}\n")
        assert early(workspace, True) == "projected"
        receipt = evidence / "windows-runtime-cache-projection.sdn"
        lines = receipt.read_text().splitlines()
        assert f"regular_file_bytes_before: {before}" in lines
        assert f"regular_file_bytes_removed: {before-retained}" in lines
        assert f"regular_files_retained: {len(portable)}" in lines
        assert f"regular_file_bytes_retained: {retained}" in lines
        phase1 = handoff.rename(ladder / "out/windows-x86_64-p1")
        (phase1 / "PHASE").write_text("1")
        (phase1 / "essentials/STATUS").write_text(
            "".join(f"{name}=not-built: phase 1 is below 3\n" for name in names))
        assert early(workspace, False) == "projected"
        assert "regular_file_bytes_before: unavailable" in receipt.read_text().splitlines()
        assert "regular_file_bytes_removed: unavailable" in receipt.read_text().splitlines()
        assert {p.relative_to(root).as_posix(): p.read_bytes()
                for p in root.rglob("*") if p.is_file()} == portable
        assert dep.read_bytes() == b"#define ABI 2\n"
    print("portable runtime cache projection passed")


if __name__ == "__main__":
    main()
