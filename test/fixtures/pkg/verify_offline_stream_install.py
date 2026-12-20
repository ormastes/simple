"""Exercise a native offline registry install above the buffered archive limit."""

import argparse
import json
import os
from pathlib import Path
import subprocess
import tarfile
import tempfile

import signed_registry as fixture
from verify_streamed_package_pack import digest_stream


def long_path(path):
    return Path("\\\\?\\" + str(path)) if os.name == "nt" else path


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("archive", type=Path)
    parser.add_argument("--target", required=True)
    parser.add_argument("--temp-parent", type=Path)
    parser.add_argument("--verify-members", action="store_true")
    args = parser.parse_args()
    binary = args.binary.resolve(strict=True)
    source = args.archive.resolve(strict=True)
    if not 16 * 1024 * 1024 < source.stat().st_size <= 32 * 1024 * 1024:
        parser.error("fixture archive must be larger than 16 MiB and at most 32 MiB")
    archive = source.read_bytes()
    digest = fixture.digest(archive)
    package = "@fixture/stream-pack"
    with tarfile.open(source, "r:gz") as tar:
        with tar.extractfile("lib/payload.bin") as payload:
            expected = digest_stream(payload)

    root = Path(tempfile.mkdtemp(prefix="pkg-offline-large-", dir=args.temp_parent)).resolve()
    snapshot = root / "snapshot"
    with tempfile.TemporaryDirectory(prefix="registry-keys-", dir=root) as keys:
        fixture.export_offline(Path(keys), snapshot, archive, args.target, package_name=package)
    repo = Path(__file__).resolve().parents[3]
    command = [str(binary), "pkg", "install", f"{package}@{fixture.VERSION}", "--kind=library",
               f"--registry={fixture.REGISTRY}", f"--registry-binding={snapshot / 'binding.sdn'}",
               f"--registry-snapshot-dir={snapshot}", f"--toolchain-version={repo / 'release/version.sdn'}", "--json"]

    def run(label, store):
        env = dict(os.environ, SIMPLE_USER_STORAGE_ROOT=str(store),
                   SIMPLE_WORKTREE_STORAGE_ROOT=str(root / (store.name + "-worktree-state")))
        child = subprocess.run(command, cwd=root, env=env, capture_output=True, text=True, timeout=1200)
        (root / (label + ".log")).write_text(child.stdout + child.stderr, encoding="utf-8")
        return child

    store = root / "installed"
    installed = run("cold", store)
    assert installed.returncode == 0, root
    assert json.loads(installed.stdout) == {"status": "activated", "archive_sha256": digest}
    payloads = list(long_path(store).rglob("payload.bin"))
    assert len(payloads) == 1, (root, payloads)
    with payloads[0].open("rb") as payload:
        assert digest_stream(payload) == expected
    (pointer,) = long_path(store).rglob("active.sdn")
    pointer_before = pointer.read_bytes(), pointer.stat().st_mtime_ns

    if args.verify_members:
        generation_parent = str(pointer.parent).removeprefix("\\\\?\\")
        verify_command = [str(binary), "pkg", "verify", package, f"--registry={fixture.REGISTRY}",
                          f"--generation-parent={generation_parent}", "--json"]
        verify_env = dict(os.environ, SIMPLE_USER_STORAGE_ROOT=str(store),
                          SIMPLE_WORKTREE_STORAGE_ROOT=str(root / "verify-worktree-state"))

        def verify(label):
            checked = subprocess.run(verify_command, cwd=root, env=verify_env,
                                     capture_output=True, text=True, timeout=120)
            (root / (label + ".log")).write_text(checked.stdout + checked.stderr, encoding="utf-8")
            return checked

        healthy = verify("verify-members")
        assert healthy.returncode == 0, root
        report = json.loads(healthy.stdout)
        assert report["status"] == "member_bytes_verified" and report["packages"] == 1
        assert report["files"] == 4 and report["pointer_sha256"] == fixture.digest(pointer_before[0])
        with payloads[0].open("r+b") as payload:
            byte = payload.read(1)
            payload.seek(0)
            payload.write(bytes([byte[0] ^ 1]))
        try:
            tampered = verify("verify-tampered-member")
            assert tampered.returncode != 0, root
            assert "SHA-256 differs" in json.loads(tampered.stdout)["reason"], root
        finally:
            with payloads[0].open("r+b") as payload:
                payload.seek(0)
                payload.write(byte)
        assert (pointer.read_bytes(), pointer.stat().st_mtime_ns) == pointer_before

    raw = snapshot / "objects" / "sha256" / f"{digest}.spk"
    held = raw.with_suffix(".held")
    raw.rename(held)
    try:
        warm = run("warm", store)
        assert warm.returncode == 0, root
        assert json.loads(warm.stdout) == {"status": "already_active", "archive_sha256": digest}
    finally:
        held.rename(raw)
    assert (pointer.read_bytes(), pointer.stat().st_mtime_ns) == pointer_before

    with raw.open("r+b") as corrupted:
        old_byte = corrupted.read(1)
        corrupted.seek(0)
        corrupted.write(bytes([old_byte[0] ^ 1]))
    failed_store = root / "corrupt-store"
    corrupted_install = run("corrupt", failed_store)
    assert corrupted_install.returncode != 0, root
    assert "package-spool-sha256-mismatch" in corrupted_install.stdout + corrupted_install.stderr, root
    assert not list(long_path(failed_store).rglob("active.sdn")), root
    print(f"PASS signed offline streamed install, {len(archive)} archive bytes, exact payload, warm no-op and digest refusal, {root}")


if __name__ == "__main__":
    main()
