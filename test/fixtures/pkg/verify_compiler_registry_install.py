"""Pack, sign and install an exact Windows Phase 4 compiler payload locally."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tarfile
import tempfile

from signed_registry import REGISTRY, export_offline, sdn
from verify_offline_stream_install import long_path


PACKAGE = "@fixture/phase4-preview"
TARGET = "x86_64-pc-windows-msvc"


def file_digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def verify_installed_closure(installed_compiler, share):
    assert installed_compiler.parent.name == "bin"
    generation = installed_compiler.parent.parent
    expected_members = {"bin/simple.exe", "share/simple/LICENSE", "share/simple/THIRD_PARTY_NOTICES.md",
                        "metadata/package.sdn", "metadata/integrity.sdn"}
    actual_members = set()
    for path in generation.rglob("*"):
        assert not path.is_symlink(), path
        if path.is_file():
            actual_members.add(path.relative_to(generation).as_posix())
    assert actual_members == expected_members, (actual_members, expected_members)
    for name in ("LICENSE", "THIRD_PARTY_NOTICES.md"):
        assert (generation / "share/simple" / name).read_bytes() == (share / name).read_bytes()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("client", type=Path)
    parser.add_argument("compiler", type=Path)
    parser.add_argument("--expected-sha256", required=True)
    parser.add_argument("--version", required=True)
    parser.add_argument("--compiler-abi", type=int, required=True)
    parser.add_argument("--package-epoch", type=int, required=True)
    parser.add_argument("--legacy-bootstrap-archive", type=Path, required=True)
    parser.add_argument("--temp-parent", type=Path)
    parser.add_argument("--strict-closure", action="store_true")
    parser.add_argument("--expected-client-sha256")
    parser.add_argument("--expected-legacy-sha256")
    parser.add_argument("--toolchain-version", type=Path)
    parser.add_argument("--expected-toolchain-sha256")
    args = parser.parse_args()
    if os.name != "nt":
        parser.error("This fixture runs an exact Windows/MSVC compiler payload")
    client = args.client.resolve(strict=True)
    compiler = args.compiler.resolve(strict=True)
    if not 16 * 1024 * 1024 < compiler.stat().st_size < 128 * 1024 * 1024:
        parser.error("Expected a bounded Windows Phase 4 compiler executable")
    if file_digest(compiler) != args.expected_sha256:
        parser.error("Compiler digest differs from the selected evidence")

    repository = Path(__file__).resolve().parents[3]
    legacy = args.legacy_bootstrap_archive.resolve(strict=True)
    toolchain = (args.toolchain_version or repository / "release/version.sdn").resolve(strict=True)
    if args.strict_closure:
        for label, path, expected in (
            ("package client", client, args.expected_client_sha256),
            ("original notice archive", legacy, args.expected_legacy_sha256),
            ("toolchain manifest", toolchain, args.expected_toolchain_sha256),
        ):
            if expected is None or file_digest(path) != expected:
                parser.error(f"Missing or mismatched independently approved {label} digest")
    root = Path(tempfile.mkdtemp(prefix="pkg-phase4-install-", dir=args.temp_parent)).resolve()
    payload = root / "payload"
    (payload / "bin").mkdir(parents=True)
    target = payload / "bin/simple.exe"
    shutil.copyfile(compiler, target)
    assert file_digest(target) == args.expected_sha256
    paths = [{"path": "bin/simple.exe", "mode": 493}]
    share = payload / "share/simple"
    share.mkdir(parents=True)
    notices = {"LICENSE", "THIRD_PARTY_NOTICES.md"}
    with tarfile.open(legacy, "r|gz") as old:
        for entry in old:
            parts = entry.name.split("/")
            if len(parts) == 2 and parts[1] in notices:
                assert entry.isfile() and entry.size <= 65536
                name = parts[1]
                with old.extractfile(entry) as reader:
                    (share / name).write_bytes(reader.read())
                notices.remove(name)
                paths.append({"path": f"share/simple/{name}", "mode": 420})
                if not notices:
                    break
    assert not notices, "Expected both notice files in the original distribution"

    descriptor = {
        "package": {"schema": "simple-package/1", "registry": REGISTRY,
                    "name": PACKAGE, "version": args.version, "kind": "compiler"},
        "archive": {"format": "simple-spk-archive/1", "container": "tar", "compression": "gzip"},
        "artifact": {"role": "distribution", "phase_schema": "simple-bootstrap-phase/1", "phase": 4},
        "platform": {"host": TARGET, "profile": "release"},
        "compatibility": {"package_epoch": args.package_epoch, "compiler_abi": args.compiler_abi},
        "dependencies": [],
    }
    plan = root / "pack-plan.sdn"
    plan.write_text(sdn({"schema": "simple-package-pack-plan/1", "descriptor": descriptor,
                         "entries": paths}), encoding="ascii")
    store, worktree = root / "installed", root / "worktree-store"
    env = dict(os.environ, SIMPLE_USER_STORAGE_ROOT=str(store),
               SIMPLE_WORKTREE_STORAGE_ROOT=str(worktree))
    env.pop("SIMPLE_LIB", None)

    def run(label, command, cwd=root):
        result = subprocess.run(command, cwd=cwd, env=env, capture_output=True,
                                timeout=300 if args.strict_closure else 1200)
        (root / f"{label}.log").write_bytes(result.stdout + result.stderr)
        if result.returncode:
            raise RuntimeError(f"{label} failed with exit {result.returncode}; evidence in {root}")
        return result.stdout

    archive = root / "compiler.spk"
    packed = run("pack", [client, "pkg", "pack", f"--plan={plan}",
        f"--payload-root={payload}", f"--output={archive}", f"--target={TARGET}",
        "--streaming-stored", "--release-sidecar"])
    digest = file_digest(archive)
    assert digest.encode("ascii") in packed
    assert f"length: {archive.stat().st_size}".encode("ascii") in packed
    with tarfile.open(archive, "r:gz") as packed_tar:
        assert packed_tar.getmember("bin/simple.exe").mode == 0o755
        with packed_tar.extractfile("bin/simple.exe") as stream:
            assert hashlib.file_digest(stream, "sha256").hexdigest() == args.expected_sha256

    snapshot = root / "snapshot"
    # The CLI emits the canonical release sidecar on stdout.
    sidecar = packed
    with tempfile.TemporaryDirectory(prefix="keys-", dir=root) as signing:
        export_offline(Path(signing), snapshot, archive.read_bytes(), TARGET, package_name=PACKAGE,
                       package_version=args.version, package_kind="compiler", release_sidecar=sidecar)
    installed = json.loads(run("install", [client, "pkg", "install", f"{PACKAGE}@{args.version}",
        f"--registry={REGISTRY}", f"--registry-binding={snapshot / 'binding.sdn'}",
        f"--registry-snapshot-dir={snapshot}", f"--toolchain-version={toolchain}",
        "--kind=compiler", "--phase=4", "--json"]))
    assert installed == {"status": "activated", "archive_sha256": digest}
    (installed_compiler,) = long_path(store).rglob("simple.exe")
    assert file_digest(installed_compiler) == args.expected_sha256
    if args.strict_closure:
        verify_installed_closure(installed_compiler, share)
    assert run("version", [installed_compiler, "--version"]).strip() == f"Simple v{args.version}".encode()

    project = root / "project"
    (project / "src").mkdir(parents=True)
    (project / "src/hello.spl").write_text('fn main() -> i32:\n    print "PACKAGED_COMPILER_HELLO"\n    0\n',
                                          encoding="ascii")
    run("git-init", ["git", "init", "-q"], project)
    run("git-add", ["git", "add", "--", "src/hello.spl"], project)
    run("git-commit", ["git", "-c", "user.name=Fixture", "-c", "user.email=fixture@example.invalid",
        "-c", "core.hooksPath=NUL", "-c", "commit.gpgsign=false", "commit", "-qm", "Add Hello"], project)
    hello = run("hello", [installed_compiler, "run", "src/hello.spl"], project)
    if args.strict_closure:
        assert b"PACKAGED_COMPILER_HELLO" in hello.splitlines()
        print(f"PASS exact installed compiler closure payload={args.expected_sha256} members=5")
    else:
        assert b"PACKAGED_COMPILER_HELLO" in hello
    print(f"PASS signed Phase 4 preview, archive={digest}, payload={args.expected_sha256}, {root}")


if __name__ == "__main__":
    main()
