"""Pack, sign and install an exact native Phase 4 compiler payload locally."""

import argparse
import hashlib
import io
import json
import os
import platform
import re
import stat
import sys
from pathlib import Path
import shutil
import subprocess
import tarfile
import tempfile

from signed_registry import REGISTRY, export_offline, sdn
from verify_offline_stream_install import long_path


PACKAGE = "@fixture/phase4-preview"
TARGET = "x86_64-pc-windows-msvc"
LINUX_TARGET = "x86_64-unknown-linux-gnu"
MACOS_TARGET = "aarch64-apple-darwin"
EXPECTED_MEMBERS = {"bin/simple.exe", "share/simple/LICENSE", "share/simple/THIRD_PARTY_NOTICES.md",
                    "metadata/package.sdn", "metadata/integrity.sdn"}


def file_digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def expected_members(executable):
    return (EXPECTED_MEMBERS - {"bin/simple.exe"}) | {executable}


def packed_closure_inventory(packed_tar, executable="bin/simple.exe"):
    inventory = {}
    for member in packed_tar:
        assert member.isfile() and member.name in expected_members(executable) and member.name not in inventory, member.name
        digest = hashlib.sha256()
        size = 0
        with packed_tar.extractfile(member) as stream:
            while chunk := stream.read(65536):
                size += len(chunk)
                digest.update(chunk)
        assert size == member.size, member.name
        inventory[member.name] = (size, digest.hexdigest())
    assert set(inventory) == expected_members(executable)
    return inventory


def fixture_token(value):
    """Canonical scalar spelling for the known ASCII fixture identities only."""
    if re.fullmatch(r"[a-zA-Z0-9_./-]+", value) and not value.isdigit():
        return value
    return json.dumps(value)


def committed_pointer_bytes(generation, archive, receipt, version, snapshot):
    """Exact flat pointer contract emitted by archive_activation.spl for this fixture."""
    fields = dict(archive_sha256=archive, generation=generation, package=PACKAGE,
                  policy_revision=1, receipt_sha256=receipt, registry=REGISTRY,
                  schema="simple-package-active/1", snapshot_generation=1,
                  snapshot_sha256=snapshot, version=version)
    return ("{" + ", ".join(f"{key}: {value if isinstance(value, int) else fixture_token(value)}"
                              for key, value in sorted(fields.items())) + "}").encode("ascii")


def read_real_record(path, limit):
    info = path.lstat()
    assert stat.S_ISREG(info.st_mode) and not getattr(info, "st_file_attributes", 0) & stat.FILE_ATTRIBUTE_REPARSE_POINT, path
    assert 0 < info.st_size <= limit, path
    with path.open("rb") as stream:
        data = stream.read(limit + 1)
    assert len(data) == info.st_size, path
    return data


def find_committed_compiler(store, executable, archive, version, snapshot):
    """Resolve only the exact activated generation, never an orphaned staging file."""
    pointers = list(long_path(store).rglob("active.sdn"))
    assert len(pointers) == 1, pointers
    pointer = pointers[0]
    data = read_real_record(pointer, 8192)
    # Extract only two values from the fixed canonical fixture record. Compare
    # every byte to the exact contract; no permissive generic SDN parser.
    match = re.fullmatch(rb"\{archive_sha256: [^,]+, generation: (\.simple-package-stage-[A-Za-z0-9._-]+), "
                         rb'package: [^,]+, policy_revision: 1, receipt_sha256: (?:"([0-9a-f]{64})"|([0-9a-f]{64})), '
                         rb"registry: [^,]+, schema: [^,]+, snapshot_generation: 1, snapshot_sha256: [^,]+, version: [^,]+\}", data)
    assert match is not None, data
    generation = match.group(1).decode("ascii")
    assert len(generation) <= 128 and not generation.endswith(".")
    receipt_hash = (match.group(2) or match.group(3)).decode("ascii")
    assert data == committed_pointer_bytes(generation, archive, receipt_hash, version, snapshot)
    receipt = read_real_record(pointer.parent / (generation + ".sdn"), 4194304)
    assert hashlib.sha256(receipt).hexdigest() == receipt_hash
    root = pointer.parent / generation
    selected = root / executable
    for directory in (root, selected.parent):
        state = directory.lstat()
        assert stat.S_ISDIR(state.st_mode) and not getattr(state, "st_file_attributes", 0) & stat.FILE_ATTRIBUTE_REPARSE_POINT
    state = selected.lstat()
    assert stat.S_ISREG(state.st_mode) and not getattr(state, "st_file_attributes", 0) & stat.FILE_ATTRIBUTE_REPARSE_POINT
    return selected

def verify_installed_closure(installed_compiler, inventory, executable="bin/simple.exe"):
    assert installed_compiler.parent.name == "bin"
    generation = installed_compiler.parent.parent
    assert set(inventory) == expected_members(executable)
    expected_directories = {parent.as_posix() for name in inventory
                            for parent in Path(name).parents if parent != Path(".")}
    actual_members = {}
    actual_directories = set()
    pending = [generation]
    root_info = generation.lstat()
    assert stat.S_ISDIR(root_info.st_mode) and not getattr(root_info, "st_file_attributes", 0) & stat.FILE_ATTRIBUTE_REPARSE_POINT
    while pending:
        for path in pending.pop().iterdir():
            relative = path.relative_to(generation).as_posix()
            info = path.lstat()
            assert not getattr(info, "st_file_attributes", 0) & stat.FILE_ATTRIBUTE_REPARSE_POINT, path
            if stat.S_ISDIR(info.st_mode):
                assert relative in expected_directories, path
                actual_directories.add(relative)
                pending.append(path)
            else:
                assert stat.S_ISREG(info.st_mode) and relative in inventory, path
                actual_members[relative] = (info.st_size, file_digest(path))
    assert actual_directories == expected_directories
    assert actual_members == inventory, (actual_members, inventory)
    if executable == "bin/simple":
        assert stat.S_IMODE(installed_compiler.stat().st_mode) == 0o755


def native_header_matches(target, header):
    if target == LINUX_TARGET:
        return len(header) >= 20 and header[:6] == b"\x7fELF\x02\x01" and header[18:20] == b"\x3e\x00"
    if target == MACOS_TARGET:
        # Thin little-endian MH_MAGIC_64, CPU_TYPE_ARM64, MH_EXECUTE.
        return (len(header) == 32 and header[:4] == b"\xcf\xfa\xed\xfe"
                and header[4:8] == b"\x0c\x00\x00\x01"
                and header[12:16] == b"\x02\x00\x00\x00")
    return False


def closure_selfcheck():
    arm64_header = (b"\xcf\xfa\xed\xfe\x0c\x00\x00\x01" + bytes(4)
                    + b"\x02\x00\x00\x00" + bytes(16))
    assert native_header_matches(MACOS_TARGET, arm64_header)
    assert not native_header_matches(MACOS_TARGET, arm64_header[:20])
    assert not native_header_matches(MACOS_TARGET, b"\xca\xfe\xba\xbe" + arm64_header[4:])
    assert not native_header_matches(MACOS_TARGET, arm64_header[:4] + b"\x07\x00\x00\x01" + arm64_header[8:])
    assert not native_header_matches(MACOS_TARGET, arm64_header[:12] + b"\x06\x00\x00\x00" + arm64_header[16:])
    assert not native_header_matches(LINUX_TARGET, arm64_header)
    with tempfile.TemporaryDirectory(prefix="pkg-closure-oracle-") as temporary:
        root = Path(temporary)
        archive = root / "fixture.tar.gz"
        generation = root / "installed"
        with tarfile.open(archive, "w:gz") as packed:
            for name in sorted(EXPECTED_MEMBERS):
                contents = name.encode("ascii")
                member = tarfile.TarInfo(name)
                member.size = len(contents)
                packed.addfile(member, io.BytesIO(contents))
                target = generation / name
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_bytes(contents)
        with tarfile.open(archive, "r:gz") as packed:
            assert packed.getmember("bin/simple.exe").isfile()
            inventory = packed_closure_inventory(packed)
        exe = generation / "bin/simple.exe"
        verify_installed_closure(exe, inventory)

        def refuses():
            try:
                verify_installed_closure(exe, inventory)
            except AssertionError:
                return
            raise AssertionError("Closure oracle accepted changed installed bytes")

        for name in ("metadata/package.sdn", "metadata/integrity.sdn", "share/simple/LICENSE"):
            target = generation / name
            original = target.read_bytes()
            target.write_bytes(bytes([original[0] ^ 1]) + original[1:])
            refuses()
            target.unlink()
            refuses()
            target.write_bytes(original)
        extra_dir = generation / "share/simple/extra"
        extra_dir.mkdir()
        refuses()
        extra_dir.rmdir()
        if hasattr(os, "mkfifo"):
            fifo = generation / "unexpected.pipe"
            os.mkfifo(fifo)
            refuses()
            fifo.unlink()
            notice = generation / "share/simple/LICENSE"
            original = notice.read_bytes()
            notice.unlink()
            os.mkfifo(notice)
            refuses()
            notice.unlink()
            notice.write_bytes(original)
        (generation / "extra").write_bytes(b"unexpected")
        refuses()
    with tempfile.TemporaryDirectory(prefix="pkg-posix-mode-oracle-") as temporary:
        store = Path(temporary)
        generation = store / ".simple-package-stage-fixture"
        inventory = {}
        for name in expected_members("bin/simple"):
            destination = generation / name
            destination.parent.mkdir(parents=True, exist_ok=True)
            destination.write_bytes(name.encode("ascii"))
            inventory[name] = (destination.stat().st_size, file_digest(destination))
        executable = generation / "bin/simple"
        assert (generation / "share/simple").is_dir()
        assert len(list(store.rglob("simple"))) == 2
        archive, snapshot, version = "a" * 64, "b" * 64, "1.0.0"
        marker = generation.name
        receipt = store / (marker + ".sdn")
        receipt.write_bytes(b"fixture receipt")
        receipt_hash = file_digest(receipt)
        pointer = store / "active.sdn"

        def refuses_pointer():
            try:
                find_committed_compiler(store, "bin/simple", archive, version, snapshot)
            except (AssertionError, FileNotFoundError):
                return
            raise AssertionError("Closure oracle accepted missing or stale active pointer")

        # Missing pointer must not accept an otherwise complete staged closure.
        refuses_pointer()
        pointer.write_bytes(committed_pointer_bytes(marker, "c" * 64, receipt_hash, version, snapshot))
        refuses_pointer()
        pointer.write_bytes(committed_pointer_bytes(".simple-package-stage-stale", archive, receipt_hash, version, snapshot))
        refuses_pointer()
        pointer.write_bytes(committed_pointer_bytes(marker, archive, receipt_hash, version, snapshot))
        assert find_committed_compiler(store, "bin/simple", archive, version, snapshot).resolve() == long_path(executable).resolve()
        receipt.write_bytes(b"changed receipt")
        refuses_pointer()
        receipt.write_bytes(b"fixture receipt")
        # An orphaned stage with a second compiler is not the selected generation.
        duplicate = store / ".simple-package-stage-other/bin/simple"
        duplicate.parent.mkdir(parents=True)
        duplicate.write_bytes(b"unexpected")
        assert find_committed_compiler(store, "bin/simple", archive, version, snapshot).resolve() == long_path(executable).resolve()
        if os.name == "posix":
            executable.chmod(0o755)
            verify_installed_closure(executable, inventory, "bin/simple")
            executable.chmod(0o644)
            try:
                verify_installed_closure(executable, inventory, "bin/simple")
            except AssertionError:
                pass
            else:
                raise AssertionError("Closure oracle accepted a non-executable installed compiler")
    print("PASS strict closure oracle; no native compiler executed")


def main():
    if not __debug__:
        raise RuntimeError("Qualification requires Python assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("client", type=Path, nargs="?")
    parser.add_argument("compiler", type=Path, nargs="?")
    parser.add_argument("--expected-sha256")
    parser.add_argument("--version")
    parser.add_argument("--compiler-abi", type=int)
    parser.add_argument("--package-epoch", type=int)
    parser.add_argument("--legacy-bootstrap-archive", type=Path)
    parser.add_argument("--temp-parent", type=Path)
    parser.add_argument("--strict-closure", action="store_true")
    parser.add_argument("--target", choices=(TARGET, LINUX_TARGET, MACOS_TARGET), default=TARGET)
    parser.add_argument("--expected-client-sha256")
    parser.add_argument("--expected-legacy-sha256")
    parser.add_argument("--toolchain-version", type=Path)
    parser.add_argument("--expected-toolchain-sha256")
    parser.add_argument("--self-check", action="store_true")
    args = parser.parse_args()
    if args.self_check:
        closure_selfcheck()
        return
    if (not args.client or not args.compiler or not args.expected_sha256 or not args.version
            or args.compiler_abi is None or args.package_epoch is None or not args.legacy_bootstrap_archive):
        parser.error("client, compiler, expected digest, version, compatibility epochs and notice archive are required")
    if args.target == LINUX_TARGET:
        if args.toolchain_version is None:
            parser.error("Linux native closure requires the explicit approved toolchain manifest")
        if not args.strict_closure or sys.platform != "linux" or platform.machine() != "x86_64":
            parser.error("Linux closure requires strict x86-64 native Linux")
        if not (os.confstr("CS_GNU_LIBC_VERSION") or "").startswith("glibc "):
            parser.error("Linux closure requires GNU libc")
    elif args.target == MACOS_TARGET:
        if args.toolchain_version is None or not args.strict_closure:
            parser.error("macOS native closure requires strict closure and the explicit approved toolchain manifest")
        if sys.platform != "darwin" or platform.machine() != "arm64":
            parser.error("macOS closure requires native Apple Silicon arm64 (not Rosetta)")
    elif os.name != "nt":
        parser.error("This fixture runs an exact Windows/MSVC compiler payload")
    executable = "bin/simple.exe" if args.target == TARGET else "bin/simple"
    if args.target != TARGET:
        for native in (args.client, args.compiler):
            if native.is_symlink() or not native.is_file():
                parser.error("Native inputs must be regular files, not symlinks")
            with native.open("rb") as stream:
                header = stream.read(32)
            if not native_header_matches(args.target, header):
                parser.error("Native inputs must match the selected thin executable architecture")
    client = args.client.resolve(strict=True)
    compiler = args.compiler.resolve(strict=True)
    if not 16 * 1024 * 1024 < compiler.stat().st_size < 128 * 1024 * 1024:
        parser.error("Expected a bounded Phase 4 compiler executable")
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
    target = payload / executable
    shutil.copyfile(compiler, target)
    assert file_digest(target) == args.expected_sha256
    paths = [{"path": executable, "mode": 493}]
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
        "platform": {"host": args.target, "profile": "release"},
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
    if args.target != TARGET:
        home = root / "home"
        home.mkdir()
        env = {"PATH": os.environ["PATH"], "HOME": str(home), "LANG": "C",
               "GIT_CONFIG_NOSYSTEM": "1", "GIT_CONFIG_GLOBAL": os.devnull,
               "SIMPLE_USER_STORAGE_ROOT": str(store),
               "SIMPLE_WORKTREE_STORAGE_ROOT": str(worktree)}

    def run(label, command, cwd=root):
        result = subprocess.run(command, cwd=cwd, env=env, capture_output=True,
                                timeout=300 if args.strict_closure else 1200)
        (root / f"{label}.log").write_bytes(result.stdout + result.stderr)
        if result.returncode:
            raise RuntimeError(f"{label} failed with exit {result.returncode}; evidence in {root}")
        return result.stdout

    archive = root / "compiler.spk"
    packed = run("pack", [client, "pkg", "pack", f"--plan={plan}",
        f"--payload-root={payload}", f"--output={archive}", f"--target={args.target}",
        "--streaming-stored", "--release-sidecar"])
    digest = file_digest(archive)
    assert digest.encode("ascii") in packed
    assert f"length: {archive.stat().st_size}".encode("ascii") in packed
    with tarfile.open(archive, "r:gz") as packed_tar:
        assert packed_tar.getmember(executable).mode == 0o755
        if args.strict_closure:
            inventory = packed_closure_inventory(packed_tar, executable)
            assert inventory[executable] == (target.stat().st_size, args.expected_sha256)
            for name in ("LICENSE", "THIRD_PARTY_NOTICES.md"):
                source = share / name
                assert inventory[f"share/simple/{name}"] == (source.stat().st_size, file_digest(source))
        else:
            with packed_tar.extractfile(executable) as stream:
                assert hashlib.file_digest(stream, "sha256").hexdigest() == args.expected_sha256

    snapshot = root / "snapshot"
    # The CLI emits the canonical release sidecar on stdout.
    sidecar = packed
    with tempfile.TemporaryDirectory(prefix="keys-", dir=root) as signing:
        export_offline(Path(signing), snapshot, archive.read_bytes(), args.target, package_name=PACKAGE,
                       package_version=args.version, package_kind="compiler", release_sidecar=sidecar)
    installed = json.loads(run("install", [client, "pkg", "install", f"{PACKAGE}@{args.version}",
        f"--registry={REGISTRY}", f"--registry-binding={snapshot / 'binding.sdn'}",
        f"--registry-snapshot-dir={snapshot}", f"--toolchain-version={toolchain}",
        "--kind=compiler", "--phase=4", "--json"]))
    assert installed == {"status": "activated", "archive_sha256": digest}
    installed_compiler = find_committed_compiler(store, executable, digest, args.version, file_digest(snapshot / "snapshot.sdn"))
    assert file_digest(installed_compiler) == args.expected_sha256
    if args.strict_closure:
        verify_installed_closure(installed_compiler, inventory, executable)
    if args.target == MACOS_TARGET:
        run("codesign", ["/usr/bin/codesign", "--verify", "--strict", installed_compiler])
    assert run("version", [installed_compiler, "--version"]).strip() == f"Simple v{args.version}".encode()

    project = root / "project"
    (project / "src").mkdir(parents=True)
    (project / "src/hello.spl").write_text('fn main() -> i32:\n    print "PACKAGED_COMPILER_HELLO"\n    0\n',
                                          encoding="ascii")
    run("git-init", ["git", "init", "-q"], project)
    run("git-add", ["git", "add", "--", "src/hello.spl"], project)
    run("git-commit", ["git", "-c", "user.name=Fixture", "-c", "user.email=fixture@example.invalid",
        "-c", f"core.hooksPath={os.devnull}", "-c", "commit.gpgsign=false", "commit", "-qm", "Add Hello"], project)
    hello = run("hello", [installed_compiler, "run", "src/hello.spl"], project)
    if args.strict_closure:
        assert b"PACKAGED_COMPILER_HELLO" in hello.splitlines()
        print(f"PASS exact installed compiler closure payload={args.expected_sha256} members=5")
        if args.target != TARGET:
            print(f"PASS native target={args.target} installed mode=0755 payload={args.expected_sha256}")
        if args.target == MACOS_TARGET:
            print("PASS local installed Mach-O codesign verification")
    else:
        assert b"PACKAGED_COMPILER_HELLO" in hello
    print(f"PASS signed Phase 4 preview, archive={digest}, payload={args.expected_sha256}, {root}")


if __name__ == "__main__":
    main()
