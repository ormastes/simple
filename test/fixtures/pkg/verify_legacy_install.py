"""Independent Windows regression for the native package install entrypoints."""

import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import tarfile
import tempfile

arguments = argparse.ArgumentParser(description=__doc__)
arguments.add_argument("binary", type=Path, help="Native top-level install adapter")
arguments.add_argument("archive", type=Path, help="Canonical greeting .spk fixture")
arguments.add_argument("--temp-parent", type=Path, help="Directory for retained fixture state")
arguments.add_argument("--workspace-inspection", action="store_true", help="Check read-only workspace list and verify")
entrypoints = arguments.add_mutually_exclusive_group()
entrypoints.add_argument("--package-cli", action="store_true", help="Exercise the canonical pkg JSON entrypoint")
entrypoints.add_argument("--snpm-cli", action="store_true", help="Exercise the snpm compatibility entrypoint")
options = arguments.parse_args()
if options.workspace_inspection and not options.package_cli:
    arguments.error("--workspace-inspection requires --package-cli")
client = options.binary.resolve(strict=True)
root = Path(tempfile.mkdtemp(prefix="pkg-legacy-", dir=options.temp_parent))
publisher = root / "source"
publisher.mkdir()
source = b'fn greeting() -> text:\n    "installed source"\n'
(publisher / "package.sdn").write_bytes(b"name: greeting\nversion: 1.0.0\n")
(publisher / "greeting.spl").write_bytes(source)
git_env = dict(os.environ, GIT_CONFIG_COUNT="1", GIT_CONFIG_KEY_0="core.autocrlf", GIT_CONFIG_VALUE_0="false")

def git(*args):
    return subprocess.run(["git", "-C", publisher, *args], env=git_env, capture_output=True, text=True, check=True, timeout=30).stdout.strip()

def commit(label):
    git("add", "package.sdn", "greeting.spl")
    git("-c", "user.name=Fixture", "-c", "user.email=fixture@example.invalid", "-c", "commit.gpgsign=false", "commit", "-m", label)
    return git("rev-parse", "HEAD")

def invoke(project, *args, expected=0):
    env = dict(git_env, SIMPLE_USER_STORAGE_ROOT=str(project / "user-store"),
               SIMPLE_WORKTREE_STORAGE_ROOT=str(project / "worktree-store"))
    command = [client, "pkg"] if options.package_cli else [client]
    if options.snpm_cli:
        command.append("snpm")
    child = subprocess.run([*command, "install", *args], cwd=project, env=env, capture_output=True, text=True, timeout=60)
    print(f"{project.name}: {child.returncode}\n{child.stdout}{child.stderr}", flush=True)
    assert child.returncode == expected
    return child

git("init", "--initial-branch=main")
old_head = commit("Original payload")
origin = publisher.as_posix()
manifest = f'project:\n    name: consumer\n    dependencies:\n        greeting:\n            git: "{origin}"\n    dev_dependencies:\n        greeting-dev:\n            git: "{origin}"\n'.encode()
if options.package_cli or options.snpm_cli:
    project = root / "canonical"
    project.mkdir()
    path = project / "package.sdn"
    path.write_bytes(manifest)
    cli = "snpm" if options.snpm_cli else "pkg"
    view = "spl_modules" if options.snpm_cli else "packages"
    dry_run = {"command": f"{cli} install", "status": "ok", "dry_run": True,
               "dependencies": 1, "dev_dependencies": 1, "total": 2}
    assert json.loads(invoke(project, "--json", "--dry-run", "--dev").stdout) == dry_run
    assert not (project / view).exists() and not (project / "package.lock.sdn").exists()
    missing = invoke(project, "--json", "--dry-run", "--frozen", "--dev", expected=1)
    assert "requires package.lock.sdn" in missing.stdout + missing.stderr
    path.write_bytes(manifest.replace(b"greeting-dev:", b"greeting:"))
    duplicate = invoke(project, "--json", "--dry-run", "--dev", expected=1)
    assert "appears more than once" in duplicate.stdout + duplicate.stderr
    assert not (project / view).exists() and not (project / "package.lock.sdn").exists()
    path.write_bytes(manifest)
    assert json.loads(invoke(project, "--json", "--dev").stdout) == dict(dry_run, dry_run=False)
    for name in ("greeting", "greeting-dev"):
        assert (project / view / name / "greeting.spl").read_bytes() == source
    assert old_head.encode() in (project / "package.lock.sdn").read_bytes()
    if options.workspace_inspection:
        lock_file = project / "package.lock.sdn"
        original_lock = lock_file.read_bytes(), lock_file.stat().st_mtime_ns
        env = dict(git_env, SIMPLE_USER_STORAGE_ROOT=str(project / "user-store"),
                   SIMPLE_WORKTREE_STORAGE_ROOT=str(project / "worktree-store"))

        def inspect(label, *args, expected=0):
            result = subprocess.run([client, "pkg", *args, "--json"], cwd=project, env=env,
                                    capture_output=True, timeout=60)
            (project / f"{label}.log").write_bytes(result.stdout + result.stderr)
            assert result.returncode == expected, (label, root)
            return json.loads(result.stdout) if result.stdout else None

        listing = inspect("workspace-list", "list", "--dev")
        assert listing["scope"] == "workspace" and listing["lock_status"] == "matching"
        assert {item["name"] for item in listing["packages"]} == {"greeting", "greeting-dev"}
        assert all(item["status"] == "git_identity_clean" for item in listing["packages"])
        selected = inspect("workspace-verify", "verify", "greeting", "--dev")
        assert [item["name"] for item in selected["packages"]] == ["greeting"]
        member = project / view / "greeting" / "greeting.spl"
        member.write_bytes(b"# dirty fixture\n" + source)
        try:
            dirty = inspect("workspace-verify-dirty", "verify", "greeting", "--dev", expected=1)
            assert dirty["packages"][0]["status"] == "dirty" and dirty["packages"][0]["proof"] == "none"
        finally:
            member.write_bytes(source)
        inspect("workspace-verify-unknown", "verify", "unknown", "--dev", expected=1)
        assert (lock_file.read_bytes(), lock_file.stat().st_mtime_ns) == original_lock
    if options.snpm_cli:
        legacy_lock = project / "snpm-lock.sdn"
        sentinel = b"legacy lock fixture\n"
        legacy_lock.write_bytes(sentinel)
        unsupported = invoke(project, "unscoped-example", expected=1)
        assert "require @scope/name" in unsupported.stdout + unsupported.stderr
        assert legacy_lock.read_bytes() == sentinel
        scope = root / "scoped"
        scope.mkdir()
        repo = Path(__file__).resolve().parents[3]
        signed = subprocess.run([sys.executable, repo / "test/fixtures/pkg/signed_registry.py",
                                options.archive.resolve(strict=True), "--target", "x86_64-pc-windows-msvc",
                                "--offline-dir", scope / "snapshot"],
                                capture_output=True, text=True, check=True, timeout=45)
        fixture = json.loads(signed.stdout)
        exact = invoke(scope, "@ormastes/greeting@1.0.0", "--kind=library", "--registry=simple.fixture", "--json",
                       f"--registry-binding={fixture['binding']}", f"--toolchain-version={repo / 'release/version.sdn'}",
                       f"--registry-snapshot-dir={fixture['snapshot_directory']}")
        assert json.loads(exact.stdout) == {"status": "activated", "archive_sha256": fixture["archive_sha256"]}
        assert len(list((scope / "user-store").rglob("active.sdn"))) == 1
        payload_root = scope / "payload"
        payload_file = payload_root / "lib/greeting/greeting.spl"
        payload_file.parent.mkdir(parents=True)
        payload_file.write_bytes(source)
        plan = scope / "pack.sdn"
        plan.write_text(
            '{schema: simple-package-pack-plan/1, descriptor: {package: {schema: simple-package/1, '
            'registry: simple.fixture, name: "@ormastes/greeting", version: "1.0.0", kind: library}, '
            'archive: {format: simple-spk-archive/1, container: tar, compression: gzip}, '
            'artifact: {role: distribution}, platform: {host: x86_64-pc-windows-msvc, profile: release}, '
            'compatibility: {package_epoch: 3}}, entries: [{path: "lib/greeting/greeting.spl", mode: 420}]}',
            encoding="utf-8",
        )
        output = scope / "packed.spk"
        pack = subprocess.run([client, "snpm", "--json", "pack", f"--plan={plan}",
                               f"--payload-root={payload_root}", f"--output={output}"],
                              cwd=scope, capture_output=True, text=True, timeout=60, check=True)
        assert json.loads(pack.stdout)["status"] == "packed"
        with tarfile.open(output, "r:gz") as archive_contents:
            member = archive_contents.extractfile("lib/greeting/greeting.spl")
            assert member is not None and member.read() == source
    print(f"PASS {cli} JSON install and dry-run validation; fixture={root}")
    sys.exit(0)

old_style = root / "old-style"
old_style.mkdir()
(old_style / "simple.sdn").write_bytes(manifest)
legacy = b"version: 1\npackages:\n    greeting: '*'\n"
(old_style / "simple.lock").write_bytes(legacy)
assert json.loads(invoke(old_style, "--json", "--dry-run").stdout)["count"] == 2
assert not (old_style / "simple_modules").exists() and not (old_style / "package.lock.sdn").exists()
missing = invoke(old_style, "--frozen", expected=1)
assert "requires package.lock.sdn" in missing.stdout + missing.stderr
receipt = json.loads(invoke(old_style, "--json").stdout)
assert receipt == {"status": "ok", "dry_run": False, "frozen": False,
                   "count": 2, "dependencies": ["greeting", "greeting-dev"]}
for name in receipt["dependencies"]:
    assert (old_style / "simple_modules" / name / "greeting.spl").read_bytes() == source
assert (old_style / "simple.lock").read_bytes() == legacy
lock = (old_style / "package.lock.sdn").read_bytes()
assert old_head.encode() in lock

# One view uses the new stable source binding and one uses the old cache origin.
legacy_view = old_style / "simple_modules/greeting-dev"
subprocess.run(["git", "-C", legacy_view, "config", "--local", "--unset", "simple.packageSource"],
               env=git_env, capture_output=True, check=True, timeout=30)
assert json.loads(invoke(old_style, "--json", "--frozen").stdout)["frozen"]
for name in receipt["dependencies"]:
    assert (old_style / "simple_modules" / name / "greeting.spl").read_bytes() == source
assert (old_style / "package.lock.sdn").read_bytes() == lock

(publisher / "greeting.spl").write_bytes(b'fn greeting() -> text:\n    "new publisher commit"\n')
assert commit("Move branch") != old_head
frozen = root / "frozen"
frozen.mkdir()
(frozen / "simple.sdn").write_bytes(manifest)
(frozen / "package.lock.sdn").write_bytes(lock)
assert json.loads(invoke(frozen, "--json", "--frozen").stdout)["frozen"]
assert (frozen / "simple_modules/greeting/greeting.spl").read_bytes() == source
assert (frozen / "package.lock.sdn").read_bytes() == lock

interface = root / "interface"
interface.mkdir()
(interface / "simple.sdn").write_bytes(b'project:\n    dependencies:\n        - kind: plugin\n          requires: ["example ^1.0"]\n')
refused = invoke(interface, "--json", expected=1)
assert "requires a 'dependencies' mapping" in refused.stdout + refused.stderr
assert not (interface / "simple_modules").exists() and not (interface / "package.lock.sdn").exists()
scope = root / "scoped"
scope.mkdir()
repo = Path(__file__).resolve().parents[3]
archive = options.archive.resolve(strict=True)
signed = subprocess.run([sys.executable, repo / "test/fixtures/pkg/signed_registry.py", archive,
                         "--target", "x86_64-pc-windows-msvc", "--offline-dir", scope / "snapshot"],
                        capture_output=True, text=True, check=True, timeout=45)
fixture = json.loads(signed.stdout)
exact = invoke(scope, "@ormastes/greeting@1.0.0", "--kind=library", "--registry=simple.fixture",
               "--json", f"--registry-binding={fixture['binding']}", f"--toolchain-version={repo / 'release/version.sdn'}",
               f"--registry-snapshot-dir={fixture['snapshot_directory']}")
assert json.loads(exact.stdout) == {"status": "activated", "archive_sha256": fixture["archive_sha256"]}
assert len(list((scope / "user-store").rglob("active.sdn"))) == 1
print(f"PASS actual legacy installs, dev dependency selection, frozen replay, JSON and interface refusal; fixture={root}")
