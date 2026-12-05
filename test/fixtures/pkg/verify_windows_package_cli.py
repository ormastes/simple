"""Independent Windows behavior probes for package views and local publish preflight."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

arguments = argparse.ArgumentParser(description=__doc__)
arguments.add_argument("binary", type=Path, help="Native package CLI entrypoint")
arguments.add_argument("case", choices=("views", "publish"))
arguments.add_argument("--temp-parent", type=Path, help="Existing directory for retained fixture state")
options = arguments.parse_args()
client = options.binary.resolve(strict=True)
root = Path(tempfile.mkdtemp(prefix="verify pkg windows ", dir=options.temp_parent))


def invoke(project, *args, expected=0):
    env = dict(os.environ, SIMPLE_USER_STORAGE_ROOT=str(project / "store"),
               SIMPLE_WORKTREE_STORAGE_ROOT=str(project / "worktree-store"))
    child = subprocess.run([client, "pkg", *args], cwd=project, env=env, capture_output=True, text=True, timeout=60)
    print(f"{args[0]}: {child.returncode} {child.stdout}{child.stderr}", flush=True)
    assert child.returncode == expected
    return child.stdout


def manifest(project, alias, target):
    (project / "package.sdn").write_text(
        f'name: consumer\nversion: 1.0.0\ndependencies:\n  {alias}:\n    path: "{target.as_posix()}"\n',
        encoding="utf-8",
    )

if options.case == "views":
    project = root / "live project"
    old = root / "old publisher"
    new = root / "new publisher"
    for path in (project, old, new):
        path.mkdir()
    (old / "payload").write_bytes(b"old publisher bytes")
    (new / "payload").write_bytes(b"new publisher bytes")
    manifest(project, "example", old)
    assert json.loads(invoke(project, "install", "--json"))["total"] == 1
    view = project / "packages/example"
    assert (view / "payload").read_bytes() == b"old publisher bytes"
    (old / "payload").write_bytes(b"live old publisher")
    assert (view / "payload").read_bytes() == b"live old publisher"
    lock = (project / "package.lock.sdn").read_bytes()
    assert json.loads(invoke(project, "install", "--json", "--frozen"))["total"] == 1
    assert (project / "package.lock.sdn").read_bytes() == lock
    manifest(project, "example", new)
    assert json.loads(invoke(project, "install", "--json"))["total"] == 1
    assert (view / "payload").read_bytes() == b"new publisher bytes"
    invoke(project, "remove", "example")
    assert not view.exists()
    assert (old / "payload").read_bytes() == b"live old publisher"
    assert (new / "payload").read_bytes() == b"new publisher bytes"

    foreign = root / "foreign project"
    leaf = foreign / "packages/foreign"
    leaf.mkdir(parents=True)
    (leaf / "sentinel").write_bytes(b"foreign bytes")
    manifest(foreign, "foreign", old)
    original = (foreign / "package.sdn").read_bytes()
    invoke(foreign, "install", "--json", expected=1)
    assert (leaf / "sentinel").read_bytes() == b"foreign bytes"
    assert (foreign / "package.sdn").read_bytes() == original
    assert not (foreign / "package.lock.sdn").exists()
    print("PASS Windows live path create, repeat, update, remove, and unowned-directory refusal", flush=True)

elif options.case == "publish":
    preflight = root / "publication fixture"
    preflight.mkdir()
    archive = preflight / "published candidate.spk"
    sidecar = preflight / "release.sdn"
    plan = preflight / "pack-plan.sdn"
    payload_root = preflight / "payload"
    source = payload_root / "lib/greeting/greeting.spl"
    source.parent.mkdir(parents=True)
    source.write_bytes(b'fn greeting() -> text:\n    "hello"\n')
    plan.write_text(
        '{schema: simple-package-pack-plan/1, descriptor: {package: {schema: simple-package/1, '
        'registry: simple.fixture, name: "@ormastes/greeting", version: "1.0.0", kind: library}, '
        'archive: {format: simple-spk-archive/1, container: tar, compression: gzip}, '
        'artifact: {role: distribution}, platform: {host: x86_64-pc-windows-msvc, profile: release}, '
        'compatibility: {package_epoch: 3}, dependencies: []}, '
        'entries: [{path: "lib/greeting/greeting.spl", mode: 420}]}', encoding="utf-8",
    )
    sidecar.write_text(invoke(preflight, "pack", f"--plan={plan}",
                              f"--payload-root={payload_root}", f"--output={archive}",
                              "--target=x86_64-pc-windows-msvc", "--release-sidecar"),
                       encoding="utf-8", newline="\n")
    args = (f"--archive={archive}", f"--sidecar={sidecar}", "--registry=simple.fixture", "--package=@ormastes/greeting",
            "--version=1.0.0", "--kind=library")
    paths_before = {p.name: (p.stat().st_mtime_ns, p.read_bytes()) for p in preflight.iterdir() if p.is_file()}
    receipt = json.loads(invoke(preflight, "publish", "--dry-run", *args, "--json"))
    assert receipt["status"] == "validated"
    assert receipt["archive_sha256"] == hashlib.sha256(archive.read_bytes()).hexdigest()
    assert {p.name: (p.stat().st_mtime_ns, p.read_bytes()) for p in preflight.iterdir() if p.is_file()} == paths_before
    invoke(preflight, "publish", *args, "--json", expected=1)
    wrong = tuple("--version=1.0.1" if arg == "--version=1.0.0" else arg for arg in args)
    invoke(preflight, "publish", "--dry-run", *wrong, "--json", expected=1)
    proposal = preflight / "publication-request.sdn"
    preparation = ("--prepare-submission", *args, "--repository=https://github.com/ormastes/greeting",
        "--tag=v1.0.0", "--asset-url=https://github.com/ormastes/greeting/releases/download/v1.0.0/greeting.spk",
        f"--proposal-output={proposal}", "--json")
    prepared = json.loads(invoke(preflight, "publish", *preparation))
    assert prepared["status"] == "prepared" and prepared["reused"] is False
    assert len(prepared["request_id"]) == 64
    before = proposal.read_bytes(), proposal.stat().st_mtime_ns
    repeat = json.loads(invoke(preflight, "publish", *preparation))
    assert repeat["request_id"] == prepared["request_id"] and repeat["reused"] is True
    assert (proposal.read_bytes(), proposal.stat().st_mtime_ns) == before
    foreign = tuple(arg.replace("--asset-url=https://github.com/ormastes/", "--asset-url=https://github.com/foreign/") for arg in preparation)
    invoke(preflight, "publish", *foreign, expected=1)
    assert (proposal.read_bytes(), proposal.stat().st_mtime_ns) == before
    proposal.write_bytes(b"foreign existing data")
    invoke(preflight, "publish", *preparation, expected=1)
    assert proposal.read_bytes() == b"foreign existing data"
    print(f"PASS exact local preflight, wrong identity refusal and no mutation; fixture: {root}")
