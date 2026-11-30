"""Independent package CLI regression for a signed dependency diamond."""

import argparse
from io import BytesIO
import gzip
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import tarfile
import tempfile
import time

arguments = argparse.ArgumentParser(description=__doc__)
arguments.add_argument("binary", type=Path, help="Native Simple package client")
arguments.add_argument("--target", required=True, help="Canonical execution host triple")
arguments.add_argument("--frozen-contract", action="store_true", help="Run the separate exact registry lock regression")
arguments.add_argument("--verify-members", action="store_true", help="Verify receipt-bound graph members and refuse a same-size change")
arguments.add_argument("--temp-parent", type=Path, help="Existing directory for retained diagnostic fixtures")
options = arguments.parse_args()
repo = Path(__file__).resolve().parents[3]
binary = options.binary.resolve(strict=True)
fixture_spec = importlib.util.spec_from_file_location("signed_fixture", repo / "test/fixtures/pkg/signed_registry.py")
fixture = importlib.util.module_from_spec(fixture_spec)
fixture_spec.loader.exec_module(fixture)
root = Path(tempfile.mkdtemp(prefix="pkg-graph-", dir=options.temp_parent)).resolve()
store = root / "store"
store.mkdir()
origin = "https://registry.example.invalid"
registry = "simple.fixture"
host = options.target
root_name = "@ormastes/greeting"
names = [root_name, "@ormastes/branch-a", "@ormastes/branch-b", "@ormastes/core"]
def sha(data):
    return hashlib.sha256(data).hexdigest()


def encode(value):
    return (fixture.sdn(value) + "\n").encode("ascii")

def dep(name):
    return dict(registry=registry, name=name, constraint=">=1.0.0 <2.0.0", kind="library", role="distribution")

edges = {names[0]: [dep(names[1]), dep(names[2])], names[1]: [dep(names[3])], names[2]: [dep(names[3])], names[3]: []}
excluded_host = "x86_64-unknown-linux-gnu" if host != "x86_64-unknown-linux-gnu" else "x86_64-pc-windows-msvc"
edges[root_name].append(dict(dep("@ormastes/other-host"), hosts=[excluded_host]))

def package_archive(name, version, dependencies):
    identity = dict(schema="simple-package/1", name=name, registry=registry, version=version, kind="library")
    descriptor = dict(package=identity, archive=dict(compression="gzip", container="tar", format="simple-spk-archive/1"),
                      artifact=dict(role="distribution"), platform=dict(host=host, profile="release"),
                      compatibility=dict(package_epoch=3), dependencies=dependencies)
    filename = f"lib/{name.split('/')[-1]}.txt"
    contents = f"{name}@{version}\n".encode("ascii")
    fields = (("metadata/package.sdn", encode(descriptor)),
              ("metadata/integrity.sdn", encode(dict(schema="simple-package-integrity/1", files={filename: sha(contents)}))),
              (filename, contents))
    stream = BytesIO()
    with tarfile.open(fileobj=stream, mode="w", format=tarfile.USTAR_FORMAT) as archive:
        for path, data in fields:
            info = tarfile.TarInfo(path)
            info.size = len(data)
            info.mode = 0o644
            archive.addfile(info, BytesIO(data))
    return gzip.compress(stream.getvalue(), mtime=0)

signing_directory = tempfile.TemporaryDirectory(prefix="keys-", dir=root)

def role_key(role):
    key = Path(signing_directory.name) / f"{role}.pem"
    fixture.openssl("genpkey", "-algorithm", "ED25519", "-out", key)
    public = fixture.openssl("pkey", "-in", key, "-pubout", "-outform", "DER")[-32:]
    return key, public.hex()

snapshot_key, snapshot_public = role_key("snapshot")
shard_key, shard_public = role_key("shard")

def sign(key, source, signature):
    fixture.openssl("pkeyutl", "-sign", "-rawin", "-inkey", key, "-in", source, "-out", signature)
    assert signature.stat().st_size == 64

def publication(generation, revision=1, newer=False, corrupt=False, denied=False, leaf_version=None,
                deny_version="1.1.0", missing_new_sidecar=False):
    directory = root / f"snapshot-{generation}"
    objects = directory / "objects/sha256"
    objects.mkdir(parents=True)
    def metadata(value):
        data = encode(value)
        identity = sha(data)
        (objects / f"{identity}.sdn").write_bytes(data)
        return identity, len(data)
    now = int(time.time())
    common = dict(registry=registry, generation=generation, policy_revision=revision,
                  issued_unix_seconds=now, expires_unix_seconds=now + 900)
    policy_entries = [dict(kind="version", subject=names[3], version=deny_version, reason="fixture-deny")] if denied else []
    policy, policy_size = metadata(dict(registry=registry, schema="simple-registry-policy/1",
                                    revision=revision, expires_unix_seconds=now + 900, install_denials=policy_entries))
    rows = {}
    versions = [(name, "1.0.0") for name in names] + ([(names[3], "1.1.0")] if newer else [])
    if leaf_version is not None:
        versions = [(root_name, leaf_version)]
    for name, version in versions:
        dependencies = edges[name] if leaf_version is None else []
        payload = package_archive(name, version, dependencies)
        digest = sha(payload)
        (objects / f"{digest}.spk").write_bytes(payload[:-1] + bytes([payload[-1] ^ 1]) if corrupt and version == "1.1.0" else payload)
        identity = dict(name=name, registry=registry, kind="library", version=version)
        artifact = dict(sha256=digest, length=len(payload), artifact=dict(role="distribution"), platform=dict(host=host, profile="release"),
                        compatibility=dict(package_epoch=3))
        sidecar, length = metadata(dict(package=identity, schema="simple-registry-release/1", dependencies=dependencies, artifacts=[artifact]))
        if missing_new_sidecar and name == names[3] and version == "1.1.0":
            (objects / f"{sidecar}.sdn").unlink()
        releases = rows.setdefault(sha(name.encode("ascii"))[:2], [])
        releases.append(dict(package=identity, publisher_id="fixture-greeting-publisher", sha256=sidecar, length=length,
                             locations={digest: dict(https=f"{origin}/{digest}.spk", length=len(payload))}))
    shards = {}
    for shard, releases in rows.items():
        digest, _ = metadata(dict(common, schema="simple-registry-release-shard/1", shard=shard, releases=releases))
        sign(shard_key, objects / f"{digest}.sdn", objects / f"{digest}.ed25519")
        shards[shard] = digest
    assert len(shards) == (4 if leaf_version is None else 1)
    source = directory / "snapshot.sdn"
    source.write_bytes(encode(dict(common, schema="simple-registry-snapshot/1", policy=dict(sha256=policy, length=policy_size), shards=shards)))
    sign(snapshot_key, source, directory / "snapshot.ed25519")
    fixture.write_binding(directory / "binding.sdn", origin, "127.0.0.1", snapshot_public, shard_public)
    return directory

def install(directory, status, expected=None, version="1.0.0", *, registry_lock=None, frozen=False,
            storage=store):
    args = [binary, "pkg", "install", root_name + "@" + version, "--kind=library", "--registry=simple.fixture",
            f"--registry-binding={directory / 'binding.sdn'}", f"--toolchain-version={repo / 'release/version.sdn'}",
            f"--registry-snapshot-dir={directory}"]
    if registry_lock is not None:
        args.append(f"--registry-lock={registry_lock}")
    if frozen:
        args.append("--frozen")
    storage.mkdir(exist_ok=True)
    env = dict(os.environ, SIMPLE_USER_STORAGE_ROOT=str(storage), SIMPLE_WORKTREE_STORAGE_ROOT=str(root / "worktree"))
    child = subprocess.run(args, cwd=root, env=env, capture_output=True, text=True, timeout=90)
    print(f"{directory.name}: {child.returncode}\n{child.stdout}{child.stderr}", flush=True)
    assert child.returncode == status
    if expected:
        assert expected in child.stdout + child.stderr

def verify_frozen_graph():
    lock = root / "registry.lock.sdn"
    initial_snapshot = publication(1)
    install(initial_snapshot, 1, "requires an existing registry lock", registry_lock=lock, frozen=True)
    assert not lock.exists() and not list(store.rglob("active.sdn"))
    install(initial_snapshot, 0, "status: activated", registry_lock=lock)
    locked = lock.read_bytes(), lock.stat().st_mtime_ns
    assert b"simple-registry-graph-lock/1" in locked[0] and b"@ormastes/core" in locked[0]

    cold = root / "cold"
    newer_snapshot = publication(2, newer=True, missing_new_sidecar=True)
    install(newer_snapshot, 0, "status: activated", registry_lock=lock, frozen=True, storage=cold)
    payloads = list(cold.rglob("core.txt"))
    assert len(payloads) == 1 and payloads[0].read_bytes() == b"@ormastes/core@1.0.0\n"
    pointers = list(cold.rglob("active.sdn"))
    assert len(pointers) == 1
    before = pointers[0].read_bytes(), pointers[0].stat().st_mtime_ns
    stages = set(cold.rglob(".simple-package-stage-*"))
    install(newer_snapshot, 0, "already_active", registry_lock=lock, storage=cold)
    assert (pointers[0].read_bytes(), pointers[0].stat().st_mtime_ns) == before
    assert set(cold.rglob(".simple-package-stage-*")) == stages

    wrong_inputs = root / "wrong-inputs"
    install(newer_snapshot, 1, "Graph lock inputs differ", version="1.0.1",
            registry_lock=lock, frozen=True, storage=wrong_inputs)
    assert not list(wrong_inputs.iterdir())
    changed_edges = root / "changed.lock.sdn"
    edited = locked[0].replace(b">=1.0.0 <2.0.0", b">=1.0.0 <3.0.0")
    assert edited != locked[0]
    changed_edges.write_bytes(edited)
    install(newer_snapshot, 1, "edges", registry_lock=changed_edges, frozen=True, storage=cold)
    assert (pointers[0].read_bytes(), pointers[0].stat().st_mtime_ns) == before
    assert set(cold.rglob(".simple-package-stage-*")) == stages
    denied_snapshot = publication(3, revision=2, newer=True, denied=True, deny_version="1.0.0")
    install(denied_snapshot, 1, "Registry policy denies this version", registry_lock=lock, frozen=True, storage=cold)
    assert (pointers[0].read_bytes(), pointers[0].stat().st_mtime_ns) == before
    assert set(cold.rglob(".simple-package-stage-*")) == stages
    assert (lock.read_bytes(), lock.stat().st_mtime_ns) == locked
    print(f"PASS frozen exact replay, no newer sidecar reads, input binding and current policy enforcement; fixture={root}")


if options.frozen_contract:
    verify_frozen_graph()
    signing_directory.cleanup()
    raise SystemExit(0)

install(publication(1, leaf_version="0.9.0"), 0, "status: activated", version="0.9.0")
pointers = list(store.rglob("active.sdn"))
assert len(pointers) == 1
pointer = pointers[0]
old_bytes = pointer.read_bytes()
assert b"simple-package-active/1" in old_bytes and b"0.9.0" in old_bytes
old_receipts = set(pointer.parent.glob(".simple-package-stage-*.sdn"))
assert len(old_receipts) == 1
first = publication(2)
install(first, 0, "status: activated")
assert list(store.rglob("active.sdn")) == [pointer]
initial = pointer.read_bytes(), pointer.stat().st_mtime_ns
assert b"simple-registry-graph-active/1" in initial[0]
assert old_receipts.issubset(set(pointer.parent.glob(".simple-package-stage-*.sdn")))
for name in names:
    payloads = list(store.rglob(name.split("/")[-1] + ".txt"))
    expected = f"{name}@1.0.0\n".encode("ascii")
    assert sum(blob.read_bytes() == expected for blob in payloads) == 1
if options.verify_members:
    verify_args = [str(binary), "pkg", "verify", root_name, f"--registry={registry}",
                   f"--generation-parent={pointer.parent}", "--json"]

    def verify_graph(label):
        result = subprocess.run(verify_args, cwd=root, capture_output=True, timeout=120)
        (root / f"{label}.log").write_bytes(result.stdout + result.stderr)
        return result, json.loads(result.stdout)

    result, result_report = verify_graph("verify-graph-members")
    assert result.returncode == 0, root
    assert result_report["status"] == "member_bytes_verified"
    assert result_report["packages"] == len(names)
    assert result_report["pointer_sha256"] == sha(initial[0])
    core, = store.rglob("core.txt")
    original = core.read_bytes()
    core.write_bytes(bytes([original[0] ^ 1]) + original[1:])
    try:
        result, result_report = verify_graph("verify-tampered-graph-member")
        assert result.returncode != 0 and "SHA-256 differs" in result_report["reason"], root
    finally:
        core.write_bytes(original)
    assert (pointer.read_bytes(), pointer.stat().st_mtime_ns) == initial
stages = set(store.rglob(".simple-package-stage-*"))
install(first, 0, "already_active")
assert (pointer.read_bytes(), pointer.stat().st_mtime_ns) == initial and set(store.rglob(".simple-package-stage-*")) == stages
install(publication(3, newer=True, corrupt=True), 1, "Package archive SHA-256 mismatch")
assert (pointer.read_bytes(), pointer.stat().st_mtime_ns) == initial and list(store.rglob("active.sdn")) == [pointer]
install(publication(4, revision=2, newer=True, denied=True), 0)
assert list(store.rglob("active.sdn")) == [pointer]
assert not any(b"@1.1.0" in member.read_bytes() for member in store.rglob("core.txt"))
install(publication(5, revision=2, denied=True, leaf_version="1.1.0"), 0, "status: activated", version="1.1.0")
assert list(store.rglob("active.sdn")) == [pointer] and b"simple-registry-graph-active/1" in pointer.read_bytes()
assert any(item.read_bytes() == b"@ormastes/greeting@1.1.0\n" for item in store.rglob("greeting.txt"))
signing_directory.cleanup()
print(f"PASS signed diamond, no-op, corrupt leaf rollback, denied release fallback and one leaf/graph authority; fixture={root}")
