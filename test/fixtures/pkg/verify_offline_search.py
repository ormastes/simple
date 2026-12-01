"""Exercise signed offline search on metadata-only snapshots and an incomplete shard."""

import argparse
import json
import os
from pathlib import Path
import subprocess
import tempfile

import signed_registry as fixture


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("archive", type=Path)
    parser.add_argument("--target", required=True)
    parser.add_argument("--temp-parent", type=Path)
    args = parser.parse_args()
    binary = args.binary.resolve(strict=True)
    with args.archive.open("rb") as stream:
        archive = stream.read(1048577)
    if not 18 <= len(archive) <= 1048576:
        parser.error("expected a small local registry archive fixture")
    root = Path(tempfile.mkdtemp(prefix="pkg-offline-search-", dir=args.temp_parent)).resolve()
    origin = "https://registry.example.invalid"

    def publish(name, *, deny=False, incomplete=False):
        snapshot = root / name
        snapshot.mkdir()
        with tempfile.TemporaryDirectory(prefix="keys-", dir=root) as keys:
            routes, snapshot_key, shard_key = fixture.make_index(
                Path(keys), origin, archive, args.target, deny_package=deny)
        for route, (_, contents) in routes.items():
            if route.endswith(".spk") or (
                    incomplete and b"simple-registry-release-shard/1" in contents):
                continue
            destination = snapshot / route.removeprefix("/")
            destination.parent.mkdir(parents=True, exist_ok=True)
            destination.write_bytes(contents)
        fixture.write_binding(snapshot / "binding.sdn", origin, "127.0.0.1", snapshot_key, shard_key)
        assert not list(snapshot.rglob("*.spk"))
        return snapshot

    def search(snapshot, label, query, *options, failed=False):
        env = dict(os.environ,
                   SIMPLE_USER_STORAGE_ROOT=str(root / f"{snapshot.name}-store"),
                   SIMPLE_WORKTREE_STORAGE_ROOT=str(root / f"{snapshot.name}-state"))
        result = subprocess.run(
            [binary, "pkg", "search", query, f"--registry={fixture.REGISTRY}",
             f"--registry-binding={snapshot / 'binding.sdn'}",
             f"--registry-snapshot-dir={snapshot}", *options, "--json"],
            cwd=root, env=env, capture_output=True, timeout=120)
        (root / f"{label}.log").write_bytes(result.stdout + result.stderr)
        assert (result.returncode != 0) == failed, (label, root, result.returncode)
        report = json.loads(result.stdout)
        assert report["status"] == ("rejected" if failed else "ok"), (label, root)
        return report

    catalog = publish("catalog")
    matched, = search(catalog, "match", "GREETING", "--kind=library")["results"]
    assert matched["name"] == fixture.PACKAGE and matched["version"] == fixture.VERSION
    assert search(catalog, "wrong-kind", "greeting", "--kind=app")["results"] == []
    assert search(publish("denied", deny=True), "denied", "greeting")["results"] == []
    error = search(publish("incomplete", incomplete=True), "incomplete", "unmatched", failed=True)
    assert error["reason"]
    print(f"PASS native signed metadata-only search, moderation, and incomplete shard refusal, {root}")


if __name__ == "__main__":
    main()
