"""Verify native streamed package writers with independent gzip/tar/hash readers."""

import argparse
import gzip
import hashlib
import json
from pathlib import Path
import subprocess
import tarfile
import tempfile

from signed_registry import sdn


def digest_stream(stream):
    digest = hashlib.sha256()
    length = 0
    while chunk := stream.read(65536):
        digest.update(chunk)
        length += len(chunk)
    return digest.hexdigest(), length


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--target", required=True)
    parser.add_argument("--temp-parent", type=Path)
    parser.add_argument("--payload-bytes", type=int, default=17 * 1024 * 1024 + 29)
    parser.add_argument("--compression", choices=("stored", "fixed"), default="stored")
    args = parser.parse_args()
    binary = args.binary.resolve(strict=True)
    if args.payload_bytes < 1:
        parser.error("payload byte count must be positive")
    if args.compression == "fixed" and args.payload_bytes < 65536:
        parser.error("verify at least one compressible and one fallback block")

    root = Path(tempfile.mkdtemp(prefix="pkg-stream-pack-", dir=args.temp_parent)).resolve()
    payload = root / "payload"
    (payload / "lib").mkdir(parents=True)
    (payload / "share").mkdir()
    payload_path = "lib/payload.bin"
    empty_path = "share/empty"
    source = payload / payload_path
    with source.open("wb") as stream:
        for offset in range(0, args.payload_bytes, 65536):
            length = min(args.payload_bytes - offset, 65536)
            if args.compression == "fixed" and offset % 131072 == 0:
                stream.write((bytes(range(256)) * 256)[:length])
            else:
                stream.write(hashlib.shake_256(offset.to_bytes(8, "little")).digest(length))
    (payload / empty_path).touch()
    with source.open("rb") as stream:
        expected = digest_stream(stream)
    descriptor = {
        "package": {"schema": "simple-package/1", "registry": "simple.fixture",
                    "name": "@fixture/stream-pack", "version": "1.0.0", "kind": "library"},
        "archive": {"format": "simple-spk-archive/1", "container": "tar", "compression": "gzip"},
        "artifact": {"role": "distribution"},
        "platform": {"host": args.target, "profile": "release"},
        "compatibility": {"package_epoch": 3},
        "dependencies": [],
    }
    plan = root / "pack-plan.sdn"
    plan.write_text(sdn({"schema": "simple-package-pack-plan/1", "descriptor": descriptor,
                         "entries": [{"path": empty_path, "mode": 420},
                                     {"path": payload_path, "mode": 493}]}), encoding="ascii")
    def pack(output, log, *, release_sidecar=False):
        flags = ["--release-sidecar"] if release_sidecar else ["--json"]
        result = subprocess.run([str(binary), "pkg", "pack", f"--plan={plan}",
                                 f"--payload-root={payload}", f"--output={output}",
                                 f"--target={args.target}", f"--streaming-{args.compression}",
                                 *flags], cwd=root, capture_output=True, text=True, timeout=1200)
        (root / log).write_text(result.stdout + result.stderr, encoding="utf-8")
        if result.returncode != 0:
            raise RuntimeError(f"Native pack failed. Evidence saved in {root}")
        return result.stdout if release_sidecar else json.loads(result.stdout)

    output = root / "streamed.spk"
    receipt = pack(output, "native-pack.log", release_sidecar=args.compression == "fixed")
    with output.open("rb") as stream:
        archive_digest, archive_length = digest_stream(stream)
    if args.compression == "stored":
        assert receipt["status"] == "packed"
        assert (receipt["sha256"], receipt["length"]) == (archive_digest, archive_length)
    with gzip.open(output, "rb") as stream:
        _, tar_length = digest_stream(stream)
        assert tar_length >= expected[1] and tar_length % 512 == 0
    with tarfile.open(output, mode="r:gz") as archive:
        assert archive.getnames() == ["metadata/package.sdn", "metadata/integrity.sdn", payload_path, empty_path]
        assert archive.getmember(payload_path).mode == 0o755
        assert archive.getmember(empty_path).size == 0
        with archive.extractfile(payload_path) as stream:
            assert digest_stream(stream) == expected
        with archive.extractfile("metadata/integrity.sdn") as stream:
            assert expected[0].encode("ascii") in stream.read()
    assert not list(root.glob(".simple-package-output-*"))
    if args.compression == "fixed":
        assert archive_length < tar_length * 0.8
        sidecar = receipt.encode("ascii")
        assert archive_digest.encode("ascii") in sidecar
        assert f"length: {archive_length}".encode("ascii") in sidecar
        repeat = root / "repeat.spk"
        repeated = pack(repeat, "native-repeat.log")
        assert (repeated["status"], repeated["sha256"], repeated["length"]) == (
            "packed", archive_digest, archive_length)
        with repeat.open("rb") as stream:
            assert digest_stream(stream) == (archive_digest, archive_length)
    print(f"PASS native streamed {args.compression} pack, {expected[1]} payload bytes, "
          f"{archive_length} archive bytes, {archive_digest}, {root}")


if __name__ == "__main__":
    main()
