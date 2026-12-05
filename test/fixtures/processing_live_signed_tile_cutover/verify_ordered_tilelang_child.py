#!/usr/bin/env python3
"""Verify an ordered TileLang test envelope and an isolated loader inventory."""

import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile

PROVIDER = "test.tile-aot.tilelang"
TARGET = "linux-aarch64-cuda-sm121"
ABI_SHA = "89e7a9acba0978872eaaf6e3d832b580abe7ab0066e32a1b900bf28f35349a42"
LOADER = Path("/lib/ld-linux-aarch64.so.1")
MISSING_EXPORT = "rt_tile_aot_gemm_relu_submit_v1"
METADATA = (
    "schema", "provider_id", "target", "signer_key_id", "artifact_sha256",
    "canonical_source_tree_sha256", "exact_build_input_sha256", "compiler_artifact_sha256",
    "abi_registry_sha256", "verification_report_sha256", "symbol_count",
)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def file_sha(path):
    with path.open("rb") as data:
        return hashlib.file_digest(data, "sha256").hexdigest()


def verify_manifest(raw, sig, root, scratch):
    require(raw.endswith(b"\n") and b"\r" not in raw, "noncanonical manifest")
    require(len(sig) == 64, "invalid Ed25519 signature length")
    for name, data in (("manifest", raw), ("signature", sig), ("root.der", root)):
        (scratch / name).write_bytes(data)
    check = subprocess.run(
        ["openssl", "pkeyutl", "-verify", "-pubin", "-keyform", "DER", "-inkey", "root.der",
         "-rawin", "-in", "manifest", "-sigfile", "signature"],
        cwd=scratch, capture_output=True, timeout=15,
    )
    require(check.returncode == 0, "signed manifest verification failed")
    rows = raw.decode("ascii").splitlines()
    fields = dict(row.split("\t", 1) for row in rows[:len(METADATA)])
    require(tuple(fields) == METADATA, "noncanonical manifest fields")
    require(fields["schema"] == "simple.sffi-evidence.v2", "unsupported signed evidence schema")
    require(fields["provider_id"] == PROVIDER and fields["target"] == TARGET, "child provider or target mismatch")
    require(fields["signer_key_id"] == "tile-relu-fixture", "unexpected fixture signer")
    return fields, rows[len(METADATA):]


def ordered_report(artifact, evidence):
    # Must match processing_tile_aot_ordered_report_digest_v1 for the
    # dynamically shaped TileLang wrapper and its signed ReLU capability.
    return f'''schema: "simple.processing.tile-aot-ordered-report.v1"
provider_sha256: "{sha(PROVIDER.encode())}"
target_sha256: "{sha(TARGET.encode())}"
artifact:
    sha256: "{artifact}"
abi_registry_sha256: "{ABI_SHA}"
evidence_sha256: "{evidence}"
operation: "f16-f16-f32-gemm-relu"
layout: "compact-row-major"
numerics: "ordered-f32-rne"
zero: "canonical-positive"
schedule: [1, 32, 1]
max_extents: [32768, 32768, 32768]
'''.encode()


def compare_inventory(addon, inventory, library_path):
    env = {key: value for key, value in os.environ.items() if not key.startswith("LD_")}
    env.update(LC_ALL="C", CUDA_VISIBLE_DEVICES="", LD_LIBRARY_PATH=library_path)
    dynamic = subprocess.check_output(["readelf", "-d", addon], env=env, text=True, timeout=15)
    direct = set(re.findall(r"\(NEEDED\)\s+Shared library:\s+\[([^\]]+)\]", dynamic))
    listing = subprocess.check_output([LOADER, "--list", addon], env=env, text=True, timeout=15)
    observed = {}
    for row in listing.splitlines():
        fields = row.split()
        if not fields or fields[0].startswith("(0x") or fields[0] == "linux-vdso.so.1":
            continue
        if len(fields) == 4 and fields[1] == "=>":
            soname, path = fields[0], Path(fields[2])
        else:
            require(len(fields) == 2, f"unrecognized loader row: {row}")
            path = Path(fields[0])
            soname = path.name
        require(path.is_absolute() and soname not in observed, f"unresolved or duplicate loader name: {soname}")
        observed[soname] = path.resolve(strict=True)
    rows = [row.split("\t") for row in inventory.decode("utf-8").splitlines()]
    expected_names = [row[0] for row in rows]
    require(expected_names == sorted(set(expected_names)), "noncanonical dependency inventory")
    require(set(expected_names) == set(observed) and direct <= observed.keys(), "dependency closure differs")
    for name, kind, path, digest in rows:
        require(kind == ("direct" if name in direct else "transitive"), f"dependency linkage differs: {name}")
        require(observed[name] == Path(path), f"dependency path differs: {name}")
        require(file_sha(observed[name]) == digest, f"dependency bytes differ: {name}")
    return len(rows)


def verify(args):
    require(os.uname().machine == "aarch64", "the fixture requires Linux AArch64")
    child = args.child.resolve(strict=True)
    root = args.trust_root.read_bytes()
    require(sha(root) == args.trust_root_sha256, "untrusted fixture root")
    require((child / "deployer.der").read_bytes() == root and (child / "deployer.pub").read_bytes() == root[12:],
            "child key differs from the pinned fixture root")
    addon = Path((child / "image.path").read_text().strip())
    require(addon.is_absolute() and addon.resolve(strict=True) == addon, "child image is not a canonical path")
    artifact = file_sha(addon)
    abi = (child / "abi.tsv").read_bytes()
    evidence = args.qualifying_report.read_bytes()
    report = (child / "report.sdn").read_bytes()
    inventory = args.inventory.read_bytes()
    require(artifact == args.artifact_sha256, "child artifact differs from the pinned artifact")
    require(sha(abi) == ABI_SHA, "unexpected Tile ABI registry")
    require(report == ordered_report(artifact, sha(evidence)), "ordered capability or evidence differs")
    require(evidence.splitlines().count(f'dependency_inventory_sha256: "{sha(inventory)}"'.encode()) == 1,
            "dependency inventory differs from signed evidence")
    abi_rows = ["symbol\t" + row.split(b":", 1)[0].decode("ascii") + "\t" + sha(row) for row in abi.splitlines()]
    with tempfile.TemporaryDirectory() as folder:
        manifests = [
            verify_manifest((child / f"{mode}.tsv").read_bytes(), (child / f"{mode}.sig").read_bytes(),
                            root, Path(folder))
            for mode in ("complete", "missing")
        ]
    complete, missing = manifests
    for fields, _ in manifests:
        require(fields["artifact_sha256"] == artifact and fields["abi_registry_sha256"] == ABI_SHA and
                fields["verification_report_sha256"] == sha(report), "manifest does not bind the exact child")
    require(complete[0] | {"symbol_count": "3"} == missing[0] and complete[0]["symbol_count"] == "4",
            "missing-export manifest has unrelated changes")
    require(complete[1] == abi_rows, "signed exports differ from ABI registry")
    require(missing[1] == [row for row in abi_rows if not row.startswith(f"symbol\t{MISSING_EXPORT}\t")],
            "negative manifest does not omit only ReLU submit")
    count = compare_inventory(addon, inventory, args.library_path)
    print(f"PASS ordered TileLang manifests, exact image and {count} resolved dependencies")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("child", type=Path)
    parser.add_argument("--trust-root", required=True, type=Path)
    parser.add_argument("--trust-root-sha256", required=True)
    parser.add_argument("--artifact-sha256", required=True)
    parser.add_argument("--qualifying-report", required=True, type=Path)
    parser.add_argument("--inventory", required=True, type=Path)
    parser.add_argument("--library-path", required=True)
    args = parser.parse_args()
    try:
        verify(args)
    except (OSError, ValueError, subprocess.SubprocessError) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
