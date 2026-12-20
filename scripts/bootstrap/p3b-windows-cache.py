"""Admit completed parser HIR entries into a fresh Windows P3b cache."""
import hashlib
import json

from pathlib import Path
import re
import stat
import subprocess
import sys


def regular(path, directory=False):
    info = path.lstat()
    kind = stat.S_ISDIR if directory else stat.S_ISREG
    if not kind(info.st_mode) or getattr(info, "st_file_attributes", 0) & 1024:
        raise ValueError(f"unexpected link or file type: {path}")


def git(source, *args):
    return subprocess.check_output(["git", "-C", source, *args]).decode().strip()


def legacy_matches(old, identity, producer_path):
    """Read the finalized v1 canonical-attempt receipt from its owning run."""
    run = old.parents[2]
    receipt = run / "receipt.json"
    regular(receipt)
    data = json.loads(receipt.read_bytes())
    if (data.get("schema") != "host-stage3-canonical-attempt-v1"
            or type(data.get("exit")) is not int
            or Path(data["build_root"]).resolve() / "phase3-b" / "cache" != old.resolve()
            or Path(data["source_path"]).resolve() != Path(identity["source"])):
        return False
    for field, key in (("source_revision", "revision"), ("source_tree", "tree"),
                       ("producer_sha256", "producer"), ("backend", "backend"),
                       ("target", "target"), ("link_mode", "link")):
        if data.get(field) != identity[key]:
            return False
    provenance = Path(producer_path).parent / "PROVENANCE.sdn"
    projection = run.parent / ("directory-symlink-projection-" + identity["revision"][:8] + ".json")
    launcher = run / "run-p3b-msvc.cmd"
    for file, field in ((provenance, "producer_provenance_sha256"),
                        (projection, "symlink_projection_sha256"), (launcher, "launcher_sha256")):
        regular(file)
        if hashlib.sha256(file.read_bytes()).hexdigest() != data.get(field):
            return False
    mapping = json.loads(projection.read_bytes())
    if mapping.get("source_revision") != identity["revision"] or not mapping.get("normal_git_tree_clean"):
        return False
    source = Path(identity["source"])
    for entry in mapping["native_directory_handle_identity"]:
        alias = source / entry["path"]
        if alias.resolve(strict=True) != (alias.parent / entry["relative_git_target"]).resolve(strict=True):
            return False
    lines = (run / "dry-run.log").read_text(errors="replace").splitlines()
    return ("WIN_CONFIG=" + identity["config"] in lines
            and "COMPILE_MODE=" + identity["mode"] in lines
            and data["native_mode"] == ("dynload" if identity["link"] == "dynlib" else "one-binary"))


def admit(destination, previous, source, producer, target, backend, link, mode, config, producer_path, build_root=None):
    destination = Path(destination)
    source = Path(source).resolve(strict=True)
    name = "p3b-cache-identity.sdn"
    identity = dict(schema=1, source=str(source), revision=git(source, "rev-parse", "HEAD"),
                    tree=git(source, "rev-parse", "HEAD^{tree}"), producer=producer,
                    target=target, backend=backend, link=link, mode=mode, config=config)
    clean = not git(source, "status", "--porcelain", "--untracked-files=normal", "--", "src")
    identity["clean"] = clean
    record = "".join(f"{key}: {json.dumps(value)}\n" for key, value in identity.items())
    if previous:
        old = Path(previous)
        for component in (old, *old.parents):
            regular(component, directory=True)
        fresh_root = Path(build_root) if build_root else destination
        if fresh_root.resolve().is_relative_to(old.resolve()):
            raise ValueError("fresh cache must be outside previous cache")
        if (old / name).exists():
            regular(old / name)
            matches = (old / name).read_text(encoding="utf-8") == record
        else:
            matches = legacy_matches(old, identity, producer_path)
        if not matches:
            raise ValueError("P3b cache identity mismatch")
        if not clean:
            raise ValueError("P3b cache continuation requires clean compiler sources")
        if build_root:
            fresh_root.mkdir(parents=True, exist_ok=False)
    destination.mkdir(parents=True, exist_ok=False)
    if previous:
        old_hir = old / "hir"
        if old_hir.exists() or old_hir.is_symlink():
            regular(old_hir, directory=True)
        hir = destination / "hir"
        hir.mkdir()
        count = 0
        rejected = 0
        for path in (old_hir.iterdir() if old_hir.exists() else ()):
            if not re.fullmatch(r"[0-9a-f]{64}\.parser-v4\.hir", path.name):
                continue
            regular(path)
            data = path.read_bytes()
            header, _, rest = data.partition(b"\n")
            checksum, _, body = rest.partition(b"\n")
            if (not header.startswith(b"spl-hircache-v4-parser ")
                    or b"frontend-exe=" + producer.encode() + b";" not in header
                    or checksum != b"C " + hashlib.sha256(body).hexdigest().encode()
                    or not body):
                rejected += 1
                continue
            (hir / path.name).write_bytes(data)
            count += 1
        print(f"P3b admitted {count} parser HIR entries, skipped {rejected} invalid entries")
    with (destination / name).open("x", encoding="utf-8") as receipt:
        receipt.write(record)


if __name__ == "__main__":
    try:
        admit(*sys.argv[1:])
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        sys.exit(f"ERROR: {error}")
