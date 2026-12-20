"""Match a selected BuildRunner input inventory to regular Git blobs."""
import hashlib
import os
from pathlib import Path
import re
import subprocess


def verify_git_inputs(checkout, revision, stage, inventory, git, git_sha, prefix="", *, require_head=False):
    """Check staged bytes before adding generated sources or non-Git tools.

    A nested checkout may supply its own revision and a staging path prefix.
    The caller selects only the inputs owned by that checkout.
    """
    if not re.fullmatch(r"[0-9a-f]{40}", revision) or not inventory:
        raise ValueError("expected an exact Git source commit and nonempty inventory")
    checkout = Path(checkout).resolve(strict=True)
    stage = Path(stage).resolve(strict=True)
    git = Path(git)
    env = {k: v for k, v in os.environ.items() if not k.upper().startswith("GIT_")}

    def query(*args):
        if not git.is_absolute() or git.is_symlink() or not git.is_file():
            raise ValueError("expected a regular Git executable")
        with git.open("rb") as stream:
            if hashlib.file_digest(stream, "sha256").hexdigest() != git_sha:
                raise ValueError("Git executable changed")
        return subprocess.run([git, "--no-replace-objects", "-C", checkout, *args],
                              env=env, stdout=subprocess.PIPE, check=True).stdout

    if Path(os.fsdecode(query("rev-parse", "--show-toplevel").rstrip(b"\r\n"))).resolve() != checkout:
        raise ValueError("source root is not a Git checkout root")
    if query("rev-parse", "--verify", revision + "^{commit}").strip() != revision.encode():
        raise ValueError("source commitment does not resolve")
    if require_head and query("rev-parse", "--verify", "HEAD").strip() != revision.encode():
        raise ValueError("checkout differs from source commit")

    wanted = {}
    for name in inventory:
        if not name.startswith(prefix) or "\\" in name or any(p in ("", ".", "..") for p in name.split("/")):
            raise ValueError(f"invalid inventory path: {name}")
        wanted[os.fsencode(name.removeprefix(prefix))] = name
    for row in query("ls-tree", "-rz", "--full-tree", revision).split(b"\0"):
        if not row:
            continue
        fields, relative = row.split(b"\t", 1)
        name = wanted.pop(relative, None)
        if name is None:
            continue
        mode, kind, oid = fields.split()
        path = stage / name
        if (kind != b"blob" or mode not in (b"100644", b"100755")
                or not path.is_file() or path.is_symlink() or path.resolve() != path):
            raise ValueError(f"expected regular Git input: {name}")
        with path.open("rb") as stream:
            digest = hashlib.sha1(usedforsecurity=False)
            digest.update(f"blob {os.fstat(stream.fileno()).st_size}\0".encode())
            while block := stream.read(1024 * 1024):
                digest.update(block)
        if digest.hexdigest().encode() != oid:
            raise ValueError(f"staged source differs from {revision}: {name}")
    if wanted:
        raise ValueError(f"inventory has no tracked source at {revision}: {next(iter(wanted.values()))}")
