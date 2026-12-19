"""Real private pin + unchanged NTFS authority; no compiler or network fetch."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import threading
import time
import unittest
import uuid


REPO = Path(__file__).resolve().parents[3]


def _resolve_git():
    env_git = os.environ.get("GIT_EXE")
    if env_git and Path(env_git).is_file():
        return env_git
    found = shutil.which("git")
    if found:
        return found
    for candidate in ("C:/dev/tool/Git/cmd/git.exe", "C:/Program Files/Git/cmd/git.exe"):
        if Path(candidate).is_file():
            return candidate
    return "git"


def _resolve_bash(git_exe):
    for env_var in ("BASH_EXE", "BOOTSTRAP_BASH"):
        env_bash = os.environ.get(env_var)
        if env_bash and Path(env_bash).is_file():
            return env_bash
    git_path = Path(git_exe)
    if git_path.is_file():
        resolved = git_path.resolve()
        for parent in (resolved.parents[1], *resolved.parents[2:3]):
            for rel in ("bin/bash.exe", "usr/bin/bash.exe"):
                candidate = parent / rel
                if candidate.is_file():
                    return candidate.as_posix()
    for candidate in (
        "C:/dev/tool/Git/bin/bash.exe",
        "C:/Program Files/Git/bin/bash.exe",
        "C:/dev/tool/Git/usr/bin/bash.exe",
        "C:/Program Files/Git/usr/bin/bash.exe",
    ):
        if Path(candidate).is_file():
            return candidate
    found = shutil.which("bash")
    if found and (os.name != "nt" or "system32" not in found.lower()):
        return found
    return "bash"


GIT = _resolve_git()
BASH = _resolve_bash(GIT)


@unittest.skipUnless(os.name == "nt", "requires the canonical Windows NTFS authority")
class PrivateWindowsGitlink(unittest.TestCase):
    def test_actual_private_owner_and_unchanged_consumer_controls(self):
        owner = REPO / "build/msvc-producer-controller/private-gitlink-fixture" / uuid.uuid4().hex
        owner.mkdir(parents=True)
        evidence, host, upstream = owner / "evidence", owner / "host", owner / "upstream"
        for path in (evidence, host, upstream, owner / "tmp"):
            path.mkdir()
        environment = dict(os.environ, GIT_LFS_SKIP_SMUDGE="1", TMPDIR=(owner / "tmp").as_posix(),
                           BOOTSTRAP_STAGE3_GIT_MAX_MILLISECONDS="60000")
        commands = 0

        def git(*args, cwd=host, data=None):
            result = subprocess.run([GIT, *args], cwd=cwd, env=environment, input=data,
                                    stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=60)
            self.assertEqual(result.returncode, 0, "Git fixture stage failed: " + args[0])
            return result.stdout

        def invoke(name, argv, cwd=host, timeout=120):
            nonlocal commands
            commands += 1
            with (evidence / (name + ".stdout")).open("wb") as stdout, (evidence / (name + ".stderr")).open("wb") as stderr:
                result = subprocess.run(argv, cwd=cwd, env=environment, stdin=subprocess.DEVNULL,
                                        stdout=stdout, stderr=stderr, timeout=timeout)
            return result.returncode, (evidence / (name + ".stderr")).read_text(errors="replace")

        revision = git("rev-parse", "HEAD", cwd=REPO).decode().strip()
        child_head = git("rev-parse", "HEAD:.spipe/spipe", cwd=REPO).decode().strip()
        common = Path(git("rev-parse", "--path-format=absolute", "--git-common-dir", cwd=REPO).decode().strip())
        module_source = common / "modules/.spipe/spipe"
        self.assertTrue(module_source.is_dir(), "checkout must contain the actual recorded SPipe objects")
        git("clone", "-q", "--bare", "--shared", module_source.as_posix(), (upstream / "Spipe.git").as_posix(), cwd=owner)
        git("init", "-q")
        for key, value in (("user.email", "fixture@invalid"), ("user.name", "Private owner fixture"),
                           ("core.autocrlf", "false"), ("core.symlinks", "true"),
                           ("core.hooksPath", "NUL"), ("commit.gpgsign", "false")):
            git("config", key, value)
        git("remote", "add", "origin", (upstream / "simple.git").as_posix())
        canonical = {}
        for relative in ("scripts/setup/materialize-symlinks-windows.shs", "scripts/setup/windows-materialized-pending-policy.tsv"):
            blob = git("show", revision + ":" + relative, cwd=REPO)
            destination = host / relative
            destination.parent.mkdir(parents=True, exist_ok=True)
            destination.write_bytes(blob)
            canonical[relative] = hashlib.sha256(blob).hexdigest()
        authority = owner / "authority.shs"
        authority.write_bytes(git("show", revision + ":scripts/check/lib/bootstrap-stage3/authority.shs", cwd=REPO))
        canonical["authority"] = hashlib.sha256(authority.read_bytes()).hexdigest()
        (host / "target.txt").write_text("owned target bytes\n")
        (host / "parent-link").write_text("target.txt")
        (host / ".gitmodules").write_text('[submodule ".spipe/spipe"]\n path = .spipe/spipe\n url = ../Spipe.git\n')
        git("add", "scripts", "target.txt", "parent-link", ".gitmodules")
        link_blob = git("hash-object", "-w", "--stdin", data=b"target.txt").decode().strip()
        git("update-index", "--cacheinfo", "120000," + link_blob + ",parent-link")
        git("update-index", "--add", "--cacheinfo", "160000," + child_head + ",.spipe/spipe")
        git("commit", "-qm", "private pin owner NTFS fixture")
        head = git("rev-parse", "HEAD").decode().strip()
        pin_owner = REPO / "scripts/bootstrap/bootstrap-pin-archive.shs"
        owner_hash = hashlib.sha256(pin_owner.read_bytes()).hexdigest()
        self.assertEqual(pin_owner.read_bytes(), git("show", revision + ":scripts/bootstrap/bootstrap-pin-archive.shs", cwd=REPO))
        pin_parent = owner / "pins"
        arguments = [BASH, pin_owner.as_posix(), host.as_posix(), head, pin_parent.as_posix(), "--private-windows-gitlink"]
        rc, error = invoke("prepare-private", arguments, timeout=180)
        self.assertEqual(rc, 0, error[-2000:])
        pin = Path((evidence / "prepare-private.stdout").read_text().strip())
        child = pin / ".spipe/spipe"
        self.assertEqual(git("rev-parse", "HEAD", cwd=pin).decode().strip(), head)
        self.assertEqual(git("write-tree", cwd=pin), git("rev-parse", "HEAD^{tree}", cwd=host))
        self.assertEqual(git("rev-parse", "HEAD", cwd=child).decode().strip(), child_head)
        for key in ("core.symlinks", "core.autocrlf"):
            self.assertEqual(git("config", "--local", key, cwd=child).strip(), b"false")
        self.assertEqual(git("config", "--local", "core.longpaths", cwd=child).strip(), b"true")
        self.assertFalse(git("status", "--porcelain=v1", "--untracked-files=all", cwd=child))
        # The unchanged product bootstrap command must now be a no-op on HEAD.
        git("submodule", "update", "--init", "--", ".spipe/spipe", cwd=pin)
        self.assertEqual(git("rev-parse", "HEAD", cwd=child).decode().strip(), child_head)
        self.assertFalse(git("status", "--porcelain=v1", "--untracked-files=all", cwd=child))
        prepared = (pin / ".git/private-windows-gitlink.sdn").read_bytes()
        rc, error = invoke("reject-published", arguments)
        self.assertEqual(rc, 2)
        self.assertIn("refuses an existing or published pin", error)
        self.assertEqual((pin / ".git/private-windows-gitlink.sdn").read_bytes(), prepared)
        (evidence / "private-windows-gitlink.sdn").write_bytes(prepared)
        git("config", "core.symlinks", "false")
        refused_parent = owner / "worktree-refused"
        rc, error = invoke("reject-worktree", [*arguments[:4], refused_parent.as_posix(), arguments[-1]])
        self.assertEqual(rc, 2)
        self.assertIn("requires a new shared clone", error)
        self.assertFalse(refused_parent.exists())
        git("config", "core.symlinks", "true")
        # An ambient URL must not supply credentials or cause a network fetch.
        poison = owner / "ambient.gitconfig"
        poison.write_text('[submodule ".spipe/spipe"]\n url = https://fixture-token@example.invalid/Spipe.git\n')
        previous_global = environment.get("GIT_CONFIG_GLOBAL")
        environment["GIT_CONFIG_GLOBAL"] = poison.as_posix()
        poison_parent = owner / "ambient-refused"
        try:
            rc, error = invoke("reject-ambient-url", [*arguments[:4], poison_parent.as_posix(), arguments[-1]])
        finally:
            if previous_global is None:
                environment.pop("GIT_CONFIG_GLOBAL")
            else:
                environment["GIT_CONFIG_GLOBAL"] = previous_global
        self.assertIn(rc, (0, 2))
        self.assertNotIn("fixture-token", error)
        if rc == 2:
            self.assertTrue("URL absent from owned local configuration" in error or "credential-bearing private Gitlink URL refused" in error)
            self.assertFalse((poison_parent / ("pinned-" + head[:12] + ".private-stage/.spipe/spipe/.git")).exists())
        else:
            safe_pin = Path((evidence / "reject-ambient-url.stdout").read_text().strip())
            actual_url = git("config", "--local", "--get", "remote.origin.url", cwd=safe_pin / ".spipe/spipe").decode().strip()
            self.assertEqual(Path(actual_url).resolve(), (upstream / "Spipe.git").resolve())
        # Create a competing destination AFTER initial freshness and clone.
        race_parent = owner / "race-pins"
        racing_destination = race_parent / ("pinned-" + head[:12])
        racing_stage = Path(str(racing_destination) + ".private-stage")
        race_errors = []

        def create_competing_destination():
            try:
                deadline = time.monotonic() + 180
                while not (racing_stage / ".spipe/spipe/.git/HEAD").is_file():
                    if time.monotonic() > deadline:
                        raise TimeoutError("private child clone did not reach race boundary")
                    time.sleep(0.005)
                racing_destination.mkdir()
                (racing_destination / "published-sentinel.txt").write_text("preserve competing destination")
            except Exception as failure:
                race_errors.append(str(failure))

        competing = threading.Thread(target=create_competing_destination, daemon=True)
        competing.start()
        rc, error = invoke("reject-publication-race", [*arguments[:4], race_parent.as_posix(), arguments[-1]], timeout=240)
        competing.join(timeout=5)
        self.assertFalse(competing.is_alive())
        self.assertFalse(race_errors, str(race_errors))
        self.assertEqual(rc, 2)
        self.assertIn("private pin publication refused", error)
        self.assertEqual((racing_destination / "published-sentinel.txt").read_text(), "preserve competing destination")
        self.assertTrue((racing_stage / ".bootstrap-pinned-sha").is_file())
        self.assertTrue((racing_stage / ".git/private-windows-gitlink.sdn").is_file())
        receipt = evidence / "materialized.env"
        rc, error = invoke("materialize", [BASH, "-c", 'exec bash "$1" --strict-missing --receipt "$(cygpath -au "$2")" --allow-receipt-root "$(cygpath -au "$3")" "$(cygpath -au "$4")"',
                                           "--", (pin / "scripts/setup/materialize-symlinks-windows.shs").as_posix(),
                                           receipt.as_posix(), evidence.as_posix(), pin.as_posix()])
        self.assertEqual(rc, 0, error[-2000:])
        wrapper = owner / "consume.shs"
        wrapper.write_bytes(b'set -eu\n. "$1"\nbootstrap_stage3_materialized_git_state "$(cygpath -au "$2")" "$(cygpath -au "$3")" "$(cygpath -au "$4")"\n')
        results = []

        def consume(name, accepted, diagnostic=""):
            rc, error = invoke(name, [BASH, wrapper.as_posix(), authority.as_posix(), pin.as_posix(),
                                     (evidence / (name + ".state")).as_posix(), receipt.as_posix()], cwd=pin)
            self.assertEqual(rc == 0, accepted, name + ": " + error[-2000:])
            if diagnostic:
                self.assertIn(diagnostic, error)
            results.append((name, rc))

        consume("private-owner-ordinary", True)
        for number, relative in enumerate((".codex/commands/dev.md", ".codex/commands/sp_dev.md")):
            path = child / relative
            self.assertFalse(path.is_symlink())
            original = path.read_bytes()
            path.unlink()
            os.symlink(original.decode().strip(), path)
            self.assertTrue(os.lstat(path).st_file_attributes & 0x400)
            self.assertFalse(git("status", "--porcelain=v1", "--untracked-files=all", cwd=child))
            consume("native-link-" + str(number), False, "path.unreceipted-reparse")
            path.unlink()
            path.write_bytes(original)
        untracked = child / "private-owner-untracked.txt"
        untracked.write_text("untracked")
        consume("untracked", False, "git.gitlink-dirty")
        untracked.unlink()
        link = child / ".codex/commands/dev.md"
        original = link.read_bytes()
        link.write_text("../skills/sp_dev/SKILL.md")
        consume("wrong-target", False, "git.gitlink-dirty")
        link.write_bytes(original)
        previous = git("rev-parse", child_head + "^", cwd=child).decode().strip()
        git("update-ref", "HEAD", previous, cwd=child)
        consume("wrong-head", False, "git.gitlink-head")
        git("update-ref", "HEAD", child_head, cwd=child)
        self.assertEqual(hashlib.sha256(pin_owner.read_bytes()).hexdigest(), owner_hash)
        fields = {"schema": "private-windows-gitlink-owner-fixture-v1", "source": revision,
                  "owner_sha256": owner_hash, "recorded_child": child_head, "parent_head": head,
                  "product_native_build": False, "network_fetch": False, "commands": commands}
        for number, (name, status) in enumerate(results):
            fields["case.%04d.name" % number], fields["case.%04d.exit" % number] = name, status
        for number, (name, digest) in enumerate(canonical.items()):
            fields["canonical.%04d.path" % number], fields["canonical.%04d.sha256" % number] = name, digest
        (evidence / "fixture-summary.sdn").write_text("".join(key + ": " + json.dumps(value) + "\n" for key, value in fields.items()))
        print("Retained real NTFS owner fixture: " + owner.as_posix(), flush=True)


if __name__ == "__main__":
    unittest.main()
