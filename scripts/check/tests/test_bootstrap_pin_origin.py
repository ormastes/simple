"""Real Git metadata regression; no submodule fetch, compiler or native build."""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[3]
OWNER = ROOT / "scripts/bootstrap/bootstrap-pin-archive.shs"


class PinOriginContract(unittest.TestCase):
    def test_relative_gitlink_origin_and_immutable_pin_boundaries(self):
        bash = Path("C:/Program Files/Git/bin/bash.exe") if os.name == "nt" else Path(shutil.which("bash") or "")
        self.assertTrue(bash.is_file(), "installed Bash is required for canonical owner")
        with tempfile.TemporaryDirectory(prefix="bootstrap-pin-origin-") as temporary:
            base = Path(temporary).resolve()
            self.assertEqual(base.parent, Path(tempfile.gettempdir()).resolve())
            self.assertFalse(base.is_symlink())
            host = base / "host with spaces"
            host.mkdir()

            def git(*arguments):
                result = subprocess.run(["git", "-C", str(host), *arguments], capture_output=True, text=True, timeout=60)
                self.assertEqual(result.returncode, 0, "Git fixture operation failed: " + arguments[0])
                return result.stdout.strip()

            def invoke(parent, expected=0):
                result = subprocess.run([str(bash), OWNER.as_posix(), host.as_posix(), "HEAD", parent.as_posix()],
                                        capture_output=True, text=True, timeout=120)
                self.assertEqual(result.returncode, expected, "canonical pin boundary returned wrong status")
                return result

            git("init", "-q")
            git("config", "user.email", "fixture@example.invalid")
            git("config", "user.name", "Fixture")
            git("config", "core.symlinks", "true")
            git("remote", "add", "origin", "https://github.com/fixture/simple.git")
            modules = b'[submodule ".spipe/spipe"]\n\tpath = .spipe/spipe\n\turl = ../Spipe.git\n'
            (host / ".gitmodules").write_bytes(modules)
            git("add", ".gitmodules")
            git("update-index", "--add", "--cacheinfo", "160000," + "a" * 40 + ",.spipe/spipe")
            git("commit", "-qm", "record relative gitlink")
            revision = git("rev-parse", "HEAD")
            gitlink = git("ls-tree", "HEAD", ".spipe/spipe")
            parent = base / "pins"
            result = invoke(parent)
            pin = Path(result.stdout.strip()).resolve()

            def pinned(*arguments):
                result = subprocess.run(["git", "-C", str(pin), *arguments], capture_output=True, text=True, timeout=60)
                self.assertEqual(result.returncode, 0, "pinned Git operation failed: " + arguments[0])
                return result.stdout.strip()

            alternates_file = pin / ".git/objects/info/alternates"
            alternates = alternates_file.read_bytes()
            self.assertEqual(Path(alternates.decode().strip()).resolve(), (host / ".git/objects").resolve())
            self.assertEqual(pinned("remote", "get-url", "origin"), "https://github.com/fixture/simple.git")
            self.assertEqual(pinned("rev-parse", "HEAD"), revision)
            self.assertEqual(pinned("ls-tree", "HEAD", ".spipe/spipe"), gitlink)
            self.assertEqual(pinned("show", "HEAD:.gitmodules"), modules.decode().strip())
            pinned("submodule", "init", "--", ".spipe/spipe")
            self.assertEqual(pinned("config", "--get", "submodule..spipe/spipe.url"), "https://github.com/fixture/Spipe.git")
            invoke(parent)  # Valid reuse keeps both source identity and object borrowing.
            self.assertEqual(alternates_file.read_bytes(), alternates)

            pinned("remote", "set-url", "origin", "https://github.com/unrelated/simple.git")
            refused = invoke(parent, 2)
            self.assertIn("existing source pin origin differs", refused.stderr)
            self.assertEqual(pinned("remote", "get-url", "origin"), "https://github.com/unrelated/simple.git")
            self.assertEqual(pinned("rev-parse", "HEAD"), revision)
            self.assertEqual(alternates_file.read_bytes(), alternates)

            # Standard SSH spelling is metadata, not an embedded password.
            git("remote", "set-url", "origin", "git@github.com:fixture/simple.git")
            pinned("remote", "set-url", "origin", "git@github.com:fixture/simple.git")
            invoke(parent)
            self.assertEqual(pinned("remote", "get-url", "origin"), "git@github.com:fixture/simple.git")

            git("remote", "remove", "origin")
            local_result = invoke(base / "originless")
            local_pin = Path(local_result.stdout.strip())
            local_head = subprocess.run(["git", "-C", str(local_pin), "rev-parse", "HEAD"],
                                        capture_output=True, text=True, timeout=60)
            self.assertEqual(local_head.returncode, 0)
            self.assertEqual(local_head.stdout.strip(), revision)

            for url in ("https://fixture-token@github.com/fixture/simple.git",
                        "ssh://fixture-user:fixture-password@github.com/fixture/simple.git"):
                git("config", "remote.origin.url", url)
                credential_parent = base / "credential-refused"
                rejected = invoke(credential_parent, 2)
                self.assertIn("credential-bearing host origin", rejected.stderr)
                self.assertNotIn(url, rejected.stdout + rejected.stderr)
                self.assertNotIn("fixture-token", rejected.stdout + rejected.stderr)
                self.assertNotIn("fixture-password", rejected.stdout + rejected.stderr)
                self.assertFalse(credential_parent.exists())


if __name__ == "__main__":
    unittest.main()
