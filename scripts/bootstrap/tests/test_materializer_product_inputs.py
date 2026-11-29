"""Real Windows Git aliases; validates materialization, never compiler admission."""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[3]
BASH = Path("C:/Program Files/Git/usr/bin/bash.exe")
PERL = Path("C:/Program Files/Git/usr/bin/perl.exe")


def posix(path):
    return "/" + path.drive[0].lower() + path.as_posix()[2:]


@unittest.skipUnless(os.name == "nt" and BASH.is_file() and PERL.is_file(), "requires native Windows Git Bash")
class ProductMaterializer(unittest.TestCase):
    def command(self, argv, cwd):
        evidence = ROOT / "build/materializer-product-tests"
        evidence.mkdir(parents=True, exist_ok=True)
        logs = Path(tempfile.mkdtemp(prefix=self._testMethodName + "-", dir=evidence))
        command = [str(item) for item in argv]
        (logs / "command.txt").write_text("\n".join(command) + "\n", encoding="utf-8")
        environment = os.environ.copy()
        # Direct MSYS bash avoids the launcher descendant, and needs the same
        # POSIX tools/host identity normally installed by Git Bash startup.
        environment["PATH"] = str(BASH.parent) + os.pathsep + str(BASH.parents[2] / "mingw64/bin") + os.pathsep + environment["PATH"]
        environment["MSYSTEM"] = "MINGW64"
        with (logs / "stdout.log").open("wb") as stdout, (logs / "stderr.log").open("wb") as stderr:
            process = subprocess.Popen(command, cwd=cwd, stdout=stdout, stderr=stderr, env=environment)
            try:
                process.wait(timeout=300)
            except subprocess.TimeoutExpired:
                # The direct child is still alive, so its PID cannot have been
                # reused. Kill only that owned tree; no inherited PIPE wait.
                with (logs / "cleanup.log").open("wb") as cleanup:
                    subprocess.run(["taskkill", "/PID", str(process.pid), "/T", "/F"],
                                   stdout=cleanup, stderr=subprocess.STDOUT, timeout=30)
                process.wait(timeout=10)
                self.fail(f"materializer fixture timed out after 300 seconds; evidence: {logs}")
        return subprocess.CompletedProcess(command, process.returncode,
                                           (logs / "stdout.log").read_bytes(), (logs / "stderr.log").read_bytes())

    def git(self, root, *argv, payload=None):
        result = subprocess.run(["git", *argv], cwd=root, input=payload, capture_output=True, timeout=30)
        self.assertEqual(result.returncode, 0, result.stderr.decode(errors="replace"))
        return result.stdout.strip().decode()

    def fixture(self):
        temporary = tempfile.TemporaryDirectory(prefix="product materializer ")
        self.addCleanup(temporary.cleanup)
        root = Path(temporary.name)
        files = {"src/app/main.spl": b'fn main():\n    print "fixture"\n',
                 ".agents/command.md": b"outside product fixture\n",
                 "src/lib/alias.spl": b"../app/main.spl",
                 ".claude/commands/alias.md": b"../../.agents/command.md",
                 ".gitignore": b"/build/\n"}
        for relative, body in files.items():
            path = root / relative
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(body)
        self.git(root, "init", "-q")
        self.git(root, "config", "core.symlinks", "false")
        self.git(root, "add", ".")
        for relative in ("src/lib/alias.spl", ".claude/commands/alias.md"):
            blob = self.git(root, "hash-object", "-w", "--stdin", payload=files[relative])
            self.git(root, "update-index", "--add", "--cacheinfo", "120000," + blob + "," + relative)
        self.git(root, "-c", "core.hooksPath=NUL", "-c", "user.name=Fixture", "-c",
                 "user.email=fixture@example.invalid", "commit", "-qm", "fixture")
        return root, files

    def materialize(self, root, scoped, receipt="materialized.sdn"):
        script = ROOT / "scripts/setup/materialize-symlinks-windows.shs"
        argv = [BASH, posix(script), "--receipt", posix(root / "build/bootstrap" / receipt)]
        if scoped:
            argv.append("--product-inputs-only")
        argv.append(posix(root))
        return self.command(argv, root)

    def test_default_still_materializes_product_and_outside_alias(self):
        root, files = self.fixture()
        result = self.materialize(root, False)
        self.assertEqual(result.returncode, 0, result.stderr.decode(errors="replace"))
        self.assertEqual((root / "src/lib/alias.spl").read_bytes(), files["src/app/main.spl"])
        self.assertEqual((root / ".claude/commands/alias.md").read_bytes(), files[".agents/command.md"])
        receipt = (root / "build/bootstrap/materialized.sdn").read_text()
        self.assertIn("tracked_mode120000=2\n", receipt)
        self.assertIn("created=2\n", receipt)

    def test_product_scope_preserves_outside_placeholder_and_rejects_tamper(self):
        root, files = self.fixture()
        result = self.materialize(root, True)
        self.assertEqual(result.returncode, 0, result.stderr.decode(errors="replace"))
        self.assertEqual((root / "src/lib/alias.spl").read_bytes(), files["src/app/main.spl"])
        self.assertEqual((root / ".claude/commands/alias.md").read_bytes(), files[".claude/commands/alias.md"])
        receipt = (root / "build/bootstrap/materialized.sdn").read_text()
        self.assertIn("tracked_mode120000=1\n", receipt)
        self.assertIn("created=1\n", receipt)
        library = (ROOT / "scripts/bootstrap/lib").as_posix()
        checked = self.command([PERL, "-I" + library, "-MBootstrapProductOverlay=verify_product_source",
                                "-e", "verify_product_source($ARGV[0]);", root.as_posix()], root)
        self.assertEqual(checked.returncode, 0, checked.stderr.decode(errors="replace"))
        # Replace rather than write the hardlink, preserving the original target.
        alias = root / "src/lib/alias.spl"
        alias.unlink()
        alias.write_bytes(b"tampered alias\n")
        refused = self.materialize(root, True, "tampered.sdn")
        self.assertNotEqual(refused.returncode, 0)
        self.assertFalse((root / "build/bootstrap/tampered.sdn").exists())
        self.assertEqual((root / "src/app/main.spl").read_bytes(), files["src/app/main.spl"])


if __name__ == "__main__":
    unittest.main()
