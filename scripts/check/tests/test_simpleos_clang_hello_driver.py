"""Exercise the ring-3 build's compiler selection without booting a guest."""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest


@unittest.skipUnless(os.name == "posix", "POSIX build script")
class ClangHelloDriver(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)
        for name in ("scripts/os/build_clang_hello_ring3.shs", "scripts/lib/host.shs"):
            dest = self.root / name
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(Path(__file__).parents[3] / name, dest)
        for name in ("examples/09_embedded/simpleos_hello_c/hello_fs.c",
                     "build/os/sysroot/share/simpleos/simpleos.ld",
                     "build/os/elfexec/fat32-fsexec.img"):
            dest = self.root / name
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_text("fixture")
        self.cross = self.root / "build/os/llvm/cross-x86_64-unknown-simpleos/bin"
        self.host = self.root / "host tools"
        self.host.mkdir()
        self.cross.mkdir(parents=True)
        for path, code in ((self.cross / "ld.lld", 90), (self.cross / "clang-20", 91),
                           (self.host / "clang-20", 92)):
            path.write_text(f'#!/bin/sh\necho "$@"\nexit {code}\n')
            path.chmod(0o755)

    def run_build(self, *directories):
        env = dict(PATH=os.pathsep.join(map(str, directories)), SIMPLE_BUILD_COMPILER="/bin/sh")
        return subprocess.run(["/bin/sh", "scripts/os/build_clang_hello_ring3.shs"],
                              cwd=self.root, env=env, capture_output=True, text=True)

    def test_skip_cross_driver_and_alias(self):
        alias = self.root / "alias"
        alias.mkdir()
        (alias / "clang-20").symlink_to(self.cross / "clang-20")
        result = self.run_build(self.cross, alias, self.host, os.defpath)
        self.assertEqual(result.returncode, 92, result.stderr)
        self.assertIn("--target=x86_64-unknown-simpleos", result.stdout)

    def test_only_cross_driver_fails_before_codegen(self):
        for tool in ("dirname", "mkdir", "rm"):
            (self.cross / tool).symlink_to(shutil.which(tool))
        result = self.run_build(self.cross)
        self.assertEqual(result.returncode, 1, result.stderr)
        self.assertIn("missing host clang-20", result.stderr)
