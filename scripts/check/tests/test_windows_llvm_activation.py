"""Run the Windows shell activation with isolated compiler stand-ins on POSIX."""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest


@unittest.skipUnless(os.name == "posix", "POSIX shell fixture")
class WindowsLLVMActivation(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.home = Path(directory.name)
        self.msvc = self.home / "msvc"
        self.mingw = self.home / ".simple/toolchains/llvm-mingw-20260922-ucrt-x86_64"
        for root, name, message in (
            (self.msvc, "clang-cl.exe", "clang version 23.1.1"),
            (self.msvc, "clang", "windows-msvc"),
            (self.mingw, "clang", "windows-gnu"),
        ):
            driver = root / "bin" / name
            driver.parent.mkdir(parents=True, exist_ok=True)
            driver.write_text(f"#!/bin/sh\necho '{message}'\n")
            driver.chmod(0o755)

    def activate(self, **overrides):
        env = dict(PATH=os.defpath, HOME=str(self.home), SIMPLE_LLVM_WIN_ROOT_23=str(self.msvc),
                   FIXTURE_MINGW=str(self.mingw), **overrides)
        result = subprocess.run(["sh", "-ec", r"""
            host_os() { echo windows; }
            host_path_native() { echo "$1"; }
            host_path_posix() {
                case "$1" in
                    'D:/LLVM MinGW') echo "$FIXTURE_MINGW" ;;
                    *) echo "$1" ;;
                esac
            }
            . ./scripts/setup/llvm-toolchain-env.shs
            clang -dumpmachine
            echo "$CC"
            echo "$CC_x86_64_pc_windows_msvc"
        """], cwd=Path(__file__).parents[3], env=env, text=True, capture_output=True)
        self.assertEqual(result.returncode, 0, result.stderr)
        cc = str(self.msvc / "bin/clang-cl.exe")
        self.assertEqual(result.stdout.splitlines(), ["windows-gnu", cc, cc])

    def test_native_override_is_one_path_entry(self):
        self.mingw = self.mingw.rename(self.home / "LLVM MinGW")
        self.activate(SIMPLE_LLVM_MINGW_ROOT="D:/LLVM MinGW")

    def test_secondary_override(self):
        self.mingw = self.mingw.rename(self.home / "secondary")
        self.activate(LLVM_MINGW_ROOT="D:/LLVM MinGW")

    def test_newer_incomplete_install_does_not_hide_clang(self):
        (self.mingw.parent / "llvm-mingw-20261201-ucrt-x86_64/bin").mkdir(parents=True)
        self.activate()


if __name__ == "__main__":
    unittest.main()
