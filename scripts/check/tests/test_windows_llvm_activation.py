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

    def activate(self, path=os.defpath, expected_target="windows-gnu", **overrides):
        env = dict(PATH=path, HOME=str(self.home), SIMPLE_LLVM_WIN_ROOT_23=str(self.msvc),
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
        self.assertEqual(result.stdout.splitlines(), [expected_target, cc, cc])

    def test_native_override_is_one_path_entry(self):
        self.mingw = self.mingw.rename(self.home / "LLVM MinGW")
        self.activate(SIMPLE_LLVM_MINGW_ROOT="D:/LLVM MinGW")

    def test_secondary_override(self):
        self.mingw = self.mingw.rename(self.home / "secondary")
        self.activate(LLVM_MINGW_ROOT="D:/LLVM MinGW")

    def test_newer_incomplete_install_does_not_hide_clang(self):
        (self.mingw.parent / "llvm-mingw-20261201-ucrt-x86_64/bin").mkdir(parents=True)
        self.activate()

    def test_platform_root_outside_home(self):
        self.mingw = self.mingw.rename(self.home / "LLVM MinGW")
        self.activate(SIMPLE_MINGW_ROOT="D:/LLVM MinGW")

    def test_llvm_override_outranks_platform_root(self):
        self.mingw = self.mingw.rename(self.home / "custom")
        self.activate(LLVM_MINGW_ROOT=str(self.mingw), SIMPLE_MINGW_ROOT=str(self.msvc))

    def test_path_only_mingw_with_spaces(self):
        self.mingw = self.mingw.rename(self.home / "custom toolchain")
        bindir = self.mingw / "bin"
        for driver in ("i686-w64-mingw32-clang.exe", "x86_64-w64-mingw32-clang"):
            with self.subTest(driver=driver):
                marker = bindir / driver
                marker.symlink_to("clang")
                try:
                    self.activate(path=f"{self.msvc}/bin:{bindir}:{os.defpath}")
                finally:
                    marker.unlink()

    def test_unrelated_clang_on_path_is_not_promoted(self):
        self.mingw = self.mingw.rename(self.home / "other")
        bindir = self.mingw / "bin"
        (bindir / "i686-w64-mingw32-clang").symlink_to("clang")
        (bindir / "clang").write_text("#!/bin/sh\necho x86_64-linux-gnu\n")
        self.activate(path=f"{bindir}:{os.defpath}", expected_target="windows-msvc")


if __name__ == "__main__":
    unittest.main()
