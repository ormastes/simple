"""Exercise the real recipe's argv with refusing command doubles, not a compiler.

No executable is built or admitted. The deliberate compiler refusal keeps the
test independent of a Simple runtime, LLVM, memory policy, and GitHub access.
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest


REPO = Path(__file__).resolve().parents[3]
ROOTS = [
    "src/compositions/kernel_llvm_cranelift", "src/compositions/cuda_disabled",
    "src/compositions/core_host_slim",
    "src/compiler", "src/app", "src/lib",
]


class NextPhaseSourceRoots(unittest.TestCase):
    def test_actual_recipe_preserves_complete_ordered_authority_across_phases(self):
        git_bash = Path("C:/Program Files/Git/bin/bash.exe")
        bash = str(git_bash) if git_bash.is_file() else shutil.which("bash")
        self.assertIsNotNone(bash, "Bash is required for the actual shell recipe")
        cases = [(platform, ".exe", phase) for platform in ("windows-x86_64", "windows-x86_64-msvc") for phase in (1, 2, 3, 4)]
        cases += [(platform, "", phase) for platform in ("linux-x86_64", "darwin-aarch64") for phase in (1, 2)]
        for platform, suffix, phase in cases:
            next_phase = min(phase + 1, 4)
            with self.subTest(platform=platform, phase=phase), tempfile.TemporaryDirectory(
                    prefix="next-phase-source-roots-") as temp:
                root = Path(temp).resolve()
                owner = root / "scripts/bootstrap"
                owner.mkdir(parents=True)
                shutil.copyfile(REPO / "scripts/bootstrap/build-next-phase-ci.shs",
                                owner / "build-next-phase-ci.shs")
                (owner / "resolve-bootstrap-compiler.shs").write_text(
                    '#!/bin/sh\nprintf "%s %s\\n" "$(pwd)/fixture-compiler" "' + str(phase) + '"\n',
                    encoding="utf-8", newline="\n")
                compiler = root / "fixture-compiler"
                compiler.write_text(
                    '#!/bin/sh\nprintf "%s\\n" "$@" > captured-argv\n'
                    'printf "%s\\n" "${SIMPLE_PARSE_SHARDING-unset}" > captured-policy\n'
                    'printf "%s\\n" "${SIMPLE_FILE_WORKERS-unset}" > captured-workers\n'
                    'exit 17\n', encoding="utf-8", newline="\n")
                compiler.chmod(0o755)
                env = dict(os.environ)
                # Test the recipe, not inherited interactive shell hooks or
                # unrelated sh wrappers elsewhere on a developer's PATH.
                for key in ("BASH_ENV", "ENV", "SHELLOPTS", "BASHOPTS"):
                    env.pop(key, None)
                if git_bash.is_file():
                    env["PATH"] = str(git_bash.parent.parent / "usr/bin") + os.pathsep + str(git_bash.parent)
                env["GITHUB_ENV"] = str(root / "github-env")
                env["GITHUB_OUTPUT"] = str(root / "github-output")
                result = subprocess.run(
                    [bash, "--noprofile", "--norc", "scripts/bootstrap/build-next-phase-ci.shs", platform, "3"],
                    cwd=root, env=env, stdin=subprocess.DEVNULL,
                    capture_output=True, text=True, timeout=60)
                self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
                args = (root / "captured-argv").read_text().splitlines()
                roots = [args[i + 1] for i, arg in enumerate(args) if arg == "--source"]
                self.assertEqual(roots, ROOTS)
                self.assertNotIn("src", roots)
                self.assertNotIn("src/os", roots)
                self.assertNotIn("src/plugins", roots)
                self.assertNotIn("src/os/smf", roots)
                self.assertEqual(args[0], "native-build")
                for flag, expected in (("--entry", "src/app/cli/main.spl"),
                                       ("--mode", "dynload"), ("--threads", "3"),
                                       ("--output", "build/bootstrap/stage" + str(next_phase) + "/simple" + suffix)):
                    self.assertEqual(args[args.index(flag) + 1], expected)
                cache = args[args.index("--cache-dir") + 1]
                self.assertTrue(cache.startswith("/") or
                                (len(cache) > 2 and cache[1:3] == ":/"), cache)
                self.assertTrue(cache.endswith("/build/ladder/cache/phase" + str(next_phase)), cache)
                self.assertIn("--entry-closure", args)
                self.assertIn("--low-memory", args)
                self.assertEqual((root / "captured-policy").read_text().strip(), "unset")
                self.assertEqual((root / "captured-workers").read_text().strip(), "1")
                self.assertFalse((root / "github-env").exists())
                self.assertFalse((root / "github-output").exists())
                self.assertFalse((root / ("build/bootstrap/stage" + str(next_phase) + "/simple" + suffix)).exists())

    def test_single_thread_sets_low_memory_worker_and_cache_cap(self):
        git_bash = Path("C:/Program Files/Git/bin/bash.exe")
        bash = str(git_bash) if git_bash.is_file() else shutil.which("bash")
        self.assertIsNotNone(bash, "Bash is required for the actual shell recipe")
        cases = [
            ("threads1-defaults", "1", {}, "1", "17179869184"),
            ("threads1-caller-override", "1",
             {"SIMPLE_FILE_WORKER_SINGLE_LOW_MEMORY": "0", "SIMPLE_CACHE_MAX_BYTES": "8589934592"},
             "0", "8589934592"),
            ("threads3-defaults", "3", {}, "unset", "17179869184"),
        ]
        for name, threads, extra_env, expected_single, expected_cache in cases:
            with self.subTest(case=name), tempfile.TemporaryDirectory(
                    prefix="next-phase-low-mem-") as temp:
                root = Path(temp).resolve()
                owner = root / "scripts/bootstrap"
                owner.mkdir(parents=True)
                shutil.copyfile(REPO / "scripts/bootstrap/build-next-phase-ci.shs",
                                owner / "build-next-phase-ci.shs")
                (owner / "resolve-bootstrap-compiler.shs").write_text(
                    '#!/bin/sh\nprintf "%s 1\\n" "$(pwd)/fixture-compiler"\n',
                    encoding="utf-8", newline="\n")
                compiler = root / "fixture-compiler"
                compiler.write_text(
                    '#!/bin/sh\n'
                    'printf "single=%s\\n" "${SIMPLE_FILE_WORKER_SINGLE_LOW_MEMORY-unset}" > captured-env\n'
                    'printf "cache=%s\\n" "${SIMPLE_CACHE_MAX_BYTES-unset}" >> captured-env\n'
                    'exit 17\n', encoding="utf-8", newline="\n")
                compiler.chmod(0o755)
                env = dict(os.environ)
                for key in ("BASH_ENV", "ENV", "SHELLOPTS", "BASHOPTS",
                            "SIMPLE_FILE_WORKER_SINGLE_LOW_MEMORY", "SIMPLE_CACHE_MAX_BYTES"):
                    env.pop(key, None)
                env.update(extra_env)
                if git_bash.is_file():
                    env["PATH"] = str(git_bash.parent.parent / "usr/bin") + os.pathsep + str(git_bash.parent)
                env["GITHUB_ENV"] = str(root / "github-env")
                env["GITHUB_OUTPUT"] = str(root / "github-output")
                result = subprocess.run(
                    [bash, "--noprofile", "--norc", "scripts/bootstrap/build-next-phase-ci.shs",
                     "linux-aarch64", threads],
                    cwd=root, env=env, stdin=subprocess.DEVNULL,
                    capture_output=True, text=True, timeout=60)
                self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
                captured = dict(line.split("=", 1) for line in (root / "captured-env").read_text().splitlines())
                self.assertEqual(captured["single"], expected_single)
                self.assertEqual(captured["cache"], expected_cache)

    def test_windows_msvc_selects_target_bundle_and_env(self):
        git_bash = Path("C:/Program Files/Git/bin/bash.exe")
        bash = str(git_bash) if git_bash.is_file() else shutil.which("bash")
        self.assertIsNotNone(bash, "Bash is required for the actual shell recipe")
        with tempfile.TemporaryDirectory(prefix="next-phase-win-msvc-") as temp:
            root = Path(temp).resolve()
            owner = root / "scripts/bootstrap"
            owner.mkdir(parents=True)
            shutil.copyfile(REPO / "scripts/bootstrap/build-next-phase-ci.shs",
                            owner / "build-next-phase-ci.shs")
            (owner / "resolve-bootstrap-compiler.shs").write_text(
                '#!/bin/sh\nprintf "%s 3\\n" "$(pwd)/fixture-compiler"\n',
                encoding="utf-8", newline="\n")
            compiler = root / "fixture-compiler"
            compiler.write_text(
                '#!/bin/sh\n'
                'printf "%s\\n" "$@" > captured-argv\n'
                'printf "target=%s\\n" "${SIMPLE_NATIVE_BUILD_TARGET-unset}" > captured-env\n'
                'printf "flavor=%s\\n" "${SIMPLE_LINKER_FLAVOR-unset}" >> captured-env\n'
                'printf "abi=%s\\n" "${SIMPLE_WINDOWS_ABI-unset}" >> captured-env\n'
                'printf "bundle=%s\\n" "${SIMPLE_NATIVE_RUNTIME_BUNDLE-unset}" >> captured-env\n'
                'exit 17\n', encoding="utf-8", newline="\n")
            compiler.chmod(0o755)
            env = dict(os.environ)
            for key in ("BASH_ENV", "ENV", "SHELLOPTS", "BASHOPTS",
                        "SIMPLE_NATIVE_BUILD_TARGET", "SIMPLE_LINKER_FLAVOR",
                        "SIMPLE_WINDOWS_ABI", "SIMPLE_NATIVE_RUNTIME_BUNDLE"):
                env.pop(key, None)
            if git_bash.is_file():
                env["PATH"] = str(git_bash.parent.parent / "usr/bin") + os.pathsep + str(git_bash.parent)
            env["GITHUB_ENV"] = str(root / "github-env")
            env["GITHUB_OUTPUT"] = str(root / "github-output")
            result = subprocess.run(
                [bash, "--noprofile", "--norc", "scripts/bootstrap/build-next-phase-ci.shs",
                 "windows-x86_64-msvc", "2"],
                cwd=root, env=env, stdin=subprocess.DEVNULL,
                capture_output=True, text=True, timeout=60)
            self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
            args = (root / "captured-argv").read_text().splitlines()
            self.assertEqual(args[args.index("--target") + 1], "x86_64-pc-windows-msvc")
            self.assertEqual(args[args.index("--runtime-bundle") + 1], "core-c-bootstrap")
            self.assertEqual(args[args.index("--output") + 1], "build/bootstrap/stage4/simple.exe")
            captured = dict(line.split("=", 1) for line in (root / "captured-env").read_text().splitlines())
            self.assertEqual(captured["target"], "x86_64-pc-windows-msvc")
            self.assertEqual(captured["flavor"], "msvc")
            self.assertEqual(captured["abi"], "msvc")
            self.assertEqual(captured["bundle"], "core-c-bootstrap")


if __name__ == "__main__":
    unittest.main()
