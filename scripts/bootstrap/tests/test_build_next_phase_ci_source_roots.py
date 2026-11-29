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
BASE_ROOTS = [
    "src/compositions/kernel_llvm_cranelift", "src/compositions/cuda_disabled",
    "src/compiler", "src/app", "src/lib", "src/plugins",
]
WINDOWS_EXTRA_ROOTS = ["src/os", "src/package_ownership", "src/compositions"]


class NextPhaseSourceRoots(unittest.TestCase):
    def test_actual_recipe_preserves_platform_scoped_ordered_authority(self):
        git_bash = Path("C:/Program Files/Git/bin/bash.exe")
        bash = str(git_bash) if git_bash.is_file() else shutil.which("bash")
        self.assertIsNotNone(bash, "Bash is required for the actual shell recipe")
        cases = [(platform, ".exe", phase) for platform in ("windows-x86_64", "windows-x86_64-msvc") for phase in (1, 2, 3, 4)]
        cases += [(platform, "", phase) for platform in ("linux-x86_64", "darwin-aarch64") for phase in (1, 2)]
        for platform, suffix, phase in cases:
            next_phase = min(phase + 1, 4)
            roots_expected = BASE_ROOTS + (WINDOWS_EXTRA_ROOTS if platform.startswith("windows-") else
                                         ["src/os"] if platform == "linux-x86_64" and phase == 1 else [])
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
                    'printf "%s\\n" "$SIMPLE_PARSE_SHARDING" > captured-policy\n'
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
                self.assertEqual(roots, roots_expected)
                self.assertNotIn("src", roots)
                self.assertNotIn("src/os/smf", roots)
                self.assertEqual(args[0], "native-build")
                for flag, expected in (("--entry", "src/app/cli/bootstrap_main.spl"),
                                       ("--mode", "dynload"), ("--threads", "3"),
                                       ("--output", "build/bootstrap/stage" + str(next_phase) + "/simple" + suffix)):
                    self.assertEqual(args[args.index(flag) + 1], expected)
                cache = args[args.index("--cache-dir") + 1]
                self.assertTrue(cache.startswith("/") or
                                (len(cache) > 2 and cache[1:3] == ":/"), cache)
                self.assertTrue(cache.endswith("/build/ladder/cache/phase" + str(next_phase)), cache)
                self.assertIn("--entry-closure", args)
                self.assertIn("--low-memory", args)
                self.assertEqual((root / "captured-policy").read_text().strip(), "1")
                self.assertFalse((root / "github-env").exists())
                self.assertFalse((root / "github-output").exists())
                self.assertFalse((root / ("build/bootstrap/stage" + str(next_phase) + "/simple" + suffix)).exists())


if __name__ == "__main__":
    unittest.main()
