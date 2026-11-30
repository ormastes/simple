"""Real MSYS facade-source path checks; no compiler or admission is executed."""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[3]
FACADE = ROOT / "scripts/check/lib/bootstrap-stage3-provenance.shs"
BASH = Path("C:/Program Files/Git/bin/bash.exe")


@unittest.skipUnless(os.name == "nt" and BASH.is_file(), "requires real Windows Git Bash")
class FacadePathTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        parent_dir = os.environ.get("FACADE_PATH_FIXTURE_PARENT") or tempfile.gettempdir()
        parent = Path(parent_dir).resolve(strict=True)
        cls.temporary = tempfile.TemporaryDirectory(prefix="facade path ", dir=parent)
        cls.addClassCleanup(cls.temporary.cleanup)
        cls.directory = Path(cls.temporary.name).resolve(strict=True)
        if not cls.directory.is_relative_to(parent):
            raise RuntimeError("fixture escaped its owned evidence parent")
        cls.library = cls.directory / "ordinary lib"
        cls.library.mkdir()
        cls.facade = cls.library / FACADE.name
        shutil.copyfile(FACADE, cls.facade)
        shutil.copytree(FACADE.parent / "bootstrap-stage3", cls.library / "bootstrap-stage3")
        result = subprocess.run(
            [str(BASH), "--noprofile", "--norc", "-c", 'cygpath -u "$FIXTURE_NATIVE"'],
            env={**os.environ, "FIXTURE_NATIVE": cls.facade.as_posix()},
            capture_output=True, text=True, timeout=30,
        )
        if result.returncode:
            raise RuntimeError(result.stderr)
        cls.posix = result.stdout.strip()

    def source(self, requested):
        env = {k: v for k, v in os.environ.items() if not k.startswith("BOOTSTRAP_STAGE3_")}
        env.update(FACADE_SOURCE=self.posix, BOOTSTRAP_STAGE3_FACADE_PATH=requested)
        return subprocess.run(
            [str(BASH), "--noprofile", "--norc", "-c",
             '. "$FACADE_SOURCE" || exit $?; '
             'command -v bootstrap_stage3_helper_bundle_snapshot >/dev/null || exit 99; '
             'fp=$(bootstrap_stage3_helper_bundle_fingerprint) || exit $?; '
             '[ "${#fp}" -eq 64 ] || exit 98; '
             'printf "%s\\n" "$BOOTSTRAP_STAGE3_FACADE_PATH"'],
            cwd=self.directory, env=env, capture_output=True, text=True, timeout=45,
        )

    def assert_rejected(self, requested):
        result = self.source(requested)
        self.assertNotEqual(result.returncode, 0, (requested, result.stdout, result.stderr))
        self.assertNotIn(self.posix + "\n", result.stdout)

    def test_real_native_slash_backslash_and_posix_are_one_physical_path(self):
        native_slash = self.facade.as_posix()
        native_backslash = str(self.facade)
        candidates = [native_slash, native_backslash, self.posix]
        if len(native_slash) >= 2 and native_slash[1] == ":" and native_slash[0].isalpha():
            candidates.extend([
                native_slash[0].lower() + native_slash[1:],
                native_backslash[0].lower() + native_backslash[1:],
            ])
        for requested in candidates:
            with self.subTest(requested=requested):
                result = self.source(requested)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual(result.stdout, self.posix + "\n")

    def test_dot_components_rejected_before_cygpath_can_collapse_them(self):
        native = self.facade.as_posix()
        parent, leaf = native.rsplit("/", 1)
        folder = parent.rsplit("/", 1)[1]
        for requested in (parent + "/./" + leaf, parent + "/../" + folder + "/" + leaf):
            for spelling in (requested, requested.replace("/", "\\")):
                with self.subTest(requested=spelling):
                    result = self.source(spelling)
                    self.assertNotEqual(result.returncode, 0)
                    self.assertIn("facade path contains a lexical alias", result.stderr)
        self.assert_rejected(parent + "/other-facade.shs")
        self.assert_rejected("ordinary lib/" + leaf)
        self.assert_rejected(native[:2] + "ordinary lib\\" + leaf)
        self.assert_rejected("\\\\localhost\\not-a-provider\\" + leaf)
        for requested in (native[:2] + "/" + native[2:], parent + "//" + leaf, native + "/"):
            for spelling in (requested, requested.replace("/", "\\")):
                with self.subTest(requested=spelling):
                    result = self.source(spelling)
                    self.assertNotEqual(result.returncode, 0)
                    self.assertIn("facade path contains a lexical alias", result.stderr)

    def test_real_symlink_parent_leaf_and_helper_still_rejected(self):
        alias = self.directory / "alias lib"
        leaf_target = self.directory / "real facade.shs"
        shutil.copyfile(self.facade, leaf_target)
        try:
            os.symlink(self.library, alias, target_is_directory=True)
        except OSError as error:
            self.skipTest("native symlink privilege unavailable: " + str(error))
        self.assertTrue(alias.is_symlink(), "negative setup must be a real native directory symlink")
        self.assertEqual(alias.resolve(strict=True), self.library)
        self.assert_rejected((alias / self.facade.name).as_posix())
        self.facade.unlink()
        os.symlink(leaf_target, self.facade)
        try:
            self.assertTrue(self.facade.is_symlink(), "negative setup must be a real native file symlink")
            self.assert_rejected(self.facade.as_posix())
        finally:
            self.facade.unlink()
            shutil.copyfile(FACADE, self.facade)
        helper = self.library / "bootstrap-stage3/authority.shs"
        helper_target = self.directory / "real authority.shs"
        shutil.copyfile(helper, helper_target)
        helper.unlink()
        os.symlink(helper_target, helper)
        try:
            self.assertTrue(helper.is_symlink(), "negative setup must be a real native helper symlink")
            self.assert_rejected(self.facade.as_posix())
        finally:
            helper.unlink()
            shutil.copyfile(helper_target, helper)


if __name__ == "__main__":
    unittest.main()
