import pathlib
import shutil
import subprocess
import tempfile
import unittest

SCRIPT = pathlib.Path(__file__).resolve().parents[2] / 'tool' / 'trace-symbol-across-revs.shs'


class TraceSymbolTests(unittest.TestCase):
    def test_missing_paths_and_revisions_are_not_zero_matches(self):
        with tempfile.TemporaryDirectory() as tmp:
            repo = pathlib.Path(tmp)
            script = repo / 'scripts' / 'tool' / SCRIPT.name
            script.parent.mkdir(parents=True)
            shutil.copyfile(SCRIPT, script)

            def git(*args):
                subprocess.run(['git', '-C', tmp, *args], check=True, capture_output=True)

            git('init', '-q')
            (repo / 'sample.txt').write_text('ordinary\n-dash\n-dash\n', encoding='utf-8')
            git('add', 'sample.txt')
            git('-c', 'user.name=Fixture', '-c', 'user.email=fixture@example.invalid', 'commit', '-qm', 'fixture')

            def trace(path, pattern, *revs):
                return subprocess.run(['sh', str(script), path, pattern, *revs],
                                      cwd=repo, capture_output=True, text=True)

            result = trace('sample.txt', 'absent', 'HEAD')
            self.assertEqual((result.returncode, result.stdout), (0, 'HEAD\t0\n'))
            result = trace('sample.txt', '-dash', 'HEAD')
            self.assertEqual((result.returncode, result.stdout), (0, 'HEAD\t2\n'))
            result = trace('sample.txt', 'ordinary', 'not-a-revision', 'HEAD')
            self.assertNotEqual(result.returncode, 0)
            self.assertEqual(result.stdout, 'HEAD\t1\n')
            self.assertIn('not-a-revision:sample.txt', result.stderr)
            result = trace('missing.txt', 'ordinary', 'HEAD')
            self.assertNotEqual(result.returncode, 0)
            self.assertEqual(result.stdout, '')
            self.assertIn('HEAD:missing.txt', result.stderr)
            result = trace('sample.txt', '[', 'HEAD')
            self.assertNotEqual(result.returncode, 0)
            self.assertEqual(result.stdout, '')


if __name__ == '__main__':
    unittest.main()
