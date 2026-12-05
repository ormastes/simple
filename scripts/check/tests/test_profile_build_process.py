"""Real subprocess checks for the full-matrix Hello build timer."""

from pathlib import Path
import subprocess
import sys
import tempfile
import unittest


TIMER = Path(__file__).resolve().parents[1] / "lib" / "profile_build_process.py"


class ProfileBuildProcessTest(unittest.TestCase):
    def measure(self, log, *command):
        receipt = subprocess.run(
            [sys.executable, str(TIMER), str(log), *command],
            check=True,
            text=True,
            capture_output=True,
        )
        return receipt.stdout.split()

    def test_keeps_exit_status_peak_rss_and_ordered_output(self):
        with tempfile.TemporaryDirectory() as directory:
            log = Path(directory) / "child output.log"
            wall, rss, status = self.measure(
                log,
                sys.executable,
                "-c",
                'import sys; print(sys.argv[1], flush=True); '
                'print("stderr", file=sys.stderr, flush=True); sys.exit(17)',
                "argument with spaces",
            )
            self.assertGreater(int(wall), 0)
            self.assertGreater(int(rss), 0)
            self.assertEqual(status, "17")
            self.assertEqual(log.read_text(), "argument with spaces\nstderr\n")

    def test_missing_command_has_a_diagnostic_and_unavailable_rss(self):
        with tempfile.TemporaryDirectory() as directory:
            log = Path(directory) / "launch error.log"
            missing = Path(directory) / "missing-program.exe"
            wall, rss, status = self.measure(log, str(missing))
            self.assertGreaterEqual(int(wall), 0)
            self.assertEqual(rss, "unavailable")
            self.assertEqual(status, "127")
            self.assertIn(missing.name, log.read_text())


if __name__ == "__main__":
    unittest.main()
