#!/usr/bin/env python3
"""Executable controls for direct startup sample admission."""

import os
import shutil
import time
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

CONTROLLER = Path(__file__).resolve().parent / "lib" / "startup_process_measure.py"


class StartupProcessMeasureTests(unittest.TestCase):
    def invoke(self, options, command):
        return subprocess.run(
            [sys.executable, str(CONTROLLER), *options, "--", *command],
            capture_output=True, text=True, check=False, timeout=90,
        )

    def python_child(self, program, options=None, args=()):
        return self.invoke(options or ["--format", "ms-ceil"],
                           [sys.executable, "-c", program, *args])

    def test_literal_argv_and_binary_stdout(self):
        value = "a ; echo injected &"
        result = self.python_child(
            "import sys; sys.stdout.buffer.write(sys.argv[1].encode())",
            ["--format", "ms-ceil", "--stdout-hex", value.encode().hex()],
            [value],
        )
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertGreater(int(result.stdout), 0)

    def test_exact_stdout_rejects_trailing_newline(self):
        result = self.python_child(
            "import sys; sys.stdout.buffer.write(b'hello\\n')",
            ["--format", "ms-ceil", "--stdout-hex", "68656c6c6f"],
        )
        self.assertEqual(result.returncode, 1)
        self.assertEqual(result.stdout.strip(), "status=failed reason=stdout-mismatch")

    def test_stderr_is_not_merged_with_stdout(self):
        child = "import sys; sys.stderr.buffer.write(b'err')"
        accepted = self.python_child(child, [
            "--format", "ms-ceil", "--stdout-hex", "", "--stderr-hex", "657272",
        ])
        self.assertEqual(accepted.returncode, 0)
        rejected = self.python_child(child, [
            "--format", "ms-ceil", "--stdout-hex", "657272",
        ])
        self.assertEqual(rejected.returncode, 1)
        self.assertIn("stdout-mismatch", rejected.stdout)

    def test_stdin_and_independent_expected_exit(self):
        result = self.python_child(
            "import sys; sys.stdout.buffer.write(sys.stdin.buffer.read()); sys.exit(3)",
            ["--format", "ms-ceil", "--stdin-hex", "000aff", "--stdout-hex", "000aff", "--exit-code", "3"],
        )
        self.assertEqual(result.returncode, 0)
        self.assertGreater(int(result.stdout), 0)
        rejected = self.python_child("raise SystemExit(3)")
        self.assertEqual(rejected.returncode, 1)
        self.assertIn("exit:3", rejected.stdout)

    def test_failure_is_never_a_sample(self):
        with tempfile.TemporaryDirectory() as directory:
            missing = os.path.join(directory, "not-present-executable")
            result = self.invoke(["--format", "ms-ceil"], [missing])
        self.assertEqual(result.returncode, 2)
        self.assertEqual(result.stdout.strip(), "status=unavailable reason=executable-not-found")
        timeout = self.python_child(
            "import time; time.sleep(5)",
            ["--format", "mean-ms", "--timeout", "0.1"],
        )
        self.assertEqual(timeout.returncode, 1)
        self.assertEqual(timeout.stdout.strip(), "status=failed reason=timeout")

    def test_monotonic_interval_and_requested_sample_count(self):
        result = self.python_child(
            "import time; time.sleep(0.05)",
            ["--format", "ms-ceil", "--runs", "2"],
        )
        self.assertEqual(result.returncode, 0)
        samples = [int(line) for line in result.stdout.splitlines()]
        self.assertEqual(len(samples), 2)
        self.assertTrue(all(sample >= 50 for sample in samples))

    def test_memory_observation_is_positive_or_explicitly_unavailable(self):
        result = self.python_child("pass", ["--format", "samples"])
        self.assertEqual(result.returncode, 0)
        tokens = dict(field.split("=", 1) for field in result.stdout.split())
        self.assertEqual(tokens["sample"], "1")
        self.assertGreater(float(tokens["elapsed_s"]), 0)
        rss = tokens["max_rss_kb"]
        self.assertTrue(rss == "unavailable" or int(rss) > 0)


    @unittest.skipUnless(os.name == "posix" and os.access("/usr/bin/time", os.X_OK), "requires POSIX GNU time")
    def test_rss_requires_the_separate_run_to_match_output(self):
        with tempfile.TemporaryDirectory() as directory:
            marker = str(Path(directory) / "first-run")
            child = ("from pathlib import Path; import sys; p=Path(sys.argv[1]); "
                     "sys.stdout.buffer.write(b'bad' if p.exists() else b'good'); p.touch()")
            result = self.python_child(
                child, ["--format", "samples", "--stdout-hex", "676f6f64"], [marker])
        self.assertEqual(result.returncode, 0)
        self.assertIn("max_rss_kb=unavailable", result.stdout)

    @unittest.skipUnless(os.name == "posix" and os.access("/usr/bin/time", os.X_OK), "requires POSIX GNU time")
    def test_rss_timeout_stops_measured_child(self):
        sys.path.insert(0, str(CONTROLLER.parent))
        from startup_process_measure import gnu_time_rss
        with tempfile.TemporaryDirectory() as directory:
            started = Path(directory) / "started"
            finished = Path(directory) / "finished"
            child = ("from pathlib import Path; import sys,time; Path(sys.argv[1]).touch(); "
                     "time.sleep(0.8); Path(sys.argv[2]).touch()")
            rss = gnu_time_rss([sys.executable, "-c", child, str(started), str(finished)], b"",
                               None, None, 0, 0.3)
            self.assertEqual(rss, "unavailable")
            self.assertTrue(started.exists(), "timed-out control never started")
            time.sleep(0.7)
            self.assertFalse(finished.exists(), "timed-out measured child survived")


    @unittest.skipUnless(os.name == "posix" and shutil.which("sh"), "requires POSIX shell")
    def test_budget_lane_rejects_noop_compile(self):
        # A synthetic CLI is used only as a harness control, never as perf evidence.
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "scripts/check/lib").mkdir(parents=True)
            (root / "test/05_perf/startup").mkdir(parents=True)
            (root / "bin").mkdir()
            shutil.copyfile(CONTROLLER, root / "scripts/check/lib/startup_process_measure.py")
            shutil.copyfile(CONTROLLER.parent.parent / "check-startup-perf-budget.shs",
                            root / "scripts/check/check-startup-perf-budget.shs")
            (root / "test/05_perf/startup/hello_fixture.spl").write_text('print("hello")\n')
            cli = root / "bin/simple"
            cli.write_text("#!" + sys.executable + "\n" +
                           "import sys,os; from pathlib import Path\n"
                           "a=sys.argv[1:]\n"
                           "if a[0]=='compile':\n"
                           "    if 'body.spl' not in a[1] or not os.getenv('NOOP_COMPILE'):\n"
                           "        Path(a[a.index('-o')+1]).write_bytes(b'smf')\n"
                           "elif a[0] not in ('--version','build'):\n"
                           "    sys.stdout.buffer.write(b'hello\\n')\n")
            cli.chmod(0o755)
            script = root / "scripts/check/check-startup-perf-budget.shs"
            # Exercise the actual selftest once with a no-op compile. Both
            # zero-budget and generous-budget controls must reject that lane.
            environment = dict(os.environ, TMPDIR=str(root))
            positive = subprocess.run(["sh", str(script), "--selftest"], capture_output=True,
                                      text=True, env=environment, timeout=60)
            self.assertEqual(positive.returncode, 0, positive.stdout + positive.stderr)
            self.assertIn("selftest OK: 4 fixture(s)", positive.stdout)
            result = subprocess.run(["sh", str(script), "--selftest"], capture_output=True,
                                    text=True, env=dict(environment, NOOP_COMPILE="1"), timeout=60)
        self.assertEqual(result.returncode, 2, result.stdout + result.stderr)
        self.assertIn("lane 'compile' exited non-zero or yielded no samples", result.stdout)
        self.assertIn("status=failed reason=compile-output-missing", result.stderr)


if __name__ == "__main__":
    unittest.main()
