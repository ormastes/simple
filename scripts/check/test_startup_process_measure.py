#!/usr/bin/env python3
"""Executable controls for direct startup sample admission."""

import os
import signal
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


    def test_named_lifecycle_metrics_require_actual_child_observation(self):
        child = "import sys; b=bytearray(8*1024*1024); b[::4096]=b'x'*2048; sys.stdout.buffer.write(b'ok')"
        result = self.python_child(child, [
            "--format", "lifecycle-samples", "--stdout-hex", "6f6b", "--stderr-hex", "",
        ])
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        tokens = dict(field.split("=", 1) for field in result.stdout.split())
        self.assertEqual(tokens["sample"], "1")
        self.assertGreater(float(tokens["elapsed_s"]), 0)
        if os.name == "nt":
            self.assertEqual(tokens["memory_status"], "valid")
            self.assertEqual(tokens["memory_collector"], "windows-GetProcessMemoryInfo")
            self.assertGreater(int(tokens["peak_working_set_bytes"]), 0)
            self.assertGreater(int(tokens["peak_pagefile_usage_bytes"]), 0)
            self.assertEqual(tokens["peak_lifecycle_rss_kib"], "unavailable")
        elif sys.platform.startswith("linux") and os.access("/usr/bin/time", os.X_OK):
            self.assertEqual(tokens["memory_status"], "valid")
            self.assertEqual(tokens["memory_collector"], "gnu-time-child-lifecycle")
            self.assertGreater(int(tokens["peak_lifecycle_rss_kib"]), 0)
            self.assertEqual(tokens["peak_working_set_bytes"], "unavailable")
        else:
            self.assertEqual(tokens["memory_status"], "unavailable")

    def test_named_lifecycle_memory_separate_run_requires_output_parity(self):
        with tempfile.TemporaryDirectory() as directory:
            marker = str(Path(directory) / "first-run")
            child = ("from pathlib import Path; import sys; p=Path(sys.argv[1]); "
                     "sys.stdout.buffer.write(b'bad' if p.exists() else b'good'); p.touch()")
            result = self.python_child(child, [
                "--format", "lifecycle-samples", "--stdout-hex", "676f6f64",
            ], [marker])
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        tokens = dict(field.split("=", 1) for field in result.stdout.split())
        self.assertEqual(tokens["memory_status"], "unavailable")
        for metric in ("peak_working_set_bytes", "peak_pagefile_usage_bytes", "peak_lifecycle_rss_kib"):
            self.assertEqual(tokens[metric], "unavailable")

    def test_windows_failed_zero_and_partial_counters_are_not_success(self):
        # Exercise the formatter with explicit counter observations; the positive
        # control above uses the real platform API, not this failure-control seam.
        sys.path.insert(0, str(CONTROLLER.parent))
        from startup_process_measure import windows_counter_observation
        for counters in (None, (0, 0)):
            observed = windows_counter_observation(counters)
            self.assertEqual(observed["memory_status"], "unavailable")
            self.assertEqual(observed["peak_working_set_bytes"], "unavailable")
            self.assertEqual(observed["peak_pagefile_usage_bytes"], "unavailable")
        observed = windows_counter_observation((4096, 0))
        self.assertEqual(observed["memory_status"], "partial")
        self.assertEqual(observed["peak_working_set_bytes"], 4096)
        self.assertEqual(observed["peak_pagefile_usage_bytes"], "unavailable")

    @unittest.skipUnless(os.name == "nt", "requires Windows inherited std handles")
    def test_windows_memory_timeout_does_not_wait_for_inherited_output_handles(self):
        with tempfile.TemporaryDirectory() as directory:
            marker = Path(directory) / "first-run"
            pid_file = Path(directory) / "descendant-pid"
            child = (
                "from pathlib import Path\n"
                "import subprocess,sys,time\n"
                "marker=Path(sys.argv[1]); pid_file=Path(sys.argv[2])\n"
                "if not marker.exists():\n"
                "    marker.touch(); sys.stdout.buffer.write(b'good'); sys.stdout.flush()\n"
                "else:\n"
                "    descendant=subprocess.Popen([sys.executable,'-c','import time;time.sleep(90)'])\n"
                "    pid_file.write_text(str(descendant.pid))\n"
                "    time.sleep(90)\n"
            )
            try:
                result = subprocess.run([
                    sys.executable, str(CONTROLLER), "--format", "lifecycle-samples",
                    "--timeout", "15", "--stdout-hex", "676f6f64", "--stderr-hex", "",
                    "--", sys.executable, "-c", child, str(marker), str(pid_file),
                ], capture_output=True, text=True, timeout=45)
                self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                self.assertTrue(pid_file.exists(), "memory-only descendant was never started")
                self.assertIn("memory_status=unavailable", result.stdout)
            finally:
                # This is the exact descendant that the controlled fixture created.
                if pid_file.exists():
                    try:
                        os.kill(int(pid_file.read_text()), signal.SIGTERM)
                    except OSError:
                        pass

    def test_milestones_separate_observed_first_byte_useful_output_and_exit(self):
        child = ("import sys,time; sys.stdout.buffer.write(b'he'); sys.stdout.flush(); "
                 "time.sleep(1); sys.stdout.buffer.write(b'llo'); sys.stdout.flush(); "
                 "time.sleep(1); sys.stderr.buffer.write(b'err'); sys.stderr.flush()")
        result = self.python_child(child, [
            "--format", "milestone-samples", "--stdout-hex", "68656c6c6f",
            "--stderr-hex", "657272", "--timeout", "15",
        ])
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        tokens = dict(field.split("=", 1) for field in result.stdout.split())
        first = float(tokens["first_byte_s"])
        useful = float(tokens["useful_output_s"])
        complete = float(tokens["complete_s"])
        self.assertGreater(first, 0)
        self.assertGreater(useful - first, 0.1)
        self.assertGreater(complete - useful, 0.1)
        self.assertEqual(tokens["observer"], "nonblocking-pipe-poll")
        self.assertEqual(tokens["observer_poll_us"], "1000")

    def test_milestone_empty_output_not_applicable(self):
        result = self.python_child("pass", [
            "--format", "milestone-samples", "--stdout-hex", "", "--stderr-hex", "",
        ])
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        tokens = dict(field.split("=", 1) for field in result.stdout.split())
        self.assertGreater(float(tokens["complete_s"]), 0)
        self.assertEqual(tokens["first_byte_s"], "not-applicable")
        self.assertEqual(tokens["useful_output_s"], "not-applicable")

    def test_milestones_reject_wrong_bytes_or_exit(self):
        controls = [
            ("import sys; sys.stdout.buffer.write(b'hello\\n')", "stdout-mismatch"),
            ("import sys; sys.stderr.buffer.write(b'err')", "stderr-mismatch"),
            ("raise SystemExit(1)", "exit:1"),
        ]
        for child, reason in controls:
            with self.subTest(reason=reason):
                result = self.python_child(child, [
                    "--format", "milestone-samples", "--stdout-hex", "", "--stderr-hex", "",
                ])
                self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
                self.assertIn("status=failed reason=" + reason, result.stdout)
                self.assertNotIn("sample=", result.stdout)

    def test_milestones_require_both_exact_output_contracts(self):
        result = self.python_child("pass", ["--format", "milestone-samples", "--stdout-hex", ""])
        self.assertEqual(result.returncode, 2)
        self.assertIn("milestone-samples requires --stdout-hex and --stderr-hex", result.stderr)

    def test_milestone_output_after_observed_exit_is_unavailable(self):
        with tempfile.TemporaryDirectory() as directory:
            pid_file = Path(directory) / "descendant-pid"
            child = (
                "from pathlib import Path\n"
                "import subprocess,sys\n"
                "descendant=subprocess.Popen([sys.executable,'-c',"
                "'import sys,time;time.sleep(3);sys.stdout.buffer.write(b\\'late\\');sys.stdout.flush()'])\n"
                "Path(sys.argv[1]).write_text(str(descendant.pid))\n"
            )
            completed = False
            try:
                result = subprocess.run([
                    sys.executable, str(CONTROLLER), "--format", "milestone-samples",
                    "--timeout", "30", "--stdout-hex", "6c617465", "--stderr-hex", "",
                    "--", sys.executable, "-c", child, str(pid_file),
                ], capture_output=True, text=True, timeout=45)
                self.assertTrue(pid_file.exists(), "late-output descendant was not started")
                self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                completed = True  # EOF and exact bytes checked; descendant has closed the pipe.
                tokens = dict(field.split("=", 1) for field in result.stdout.split())
                self.assertGreater(float(tokens["complete_s"]), 0)
                self.assertEqual(tokens["first_byte_s"], "unavailable-after-exit")
                self.assertEqual(tokens["useful_output_s"], "unavailable-after-exit")
                self.assertEqual(tokens["output_attribution"], "ambiguous-after-exit")
                self.assertGreater(float(tokens["observed_first_byte_s"]), float(tokens["complete_s"]))
                self.assertGreater(float(tokens["observed_useful_output_s"]), float(tokens["complete_s"]))
            finally:
                if not completed and pid_file.exists():
                    try:
                        os.kill(int(pid_file.read_text()), signal.SIGTERM)
                    except OSError:
                        pass

    def test_milestone_timeout_with_descendant_inherited_output_handles(self):
        with tempfile.TemporaryDirectory() as directory:
            pid_file = Path(directory) / "descendant-pid"
            child = (
                "from pathlib import Path\n"
                "import subprocess,sys,time\n"
                "descendant=subprocess.Popen([sys.executable,'-c','import time;time.sleep(90)'])\n"
                "Path(sys.argv[1]).write_text(str(descendant.pid))\n"
                "sys.stdout.buffer.write(b'good'); sys.stdout.flush()\n"
            )
            try:
                result = subprocess.run([
                    sys.executable, str(CONTROLLER), "--format", "milestone-samples",
                    "--timeout", "15", "--stdout-hex", "676f6f64", "--stderr-hex", "",
                    "--", sys.executable, "-c", child, str(pid_file),
                ], capture_output=True, text=True, timeout=45)
                self.assertTrue(pid_file.exists(), "owned descendant never started")
                self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
                self.assertEqual(result.stdout.strip(), "status=failed reason=timeout")
            finally:
                if pid_file.exists():
                    try:
                        os.kill(int(pid_file.read_text()), signal.SIGTERM)
                    except OSError:
                        pass

    def test_write_error_check_uses_real_unwritable_stdout(self):
        child = (
            "import os\n"
            "try:\n"
            "    os.write(1,b'hello')\n"
            "except OSError:\n"
            "    raise SystemExit(1)\n"
        )
        result = self.python_child(child, [
            "--format", "write-error-check", "--exit-code", "1", "--stderr-hex", "",
        ])
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertEqual(result.stdout.strip(), "status=complete exit_code=1 stdout_target=unwritable")

    def test_write_error_check_rejects_noop_success_and_missing_error_contract(self):
        no_output_success = self.python_child("pass", [
            "--format", "write-error-check", "--exit-code", "1", "--stderr-hex", "",
        ])
        self.assertEqual(no_output_success.returncode, 1)
        self.assertEqual(no_output_success.stdout.strip(), "status=failed reason=exit:0")
        missing_error = self.python_child("pass", ["--format", "write-error-check", "--stderr-hex", ""])
        self.assertEqual(missing_error.returncode, 2)
        self.assertIn("write-error-check requires one run, nonzero expected exit", missing_error.stderr)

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
