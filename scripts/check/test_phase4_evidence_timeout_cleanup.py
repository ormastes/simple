"""Mock-only owned-child cleanup regressions; no native qualification.

Depends on the shared acceptance owner from PR12744, not interpreter PR12767.
No native process is launched and no product qualification is implied.
"""
import importlib.util
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import Mock, patch

SPEC = importlib.util.spec_from_file_location(
    "timeout_cleanup_acceptance", Path(__file__).with_name("phase4-additional-binary-acceptance.py"))
acceptance = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(acceptance)


class EvidenceTimeoutCleanupTests(unittest.TestCase):
    def check_cleanup_failure(self, tree_failure, kill_failure=None, wait_failure=None):
        with tempfile.TemporaryDirectory() as directory:
            evidence = acceptance.Evidence(Path(directory) / "logs", 1)
            child = Mock(pid=1234, returncode=None)
            child.poll.return_value = None
            child.wait.side_effect = [subprocess.TimeoutExpired("owned", 1), wait_failure]
            child.kill.side_effect = kill_failure
            runner = Mock()
            if isinstance(tree_failure, Exception):
                runner.side_effect = tree_failure
            else:
                runner.return_value = Mock(returncode=tree_failure)
            # Patch only the owner's platform object; pathlib must continue
            # using this host's concrete path implementation.
            platform = Mock(name="nt", environ={"SystemRoot": "fixture-windows"})
            platform.name = "nt"
            with patch.object(acceptance, "os", platform), \
                    patch.object(acceptance.subprocess, "Popen", return_value=child), \
                    patch.object(acceptance.subprocess, "run", runner):
                with self.assertRaisesRegex(AssertionError, "exceeded its deadline.*owned process-tree cleanup"):
                    evidence.run("owned", ["fixture-command"])
            child.kill.assert_called_once_with()
            self.assertEqual(child.wait.call_count, 2)
            self.assertEqual(child.wait.call_args.kwargs, {"timeout": 5})
            record = (evidence.directory / "owned.exit.sdn").read_text()
            self.assertIn("timed_out: true", record)
            self.assertIn("exit_status: null", record)
            self.assertIn("owned process-tree cleanup", record)
            self.assertEqual(evidence.checks, 0)
            if kill_failure:
                self.assertIn("direct child kill", record)
            if wait_failure:
                self.assertIn("direct child wait", record)

    def test_taskkill_timeout_still_kills_and_waits(self):
        self.check_cleanup_failure(subprocess.TimeoutExpired("taskkill", 5))

    def test_taskkill_launch_error_still_kills_and_waits(self):
        self.check_cleanup_failure(OSError("taskkill unavailable"))

    def test_taskkill_nonzero_is_failure_even_after_direct_cleanup(self):
        self.check_cleanup_failure(5)

    def test_direct_kill_error_does_not_skip_bounded_wait(self):
        self.check_cleanup_failure(5, kill_failure=OSError("kill failed"))

    def test_direct_wait_timeout_is_retained_as_failure(self):
        self.check_cleanup_failure(5, wait_failure=subprocess.TimeoutExpired("owned", 5))


if __name__ == "__main__":
    unittest.main()
