"""Focused mock-only CMM cleanup regressions; no native qualification.

Depends on PR12772. No native artifact is executed or qualified. Temporary
records use the OS temporary directory, outside every sparse worktree.
"""
import importlib.util
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import Mock, patch

SPEC = importlib.util.spec_from_file_location(
    "cmm_cleanup_acceptance", Path(__file__).with_name("phase4-cmm-offline-binary-acceptance.py"))
acceptance = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(acceptance)


class CmmTimeoutCleanupTests(unittest.TestCase):
    def check_failure(self, tree_failure, kill_failure=None, wait_failure=None, closing=False):
        with tempfile.TemporaryDirectory(prefix="cmm-cleanup-mocks-") as directory:
            session = acceptance.Session.__new__(acceptance.Session)
            session.directory = Path(directory)
            session.process = Mock(pid=1234, returncode=None)
            session.process.poll.return_value = None
            session.process.kill.side_effect = kill_failure
            session.process.wait.side_effect = wait_failure
            runner = Mock()
            if isinstance(tree_failure, Exception):
                runner.side_effect = tree_failure
            else:
                runner.return_value = Mock(returncode=tree_failure, stdout=b"tree-output")
            platform = Mock(environ={"SystemRoot": "fixture-windows"})
            platform.name = "nt"
            if closing:
                session.profile = "cmm_lsp"
                session.timeout = 1
                session.sample_memory = Mock(side_effect=ValueError("primary protocol failure"))
                session.reader = Mock()
                session.inlog, session.outlog, session.errlog = Mock(), Mock(), Mock()
            with patch.object(acceptance, "os", platform), \
                    patch.object(acceptance.subprocess, "run", runner):
                expected = "primary protocol failure.*owned cleanup:.*owned process-tree cleanup" if closing else "owned process-tree cleanup"
                with self.assertRaisesRegex(AssertionError, expected):
                    session.close() if closing else session.stop_owned_tree()
            session.process.kill.assert_called_once_with()
            session.process.wait.assert_called_once_with(timeout=5)
            record = (session.directory / "cleanup.sdn").read_text()
            self.assertIn("direct_exit_status: null", record)
            self.assertIn("owned process-tree cleanup", record)
            self.assertTrue((session.directory / "cleanup.raw").is_file())
            if isinstance(tree_failure, Exception):
                self.assertIn("tree_exit_status: null", record)
            if kill_failure:
                self.assertIn("direct child kill", record)
            if wait_failure:
                self.assertIn("direct child wait", record)
            if closing:
                session.reader.join.assert_called_once_with(timeout=2)
                for stream in (session.inlog, session.outlog, session.errlog):
                    stream.close.assert_called_once_with()

    def test_tree_timeout_still_kills_and_waits(self):
        self.check_failure(subprocess.TimeoutExpired("taskkill", 5, output=b"partial tree output"))

    def test_tree_launch_error_still_kills_and_waits(self):
        self.check_failure(OSError("taskkill unavailable"))

    def test_tree_nonzero_cannot_become_success(self):
        self.check_failure(5)

    def test_kill_and_wait_failures_are_both_retained(self):
        self.check_failure(5, OSError("kill failed"), subprocess.TimeoutExpired("owned", 5))

    def test_close_preserves_primary_failure_and_releases_logs(self):
        self.check_failure(subprocess.TimeoutExpired("taskkill", 5), closing=True)


if __name__ == "__main__":
    unittest.main()
