"""New call-adapter/receipt mocks only; real Perl proof is retained separately."""
import argparse
import importlib.util
from pathlib import Path
import subprocess
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import Mock, patch

TEST_TEMP_PARENT = Path(tempfile.gettempdir())
SPEC = importlib.util.spec_from_file_location("cmm_perl_adapter", Path(__file__).with_name("phase4-cmm-offline-binary-acceptance.py"))
acceptance = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(acceptance)


class PerlCallAdapterTests(unittest.TestCase):
    def setUp(self):
        controlled_environment = patch.dict(acceptance.os.environ, {}, clear=True)
        controlled_environment.start()
        self.addCleanup(controlled_environment.stop)

    def test_forward_slash_argv_and_bounded_failure_details_for_exit_and_timeout(self):
        for timed_out in (False, True):
            with self.subTest(timed_out=timed_out), tempfile.TemporaryDirectory(dir=TEST_TEMP_PARENT) as directory:
                root = Path(directory) / "root with spaces"
                root.mkdir()
                materialization = root / "materialized.fixture"
                materialization.write_bytes(b"mock receipt")
                reader = Mock()
                reader.parse_materialization.return_value = (acceptance.digest(materialization), [])
                stdout = b"discarded-prefix" + b"A" * 10000
                stderr = b"discarded-prefix" + b"B" * 10000 + b"Cannot locate BootstrapProductOverlay.pm"
                failure = (subprocess.TimeoutExpired("perl", 30, output=stdout, stderr=stderr) if timed_out else
                           subprocess.CalledProcessError(2, "perl", output=stdout, stderr=stderr))
                with patch.object(acceptance, "ROOT", root), patch.object(acceptance, "require_current_build_cwd"), \
                        patch.object(acceptance, "git_output", return_value="a" * 40), \
                        patch.object(acceptance, "trusted_receipt_reader", return_value=reader), \
                        patch.object(acceptance.subprocess, "run", side_effect=failure) as call:
                    with self.assertRaises(RuntimeError) as observed:
                        acceptance.current_source_binding("a" * 40, materialization)
                    self.assertEqual(call.call_args.args[0], ["perl", (root / "scripts/bootstrap/product-overlay.pl").as_posix(), "source-check", root.as_posix()])
                    self.assertNotIn("\\", call.call_args.args[0][1])
                    self.assertIn("Cannot locate BootstrapProductOverlay.pm", str(observed.exception))
                    self.assertNotIn("discarded-prefix", str(observed.exception))
                    self.assertLess(len(str(observed.exception)), 8400)

    def test_prebuild_source_failure_has_receipt_with_unknown_exit_and_no_compiler(self):
        with tempfile.TemporaryDirectory(dir=TEST_TEMP_PARENT) as directory:
            root = Path(directory)
            args = argparse.Namespace(evidence=root / "failed.sdn", binary=root / "absent.exe",
                source_revision="a" * 40, materialization_receipt=root / "materialized.fixture",
                profile="cmm_lsp", target="x86_64-pc-windows-gnu")
            with patch.object(acceptance, "require_current_build_cwd"), \
                    patch.object(acceptance, "os", SimpleNamespace(name="nt")), \
                    patch.object(acceptance, "current_source_binding", side_effect=RuntimeError("source alias classifier exit=2 stderr_tail=Cannot locate BootstrapProductOverlay.pm")), \
                    patch.object(acceptance.subprocess, "run") as launch:
                self.assertEqual(acceptance.run_current_build(args), 1)
                launch.assert_not_called()
            row = acceptance.load_current_build_receipt(args.evidence)
            self.assertEqual(row["status"], "FAIL")
            self.assertEqual(row["failure_stage"], "pre-build-source-binding")
            self.assertIs(row["compiler_started"], False)
            self.assertIsNone(row["runner_exit_status"])
            self.assertIsNone(row["native_exit_status"])
            self.assertIn("Cannot locate BootstrapProductOverlay.pm", row["failures"][0])
            self.assertFalse(args.binary.exists())


if __name__ == "__main__":
    unittest.main()
