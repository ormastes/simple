"""New checker-only fallback mocks; no native/Simple runtime qualification."""
import importlib.util
from pathlib import Path
import tempfile
import unittest
from unittest.mock import Mock, patch

TEST_TEMP_PARENT = Path(tempfile.gettempdir())

SPEC = importlib.util.spec_from_file_location("portable_fallback_checker", Path(__file__).with_name("phase4-cmm-offline-binary-acceptance.py"))
acceptance = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(acceptance)


class NegativeSession:
    def __init__(self, controls, message=None, code=-32002, wrong_id=False, ping=None, extra_result=False):
        self.controls, self.code, self.wrong_id = controls, code, wrong_id
        self.message = message if message is not None else "Tool backend failed: " + controls["T32_LSP_MCP_TOOL_RUNNER_BIN"] + ": process spawn failed"
        self.ping = {} if ping is None else ping
        self.extra_result, self.pings = extra_result, 0

    def send(self, method, params, request_id):
        self.sent = (method, params, request_id)

    def receive(self, matches):
        response = {"jsonrpc": "2.0", "id": "wrong" if self.wrong_id else self.sent[2],
                    "error": {"code": self.code, "message": self.message}}
        if self.extra_result:
            response["result"] = {}
        if not matches(response):
            raise AssertionError("fixture returned a different request ID")
        return response

    def rpc(self, method):
        if method != "ping":
            raise AssertionError("old operation unexpectedly exercised")
        self.pings += 1
        return {"result": self.ping}


class PortableFallbackAcceptanceTests(unittest.TestCase):
    def setUp(self):
        # Any failed mock-call assertion can print only these controlled values.
        clean_environment = patch.dict(acceptance.os.environ, {}, clear=True)
        clean_environment.start()
        self.addCleanup(clean_environment.stop)

    def controls(self, root):
        tmp = root / "private-temp"
        tmp.mkdir()
        return {"T32_LSP_MCP_TOOL_RUNNER_BIN": str(root / "absent-native.exe"),
                "SIMPLE_RUNTIME": str(root / "forbidden-source.exe"), "TMPDIR": str(tmp), "TEMP": str(tmp), "TMP": str(tmp)}

    def exercise(self, session, controls):
        checks = []
        acceptance.exercise_portable_fallback_negative(session, "fixture", checks, controls)
        return checks

    def test_coherent_missing_executable_error_keeps_quote_challenge_ping_and_cleanup(self):
        with tempfile.TemporaryDirectory(dir=TEST_TEMP_PARENT) as directory:
            controls = self.controls(Path(directory))
            session = NegativeSession(controls)
            checks = self.exercise(session, controls)
            self.assertEqual([c["status"] for c in checks], ["PASS", "PASS"])
            self.assertEqual(session.sent[2], 'portable/fixture:?"')
            self.assertEqual(session.pings, 1)

    def test_temporary_source_fallback_and_posix_failures_cannot_satisfy_negative(self):
        with tempfile.TemporaryDirectory(dir=TEST_TEMP_PARENT) as directory:
            controls = self.controls(Path(directory))
            for message in ("Failed to write tool arguments", "Tool backend failed: " + controls["SIMPLE_RUNTIME"] + ": missing",
                            "Tool backend failed: " + controls["T32_LSP_MCP_TOOL_RUNNER_BIN"] + ": /usr/bin/timeout missing"):
                with self.subTest(message=message):
                    session = NegativeSession(controls, message=message)
                    self.assertEqual(self.exercise(session, controls)[0]["status"], "FAIL")
                    self.assertEqual(session.pings, 0)

    def test_invalid_error_code_or_error_plus_result_is_rejected(self):
        with tempfile.TemporaryDirectory(dir=TEST_TEMP_PARENT) as directory:
            controls = self.controls(Path(directory))
            for options in ({"code": -32602}, {"extra_result": True}):
                with self.subTest(options=options):
                    self.assertEqual(self.exercise(NegativeSession(controls, **options), controls)[0]["status"], "FAIL")

    def test_wrong_id_cannot_be_accepted_as_an_error_response(self):
        with tempfile.TemporaryDirectory(dir=TEST_TEMP_PARENT) as directory:
            controls = self.controls(Path(directory))
            self.assertEqual(self.exercise(NegativeSession(controls, wrong_id=True), controls)[0]["status"], "FAIL")

    def test_ping_failure_prevents_claiming_server_remained_usable(self):
        with tempfile.TemporaryDirectory(dir=TEST_TEMP_PARENT) as directory:
            controls = self.controls(Path(directory))
            self.assertEqual(self.exercise(NegativeSession(controls, ping={"wrong": True}), controls)[0]["status"], "FAIL")

    def test_leftover_private_staging_is_a_distinct_failure(self):
        with tempfile.TemporaryDirectory(dir=TEST_TEMP_PARENT) as directory:
            controls = self.controls(Path(directory))
            leftover = Path(controls["TMPDIR"]) / "t32-lsp-mcp-tool-leaked"
            leftover.mkdir()
            checks = self.exercise(NegativeSession(controls), controls)
            self.assertEqual([c["status"] for c in checks], ["PASS", "FAIL"])

    def test_controlled_session_overrides_only_explicit_environment_values(self):
        with tempfile.TemporaryDirectory(dir=TEST_TEMP_PARENT) as directory:
            root = Path(directory)
            controls = self.controls(root)
            with patch.dict(acceptance.os.environ, {"SIMPLE_RUNTIME": "ambient", "SAFE_FIXTURE": "retained"}, clear=True), \
                    patch.object(acceptance.subprocess, "Popen", return_value=Mock()) as launch, \
                    patch.object(acceptance.threading, "Thread"), patch.object(acceptance.Session, "sample_memory"):
                session = acceptance.Session(root / "inert.fixture", "t32_lsp_mcp", root, 1, environment_controls=controls)
                try:
                    self.assertEqual(launch.call_args.kwargs["env"], {"SAFE_FIXTURE": "retained", **controls})
                    self.assertEqual(acceptance.os.environ["SIMPLE_RUNTIME"], "ambient")
                    self.assertIn("environment_controls", (root / "command.sdn").read_text())
                finally:
                    for stream in (session.inlog, session.outlog, session.errlog):
                        stream.close()

    def test_historical_session_does_not_change_environment_or_record_controls(self):
        with tempfile.TemporaryDirectory(dir=TEST_TEMP_PARENT) as directory:
            root = Path(directory)
            with patch.object(acceptance.subprocess, "Popen", return_value=Mock()) as launch, \
                    patch.object(acceptance.threading, "Thread"), patch.object(acceptance.Session, "sample_memory"):
                session = acceptance.Session(root / "inert.fixture", "t32_lsp_mcp", root, 1)
                try:
                    self.assertNotIn("env", launch.call_args.kwargs)
                    self.assertNotIn("environment_controls", (root / "command.sdn").read_text())
                finally:
                    for stream in (session.inlog, session.outlog, session.errlog):
                        stream.close()


if __name__ == "__main__":
    unittest.main()
