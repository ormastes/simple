"""Real subprocess regressions for the binary acceptance protocol driver."""
import importlib.util
import pathlib
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

SPEC = importlib.util.spec_from_file_location(
    "acceptance", pathlib.Path(__file__).with_name("phase4-tool-binary-acceptance.py"))
acceptance = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(acceptance)

SERVER = '''
import json, sys
mode = sys.argv[1]
while True:
    line = sys.stdin.buffer.readline()
    if not line: break
    if line.startswith(b"Content-Length:"):
        size = int(line.split(b":")[1])
        sys.stdin.buffer.readline()
        message = json.loads(sys.stdin.buffer.read(size))
    else: message = json.loads(line)
    method = message["method"]
    if method == "exit": break
    if "id" not in message: continue
    result = {"capabilities": {}, "protocolVersion": "2025-06-18", "serverInfo": {"name": "fixture"}}
    if method == "tools/list":
        result = {"tools": [] if mode == "empty" else [{"name": "real", "inputSchema": {"type": "object"}}]}
    reply = {"jsonrpc": "2.0", "id": message["id"], "result": result}
    if method == "phase4/unknown-method" and mode != "bad-negative":
        reply = {"jsonrpc": "2.0", "id": message["id"], "error": {"code": -32601}}
    if mode == "crash": sys.exit(7)
    body = json.dumps(reply).encode()
    if mode == "lsp":
        sys.stdout.buffer.write(b"Content-Length: " + str(len(body)).encode() + b"\\r\\n\\r\\n" + body)
    else: sys.stdout.buffer.write(body + b"\\n")
    sys.stdout.buffer.flush()
'''


class ProtocolAcceptanceTests(unittest.TestCase):
    def exercise(self, mode, kind="mcp"):
        real_popen = subprocess.Popen
        with tempfile.TemporaryDirectory() as directory:
            fixture = pathlib.Path(directory) / "server.py"
            fixture.write_text(SERVER, encoding="utf-8")
            def launch(args, **kwargs):
                return real_popen([sys.executable, str(fixture), mode], **kwargs)
            with patch.object(acceptance.subprocess, "Popen", side_effect=launch):
                return acceptance.protocol(fixture, kind, 3)

    def test_mcp_held_open_roundtrip(self):
        self.assertEqual(self.exercise("valid"), 4)

    def test_lsp_framing_and_shutdown(self):
        self.assertEqual(self.exercise("lsp", "lsp"), 3)

    def test_lsp_rejects_unframed_responses(self):
        with self.assertRaisesRegex(AssertionError, "LSP response must be framed"):
            self.exercise("valid", "lsp")

    def test_empty_inventory_fails(self):
        with self.assertRaisesRegex(AssertionError, "tools inventory"):
            self.exercise("empty")

    def test_success_response_to_unknown_method_fails(self):
        with self.assertRaisesRegex(AssertionError, "-32601"):
            self.exercise("bad-negative")

    def test_process_crash_fails(self):
        with self.assertRaises(EOFError):
            self.exercise("crash")

    def test_source_wrapper_is_rejected_with_failure_evidence(self):
        with tempfile.TemporaryDirectory() as directory:
            binary = pathlib.Path(directory) / "source-wrapper"
            binary.write_text("#!/bin/sh\necho usage\n", encoding="utf-8")
            evidence = pathlib.Path(directory) / "result.sdn"
            with patch.object(sys, "argv", ["acceptance", "--binary", str(binary),
                                            "--kind", "cli", "--evidence", str(evidence)]):
                self.assertEqual(acceptance.main(), 1)
            result = evidence.read_text(encoding="utf-8")
            self.assertIn('status: "FAIL"', result)
            self.assertIn("expected a native executable", result)


if __name__ == "__main__":
    unittest.main()
