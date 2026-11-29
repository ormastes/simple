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
    if method == "textDocument/documentSymbol":
        result = [{"name": "entry:", "kind": 12}] if mode == "lsp-symbols" else []
    if method == "tools/list":
        result = {"tools": [] if mode == "empty" else [{"name": "real", "inputSchema": {"type": "object"}}]}
        if mode.startswith("parse") or mode.startswith("commands"):
            name = "cmm_parse" if mode.startswith("parse") else "t32_cmm_commands"
            result = {"tools": [{"name": name, "inputSchema": {"type": "object"}}]}
            if mode.startswith("commands"):
                result["tools"].append({"name": "t32_cmm_validate", "inputSchema": {"type": "object"}})
        if mode.startswith("source") or mode.startswith("query"):
            name = "source_open" if mode.startswith("source") else "lsp_type_at"
            result = {"tools": [{"name": name, "inputSchema": {"type": "object"}}]}
    if method == "tools/call":
        if mode.startswith("parse"):
            payload = {"node_count": 2, "error_count": 0, "errors": []}
            if mode == "parse-empty": payload["node_count"] = 0
            result = {"content": [{"type": "text", "text": json.dumps(payload)}]}
            if not message["params"]["arguments"]:
                result = {"isError": True, "content": [{"type": "text", "text": "ERROR -32602: Missing source"}]}
        else:
            result = {"content": [{"type": "text", "text": json.dumps({"count": 1, "commands": [{"name": "ENDDO"}]})}]}
            if mode == "commands-error": result["isError"] = True
        if message["params"]["name"] == "t32_cmm_validate":
            payload = {"classification": "needs_manual_rewrite", "finding_count": 1,
                       "findings": [{"command": "DIALOG.OK", "severity": "BLOCK"}]}
            result = {"content": [{"type": "text", "text": json.dumps(payload)}]}
        if mode.startswith("source"):
            from pathlib import Path
            source = Path(message["params"]["arguments"]["path"]).read_text(encoding="utf-8")
            if mode == "source-truncated": source = source[:3]
            payload = {"status": "ok", "mode": "raw", "source_text": source,
                       "provider_level": "L0", "snapshot_id": "fixture-snapshot"}
            result = {"content": [{"type": "text", "text": json.dumps(payload)}]}
        if mode.startswith("query"):
            result = {"content": [{"type": "text", "text": "Type: " + ("i64" if mode == "query" else "text")}]}
    reply = {"jsonrpc": "2.0", "id": message["id"], "result": result}
    if method == "phase4/unknown-method" and mode != "bad-negative":
        reply = {"jsonrpc": "2.0", "id": message["id"], "error": {"code": -32601}}
    if mode == "crash": sys.exit(7)
    body = json.dumps(reply).encode()
    if mode.startswith("lsp"):
        sys.stdout.buffer.write(b"Content-Length: " + str(len(body)).encode() + b"\\r\\n\\r\\n" + body)
    else: sys.stdout.buffer.write(body + b"\\n")
    sys.stdout.buffer.flush()
'''


class ProtocolAcceptanceTests(unittest.TestCase):
    def exercise(self, mode, kind="mcp", profile="baseline"):
        real_popen = subprocess.Popen
        with tempfile.TemporaryDirectory() as directory:
            fixture = pathlib.Path(directory) / "server.py"
            fixture.write_text(SERVER, encoding="utf-8")
            def launch(args, **kwargs):
                return real_popen([sys.executable, str(fixture), mode], **kwargs)
            with patch.object(acceptance.subprocess, "Popen", side_effect=launch):
                return acceptance.protocol(fixture, kind, 3, profile)

    def test_mcp_held_open_roundtrip(self):
        self.assertEqual(self.exercise("valid"), 4)

    def test_lsp_framing_and_shutdown(self):
        self.assertEqual(self.exercise("lsp", "lsp"), 3)

    def test_lsp_rejects_unframed_responses(self):
        with self.assertRaisesRegex(AssertionError, "LSP response must be framed"):
            self.exercise("valid", "lsp")

    def test_cmm_lsp_resolves_opened_document_label(self):
        self.assertEqual(self.exercise("lsp-symbols", "lsp", "cmm_lsp"), 4)

    def test_cmm_lsp_cannot_pass_with_empty_symbols(self):
        with self.assertRaisesRegex(AssertionError, "opened label"):
            self.exercise("lsp", "lsp", "cmm_lsp")

    def test_empty_inventory_fails(self):
        with self.assertRaisesRegex(AssertionError, "tools inventory"):
            self.exercise("empty")

    def test_success_response_to_unknown_method_fails(self):
        with self.assertRaisesRegex(AssertionError, "-32601"):
            self.exercise("bad-negative")

    def test_process_crash_fails(self):
        with self.assertRaises(EOFError):
            self.exercise("crash")

    def test_cmm_parse_and_missing_argument_roundtrip(self):
        self.assertEqual(self.exercise("parse", profile="t32_lsp_mcp"), 6)

    def test_cmm_parse_cannot_pass_with_no_syntax_nodes(self):
        with self.assertRaisesRegex(AssertionError, "no syntax nodes"):
            self.exercise("parse-empty", profile="t32_lsp_mcp")

    def test_offline_command_lookup_roundtrip(self):
        self.assertEqual(self.exercise("commands", profile="t32_mcp"), 6)

    def test_tool_error_cannot_pass_as_command_result(self):
        with self.assertRaisesRegex(AssertionError, "tool error"):
            self.exercise("commands-error", profile="t32_mcp")

    def test_source_open_reads_exact_fixture(self):
        self.assertEqual(self.exercise("source", profile="simple_mcp_server"), 5)

    def test_source_open_cannot_pass_with_truncated_content(self):
        with self.assertRaisesRegex(AssertionError, "changed or truncated"):
            self.exercise("source-truncated", profile="simple_mcp_server")

    def test_language_query_resolves_return_type(self):
        self.assertEqual(self.exercise("query", profile="simple_lsp_mcp_server"), 5)

    def test_language_query_cannot_pass_with_wrong_type(self):
        with self.assertRaisesRegex(AssertionError, "resolve i64"):
            self.exercise("query-wrong", profile="simple_lsp_mcp_server")

    def exercise_cli(self, mode):
        """Checker subprocess fixtures only; never evidence for a native CLI."""
        real_popen = subprocess.Popen
        with tempfile.TemporaryDirectory() as directory:
            fixture = pathlib.Path(directory) / "cli.py"
            fixture.write_text('''import sys
mode, command = sys.argv[1:3]
if command == "--help":
    print("Usage: t32_cli <command>")
elif command == "cmm-commands":
    print("ENDDO End script")
else:
    actual = "different-command" if mode == "wrong-command" else command
    code = "OTHER" if mode == "wrong-code" else "T4001"
    print(code + ": Unknown command " + actual, file=sys.stderr)
    sys.exit(0 if mode == "zero-exit" else 1)
''', encoding="utf-8")

            def launch(args, **kwargs):
                return real_popen([sys.executable, str(fixture), mode, *args[1:]], **kwargs)

            with patch.object(acceptance.subprocess, "Popen", side_effect=launch):
                return acceptance.cli(fixture, 3, "t32_cli")

    def test_cli_unknown_command_has_failure_exit_and_exact_diagnostic(self):
        self.assertEqual(self.exercise_cli("valid"), 3)

    def test_cli_cannot_hide_unknown_command_with_zero_exit(self):
        with self.assertRaisesRegex(AssertionError, "returned success"):
            self.exercise_cli("zero-exit")

    def test_cli_rejects_unrelated_error_code(self):
        with self.assertRaisesRegex(AssertionError, "T4001"):
            self.exercise_cli("wrong-code")

    def test_cli_rejects_canned_unknown_command_diagnostic(self):
        with self.assertRaisesRegex(AssertionError, "actual command"):
            self.exercise_cli("wrong-command")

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
