"""Host synthetic harness controls only; never native-product qualification.

Set T32_ACCEPTANCE_HARNESS to the assembled candidate checker before running.
Every apparent executable is a test header; Popen is redirected to Python.
Temporary checker evidence is discarded and cannot admit a native product.
"""
import copy
import importlib.util
import os
import pathlib
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

HARNESS = pathlib.Path(os.environ.get("T32_ACCEPTANCE_HARNESS", str(pathlib.Path(__file__).with_name("phase4-tool-binary-acceptance.py"))))
SPEC = importlib.util.spec_from_file_location("t32_candidate_acceptance", HARNESS)
acceptance = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(acceptance)

SERVER = r'''
import json, pathlib, sys, time
mode, log = sys.argv[1:3]
while True:
    line = sys.stdin.buffer.readline()
    if not line:
        if mode == "eof-hang": time.sleep(20)
        sys.exit(9 if mode == "eof-nonzero" else 0)
    framed = line.startswith(b"Content-Length:")
    if framed:
        size = int(line.split(b":", 1)[1])
        assert sys.stdin.buffer.readline() == b"\r\n"
        message = json.loads(sys.stdin.buffer.read(size))
    else:
        message = json.loads(line)
    with open(log, "a", encoding="utf-8") as stream:
        stream.write(json.dumps({"framed": framed, "method": message["method"]}) + "\n")
    if framed and mode == "reject-framed": sys.exit(8)
    if "id" not in message: continue
    method = message["method"]
    result = {"capabilities": {}, "protocolVersion": "2025-06-18", "serverInfo": {"name": "synthetic-host-only"}}
    if method == "tools/list":
        tools = [{"name": name, "inputSchema": {"type": "object"}}
                 for name in ("t32_cmm_commands", "t32_cmm_validate")]
        if mode == "first-empty" or (mode == "second-empty" and framed): tools = []
        result = {"tools": tools}
    if method == "tools/call":
        args = message["params"]["arguments"]
        name = message["params"]["name"]
        if name == "t32_cmm_commands":
            assert args["search"] == "ENDDO"
            payload = {"count": 1, "commands": [{"name": "MISSING" if mode == "missing-enddo" else "ENDDO"}]}
        else:
            assert name == "t32_cmm_validate"
            assert args == {"source": 'DIALOG.OK "acceptance"\n', "mode": "report"}
            payload = {"classification": "wrong" if mode == "wrong-dialog" else "needs_manual_rewrite",
                       "finding_count": 1, "findings": [{"command": "DIALOG.OK", "severity": "BLOCK"}]}
        result = {"content": [{"type": "text", "text": json.dumps(payload)}]}
    reply = {"jsonrpc": "2.0", "id": message["id"], "result": result}
    if method == "phase4/unknown-method":
        reply = {"jsonrpc": "2.0", "id": message["id"], "error": {"code": -32601}}
    body = json.dumps(reply).encode()
    if (framed and mode != "mismatched-response") or mode == "always-framed":
        sys.stdout.buffer.write(b"Content-Length: " + str(len(body)).encode() + b"\r\n\r\n" + body)
    else:
        sys.stdout.buffer.write(body + b"\n")
    sys.stdout.buffer.flush()
'''


class T32DualTransportProposalTests(unittest.TestCase):
    def exercise_main(self, mode):
        real_popen = subprocess.Popen
        real_serializer = acceptance.performance_sdn
        children, snapshots = [], []
        with tempfile.TemporaryDirectory(prefix="host-only-t32-") as directory:
            directory = pathlib.Path(directory)
            fixture, binary = directory / "server.py", directory / "header-only.exe"
            evidence, log = directory / "synthetic-only.sdn", directory / "wire.log"
            fixture.write_text(SERVER, encoding="utf-8")
            binary.write_bytes(b"MZsynthetic header only; never executed")

            def launch(argv, **kwargs):
                self.assertEqual(pathlib.Path(argv[0]), binary.resolve())
                child = real_popen([sys.executable, str(fixture), mode, str(log)], **kwargs)
                children.append(child)
                return child

            def serialize(observations, *args, **kwargs):
                if not args and not kwargs:
                    snapshots.append(copy.deepcopy(observations))
                return real_serializer(observations, *args, **kwargs)

            argv = [str(HARNESS), "--binary", str(binary), "--kind", "mcp",
                    "--profile", "t32_mcp", "--timeout", "0.8", "--evidence", str(evidence)]
            with patch.object(sys, "argv", argv), \
                    patch.object(acceptance.subprocess, "Popen", side_effect=launch), \
                    patch.object(acceptance, "root_peak_working_set", side_effect=lambda child: (child.pid, None)), \
                    patch.object(acceptance, "performance_sdn", side_effect=serialize):
                status = acceptance.main()
            for child in children:
                self.assertIsNotNone(child.poll(), "synthetic child was not reaped")
            records = [__import__("json").loads(line) for line in log.read_text().splitlines()]
            return status, snapshots[0], evidence.read_text(), records, [child.pid for child in children]

    def test_both_transports_and_both_metric_sets_survive(self):
        status, observations, evidence, records, pids = self.exercise_main("valid")
        self.assertEqual(status, 0)
        self.assertEqual(len(pids), 2)
        self.assertIn("checks: 14", evidence)
        sessions = observations["transport_sessions"]
        self.assertEqual(set(sessions), {"json_lines", "content_length"})
        for label, pid in zip(("json_lines", "content_length"), pids):
            session = sessions[label]
            self.assertEqual(session["peak_rss_bytes"], pid)
            self.assertIsNotNone(session["spawn_to_initialize_ready_ms"])
            self.assertEqual([item["method"] for item in session["request_latencies"]],
                             ["initialize", "tools/list", "tools/call", "tools/call", "phase4/unknown-method"])
            self.assertTrue(all(item["client_round_trip_ms"] >= 0 for item in session["request_latencies"]))
            self.assertIn("    " + label + ":", evidence)
            self.assertIn("      peak_rss_bytes: " + str(pid), evidence)
        self.assertIsNot(sessions["json_lines"]["request_latencies"], sessions["content_length"]["request_latencies"])
        self.assertEqual({record["framed"] for record in records}, {False, True})
        for framed in (False, True):
            methods = [record["method"] for record in records if record["framed"] == framed]
            self.assertIn("initialize", methods)
            self.assertEqual(methods.count("tools/call"), 2)

    def test_first_failure_preserves_partial_metrics_and_null_unstarted_transport(self):
        status, observations, evidence, records, pids = self.exercise_main("first-empty")
        self.assertEqual(status, 1)
        self.assertEqual(len(pids), 1)
        sessions = observations["transport_sessions"]
        self.assertEqual(sessions["json_lines"]["peak_rss_bytes"], pids[0])
        self.assertEqual(len(sessions["json_lines"]["request_latencies"]), 2)
        self.assertEqual(sessions["content_length"], {})
        self.assertIn("    content_length: null", evidence)

    def test_second_failure_preserves_complete_first_and_partial_second_metrics(self):
        status, observations, evidence, records, pids = self.exercise_main("second-empty")
        self.assertEqual(status, 1)
        self.assertEqual(len(pids), 2)
        sessions = observations["transport_sessions"]
        self.assertEqual(len(sessions["json_lines"]["request_latencies"]), 5)
        self.assertEqual(len(sessions["content_length"]["request_latencies"]), 2)
        self.assertEqual(sessions["json_lines"]["peak_rss_bytes"], pids[0])
        self.assertEqual(sessions["content_length"]["peak_rss_bytes"], pids[1])
        for pid in pids:
            self.assertIn("      peak_rss_bytes: " + str(pid), evidence)

    def test_framed_response_mismatch_is_rejected(self):
        status, observations, evidence, records, pids = self.exercise_main("mismatched-response")
        self.assertEqual(status, 1)
        self.assertEqual(len(pids), 2)
        self.assertIn("response must be framed", evidence)

    def test_always_framed_peer_cannot_claim_json_lines(self):
        status, observations, evidence, records, pids = self.exercise_main("always-framed")
        self.assertEqual(status, 1)
        self.assertEqual(len(pids), 1)
        self.assertIn("JSON Lines response must not use Content-Length framing", evidence)
        self.assertIn("    content_length: null", evidence)

    def test_second_transport_cannot_be_skipped(self):
        status, observations, evidence, records, pids = self.exercise_main("reject-framed")
        self.assertEqual(status, 1)
        self.assertEqual(len(pids), 2)
        self.assertTrue(any(record["framed"] for record in records))

    def test_nonzero_eof_is_rejected(self):
        status, observations, evidence, records, pids = self.exercise_main("eof-nonzero")
        self.assertEqual(status, 1)
        self.assertIn("EOF cleanup did not exit normally", evidence)

    def test_hanging_eof_is_rejected_and_reaped(self):
        status, observations, evidence, records, pids = self.exercise_main("eof-hang")
        self.assertEqual(status, 1)
        self.assertIn("TimeoutExpired", evidence)

    def test_real_payload_negative_controls_remain_failures(self):
        for mode, diagnostic in (("missing-enddo", "did not return ENDDO"),
                                 ("wrong-dialog", "did not classify a blocking dialog")):
            with self.subTest(mode=mode):
                status, observations, evidence, records, pids = self.exercise_main(mode)
                self.assertEqual(status, 1)
                self.assertIn(diagnostic, evidence)


if __name__ == "__main__":
    unittest.main()
