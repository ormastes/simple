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
            import hashlib
            from pathlib import Path
            arguments = message["params"]["arguments"]
            path = Path(arguments["path"])
            rejected = False
            if not path.exists():
                payload = {"status": "error", "reason": "bounded_regular_file_read_failed"}
                rejected = True
            else:
                source = path.read_text(encoding="utf-8")
                snapshot = hashlib.sha256(source.encode()).hexdigest()
                if arguments.get("snapshot_id") and arguments["snapshot_id"] != snapshot:
                    payload = {"status": "stale", "reason": "source_snapshot_changed"}
                    rejected = True
                else:
                    if mode == "source-truncated": source = source[:3]
                    payload = {"status": "ok", "mode": "raw", "source_text": source,
                               "provider_level": "L0", "snapshot_id": snapshot}
            result = {"content": [{"type": "text", "text": json.dumps(payload)}]}
            if rejected: result["isError"] = True
        if mode.startswith("query"):
            from pathlib import Path
            arguments = message["params"]["arguments"]
            malformed = arguments["line"] < 0 or not isinstance(arguments["character"], int)
            if malformed:
                result = {"isError": True, "content": [{"type": "text", "text": "Missing required argument: file/line/character"}]}
            else:
                source = Path(arguments["file"]).read_text(encoding="utf-8")
                kind = "text" if mode == "query-wrong" or "-> text" in source else "i64"
                result = {"content": [{"type": "text", "text": "Type: " + kind}]}
    reply = {"jsonrpc": "2.0", "id": message["id"], "result": result}
    if method == "phase4/unknown-method" and mode != "bad-negative":
        reply = {"jsonrpc": "2.0", "id": message["id"], "error": {"code": -32601}}
    if mode == "crash": sys.exit(7)
    body = json.dumps(reply).encode()
    if mode.startswith("lsp"):
        sys.stdout.buffer.write(b"Content-Length: " + str(len(body)).encode() + b"\\r\\n\\r\\n" + body)
    else: sys.stdout.buffer.write(body + b"\\n")
    sys.stdout.buffer.flush()
if mode == "parse-eof-hang":
    import time
    time.sleep(30)
if mode == "parse-eof-nonzero": sys.exit(7)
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
        self.assertEqual(self.exercise("parse", profile="t32_lsp_mcp"), 7)

    def test_cmm_parse_cannot_pass_with_no_syntax_nodes(self):
        with self.assertRaisesRegex(AssertionError, "no syntax nodes"):
            self.exercise("parse-empty", profile="t32_lsp_mcp")

    def test_offline_command_lookup_roundtrip(self):
        self.assertEqual(self.exercise("commands", profile="t32_mcp"), 7)

    def test_tool_error_cannot_pass_as_command_result(self):
        with self.assertRaisesRegex(AssertionError, "tool error"):
            self.exercise("commands-error", profile="t32_mcp")

    def test_source_open_reads_exact_fixture(self):
        self.assertEqual(self.exercise("source", profile="simple_mcp_server"), 8)

    def test_source_open_cannot_pass_with_truncated_content(self):
        with self.assertRaisesRegex(AssertionError, "changed or truncated"):
            self.exercise("source-truncated", profile="simple_mcp_server")

    def test_language_query_resolves_return_type(self):
        self.assertEqual(self.exercise("query", profile="simple_lsp_mcp_server"), 8)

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
    search = sys.argv[3:]
    if mode == "ignores-filter":
        print("CMM Commands (2 matches)\\nENDDO End script\\nData.dump Dump")
    elif search == ["--search=ENDDO"] or mode == "ignores-empty":
        print("CMM Commands (1 matches)\\nENDDO End script")
    else:
        print("CMM Commands (0 matches)")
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
        self.assertEqual(self.exercise_cli("valid"), 4)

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


class ProtocolMetricsTests(unittest.TestCase):
    def test_matching_reply_and_ready_boundaries_use_same_session(self):
        observations = {}
        clock = iter((10.0, 10.1, 10.3, 10.4))
        with patch.object(acceptance, "root_peak_working_set", return_value=(1234, None)):
            metrics = acceptance.ProtocolMetrics(observations, lambda: next(clock))
            metrics.attach(object())
            metrics.sent(None, "notification")
            metrics.sent(7, "initialize")
            metrics.received(99, "response")
            metrics.received(7, "response")
            metrics.ready()
            metrics.finish()
        self.assertAlmostEqual(observations["spawn_to_initialize_ready_ms"], 400)
        self.assertAlmostEqual(observations["request_latencies"][0]["client_round_trip_ms"], 200)
        self.assertEqual(len(observations["request_latencies"]), 1)
        self.assertEqual(observations["peak_rss_bytes"], 1234)

    def test_memory_unavailable_is_null_with_reason_not_a_pass(self):
        observations = {}
        with patch.object(acceptance, "root_peak_working_set", return_value=(None, "query unavailable")):
            metrics = acceptance.ProtocolMetrics(observations)
            metrics.attach(object())
            metrics.sent(2, "tools/list")
            metrics.finish()
        self.assertIsNone(observations["peak_rss_bytes"])
        self.assertEqual(observations["memory_observation_error"], "query unavailable")
        self.assertEqual(observations["request_latencies"][0]["outcome"], "incomplete")
        self.assertIn("peak_rss_bytes: null", acceptance.performance_sdn(observations))
        self.assertIn("no warm-start, tree RSS or NFR performance PASS", observations["qualification"])

    def test_peak_root_memory_retains_largest_observation(self):
        observations = {}
        with patch.object(acceptance, "root_peak_working_set", side_effect=((400, None), (200, None))):
            metrics = acceptance.ProtocolMetrics(observations)
            metrics.attach(object())
            metrics.finish()
        self.assertEqual(observations["peak_rss_bytes"], 400)

    def test_protocol_metrics_do_not_add_wire_requests_or_checks(self):
        real_popen = subprocess.Popen
        with tempfile.TemporaryDirectory() as directory:
            fixture = pathlib.Path(directory) / "server.py"
            fixture.write_text(SERVER, encoding="utf-8")
            observations = {}
            def launch(args, **kwargs):
                return real_popen([sys.executable, str(fixture), "valid"], **kwargs)
            with patch.object(acceptance.subprocess, "Popen", side_effect=launch), \
                    patch.object(acceptance, "root_peak_working_set", return_value=(None, "fixture host")):
                checks = acceptance.protocol(fixture, "mcp", 3, performance_observations=observations)
        self.assertEqual(checks, 4)
        self.assertEqual([item["id"] for item in observations["request_latencies"]], [1, 2, 3])
        self.assertIsNotNone(observations["spawn_to_initialize_ready_ms"])


class LspWorkerPrerequisiteTests(unittest.TestCase):
    def test_existing_posix_collectors_receive_pinned_directory_descriptors(self):
        for platform, prefix in (("linux", "/proc/" + str(acceptance.os.getpid()) + "/fd/"),
                                 ("darwin", "/dev/fd/")):
            with self.subTest(platform=platform), patch.object(acceptance.os, "open", return_value=17):
                parent, descriptor = acceptance.collector_output_parent(pathlib.Path("fixture-directory"), platform)
                self.assertEqual((parent, descriptor), (prefix + "17", 17))

    def exercise_mcp_missing(self, mode="valid"):
        server = r'''
import json, os, sys
from pathlib import Path
for line in sys.stdin:
    request = json.loads(line)
    if 'id' not in request: continue
    method = request['method']
    error = None
    result = {'capabilities': {}, 'protocolVersion': '2025-06-18', 'serverInfo': {}}
    if method == 'tools/list': result = {'tools': [{'name': 'lsp_type_at', 'inputSchema': {}}]}
    if method == 'tools/call':
        args = request['params']['arguments']
        missing = not Path(args['file']).exists()
        malformed = args['line'] < 0 or not isinstance(args['character'], int)
        text = ('Missing required argument: file/line/character' if malformed else
                'command failed with exit code 1: No symbol found at ' + args['file'] + ':1' if missing else
                'Type: text' if '-> text' in Path(args['file']).read_text() else 'Type: i64')
        if missing and sys.argv[1] == 'wrong-text': text = 'Type: i64'
        result = {'content': [{'type': 'text', 'text': text}]}
        if malformed or (missing and sys.argv[1] == 'wrong-envelope'): result['isError'] = True
    reply = {'jsonrpc': '2.0', 'id': request['id'], 'result': result}
    if method == 'phase4/unknown-method': reply = {'jsonrpc': '2.0', 'id': request['id'], 'error': {'code': -32601}}
    print(json.dumps(reply), flush=True)
'''
        real_popen = subprocess.Popen
        with tempfile.TemporaryDirectory() as directory:
            fixture = pathlib.Path(directory) / "server.py"
            fixture.write_text(server)
            missing = pathlib.Path(directory) / "absent.spl"
            observations = {}
            def launch(args, **kwargs):
                self.assertEqual(kwargs["env"]["SIMPLE_BINARY"], str(fixture))
                return real_popen([sys.executable, str(fixture), mode], **kwargs)
            with patch.object(acceptance.subprocess, "Popen", side_effect=launch):
                checks = acceptance.protocol(fixture, "mcp", 3, "simple_lsp_mcp_server",
                    dict(acceptance.os.environ, SIMPLE_BINARY=str(fixture)), observations, missing)
            self.assertEqual(checks, 9)
            self.assertEqual([item["id"] for item in observations["request_latencies"]], [1, 2, 4, 5, 6, 7, 8, 3])

    def test_missing_query_ordinary_error_keeps_server_usable(self):
        self.exercise_mcp_missing()

    def test_missing_query_rejects_invented_tool_error_envelope(self):
        with self.assertRaisesRegex(AssertionError, "tool error flag"):
            self.exercise_mcp_missing("wrong-envelope")

    def test_missing_query_rejects_success_text(self):
        with self.assertRaisesRegex(AssertionError, "missing LSP worker query contract"):
            self.exercise_mcp_missing("wrong-text")

    def test_product_cli_sets_same_image_worker_before_server(self):
        with tempfile.TemporaryDirectory() as directory:
            root = pathlib.Path(directory)
            binary = root / "native-command-double"
            binary.write_bytes(b"MZ-native-command-double-only")
            receipt = root / "acceptance.sdn"
            environment = {"SIMPLE_BINARY": str(binary)}
            missing = root / "absent.spl"
            argv = ["checker", "--binary", str(binary), "--kind", "mcp", "--profile", "simple_lsp_mcp_server",
                    "--evidence", str(receipt)]
            with patch.object(sys, "argv", argv), \
                    patch.object(acceptance, "lsp_worker_prerequisite", return_value=(environment, missing)) as prerequisite, \
                    patch.object(acceptance, "protocol", return_value=9) as protocol:
                code = acceptance.main()
            self.assertEqual(code, 0)
            self.assertEqual(prerequisite.call_args.args[:2], (binary.resolve(), acceptance.hashlib.sha256(binary.read_bytes()).hexdigest()))
            self.assertEqual(protocol.call_args.args[4], environment)
            self.assertEqual(protocol.call_args.args[6], missing)

    def exercise(self, mode="valid"):
        with tempfile.TemporaryDirectory() as directory:
            root = pathlib.Path(directory)
            binary = root / "native-command-double"
            binary.write_bytes(b"MZ-direct-worker-fixture-not-product")
            expected_hash = acceptance.hashlib.sha256(binary.read_bytes()).hexdigest()
            commands = []
            def run(command, **kwargs):
                commands.append(command)
                options = dict(part[2:].split("=", 1) for part in command if part.startswith("--") and "=" in part)
                target = pathlib.Path(options["output-parent"])
                missing = options["log-leaf"].startswith("worker-missing")
                argv = command[command.index("--") + 1:]
                self.assertEqual(argv[:3], [str(binary), "src/app/lsp/lsp_query.spl", "type-at"])
                self.assertEqual(argv[-2:], ["1", "5"])
                self.assertEqual(options["timeout-seconds"], "3")
                code = 1 if missing else 0
                if missing and mode == "crash": code = 139
                output = "No symbol found at " + argv[3] + ":1\n" if missing else "Type: i64\n"
                if missing and mode == "wrong-diagnostic": output = "worker crashed\n"
                log = target / options["log-leaf"]
                log.write_text(output, encoding="utf-8")
                receipt = dict(schema="simple-bounded-process-log-v1", status="complete", raw_status=str(code),
                    reason="child-exit", max_bytes="4194304", bytes_captured=str(len(log.read_bytes())),
                    timeout_seconds="3", term_grace_seconds="5", combined_stream="stdout-stderr", artifact_limit="none",
                    log_leaf=log.name, log_sha256=acceptance.hashlib.sha256(log.read_bytes()).hexdigest(), process_group="setsid")
                if acceptance.os.name == "nt":
                    receipt.update(native_exit_status=str(code), process_group="windows-job", termination="job-terminate",
                        root_exit_policy="wait-job", helper_sha256=options["helper-sha256"], cleanup_status="not-needed",
                        cleanup_wait_code="not-observed", cleanup_last_error="not-observed", bound_raw_status="not-observed",
                        job_remnants_terminated="no", command_environment="inherited", environment_sha256="inherited")
                (target / options["receipt-leaf"]).write_text("".join(key + "=" + value + "\n" for key, value in receipt.items()))
                if missing and mode == "changed-image": binary.write_bytes(b"MZ-changed-command-double")
                return subprocess.CompletedProcess(command, code)
            with patch.object(acceptance.subprocess, "run", side_effect=run):
                environment, missing = acceptance.lsp_worker_prerequisite(binary, expected_hash, 2.5, root / "evidence")
            self.assertEqual(environment["SIMPLE_BINARY"], str(binary))
            self.assertFalse(missing.exists())
            self.assertEqual(len(commands), 2)

    def test_same_native_image_positive_and_missing_exit_contracts(self):
        self.exercise()

    def test_direct_probes_consume_full_canonical_owner_receipts(self):
        self.exercise("full-canonical-receipt")

    def test_missing_worker_crash_is_not_a_valid_negative(self):
        with self.assertRaisesRegex(AssertionError, "bounded native status"):
            self.exercise("crash")

    def test_missing_worker_diagnostic_must_match_source_contract(self):
        with self.assertRaisesRegex(AssertionError, "source contract mismatch"):
            self.exercise("wrong-diagnostic")

    def test_same_image_binding_is_rehashed_after_direct_probes(self):
        with self.assertRaisesRegex(AssertionError, "image bytes changed"):
            self.exercise("changed-image")


class LspWorkerReceiptTests(unittest.TestCase):
    def exercise(self, windows, changes=None, duplicate=False, tamper_log=False):
        with tempfile.TemporaryDirectory() as directory:
            root = pathlib.Path(directory)
            log, receipt = root / "worker.log", root / "worker.env"
            log.write_bytes(b"No symbol found at absent.spl:1\n")
            values = dict(schema="simple-bounded-process-log-v1", status="complete", reason="child-exit", raw_status="1",
                max_bytes="4194304", bytes_captured=str(len(log.read_bytes())), timeout_seconds="3", term_grace_seconds="5",
                combined_stream="stdout-stderr", artifact_limit="none", log_leaf=log.name,
                log_sha256=acceptance.hashlib.sha256(log.read_bytes()).hexdigest(), process_group="setsid")
            if windows:
                values.update(native_exit_status="1", process_group="windows-job", termination="job-terminate",
                    root_exit_policy="wait-job", helper_sha256="fixture-helper-hash", cleanup_status="not-needed",
                    cleanup_wait_code="not-observed", cleanup_last_error="not-observed", bound_raw_status="not-observed",
                    job_remnants_terminated="no", command_environment="inherited", environment_sha256="inherited")
            values.update(changes or {})
            receipt.write_text("".join(key + "=" + value + "\n" for key, value in values.items())
                + ("raw_status=1\n" if duplicate else ""))
            if tamper_log: log.write_bytes(b"different raw output\n")
            return acceptance.validate_lsp_worker_receipt(receipt, log, 1, 3, "fixture-helper-hash", windows)

    def test_canonical_platform_specific_receipts_match_real_log(self):
        for windows in (False, True):
            with self.subTest(windows=windows):
                self.assertEqual(self.exercise(windows), "No symbol found at absent.spl:1\n")

    def test_duplicate_authority_field_is_rejected(self):
        with self.assertRaisesRegex(AssertionError, "duplicate"):
            self.exercise(True, duplicate=True)

    def test_actual_log_and_configured_cap_are_bound_to_receipt(self):
        for changes, tampered in (({}, True), ({"max_bytes": "1"}, False), ({"bytes_captured": "0"}, False)):
            with self.subTest(changes=changes, tampered=tampered), self.assertRaisesRegex(AssertionError, "receipt does not match"):
                self.exercise(False, changes, tamper_log=tampered)

    def test_windows_job_helper_cleanup_and_wait_policy_are_required(self):
        for key, value in (("helper_sha256", "other-helper"), ("cleanup_status", "unreaped"),
                           ("root_exit_policy", "terminate-job"), ("native_exit_status", "139"), ("process_group", "setsid")):
            with self.subTest(field=key), self.assertRaisesRegex(AssertionError, "receipt does not match"):
                self.exercise(True, {key: value})

    def test_posix_owner_process_group_contract_is_required(self):
        with self.assertRaisesRegex(AssertionError, "POSIX process group"):
            self.exercise(False, {"process_group": "none"})


class GdbMiReceiptAdmissionTests(unittest.TestCase):
    # Retained provider run46308612411, artifact15329481492; no GDB execution.
    RETAINED_SHA256 = "f848089e5c35c2792957d7795f98fdc6bceab32b7547f69f453c1ff5764de522"
    RETAINED = b'D:\\a\\simple\\simple\\build\\phase4-gdb-provider\\windows-x86_64-gnu-gdb\\prefix\\ucrt64\\bin\\gdb.exe: \xe2\x9a\xa0\xef\xb8\x8f warning: Couldn\'t determine a path for the index cache directory.\r\n=thread-group-added,id="i1"\n~"GNU gdb (GDB) 18.1\\n"\n~"Copyright (C) 2026 Free Software Foundation, Inc.\\n"\n~"License GPLv3+: GNU GPL version 3 or later <http://gnu.org/licenses/gpl.html>\\nThis is free software: you are free to change and redistribute it.\\nThere is NO WARRANTY, to the extent permitted by law."\n~"\\nType \\""\n~"show copying\\" and \\"show warranty\\" for details.\\n"\n~"This GDB was configured as \\"x86_64-w64-mingw32\\".\\n"\n~"Type \\"show configuration\\" for configuration details.\\n"\n~"For bug reporting instructions, please see:\\n"\n~"<https://www.gnu.org/software/gdb/bugs/>.\\n"\n~"\\n"\n1^done\n2^done,features=["frozen-varobjs","pending-breakpoints","thread-info","data-read-memory-bytes","breakpoint-notifications","ada-task-info","language-option","info-gdb-mi-command","undefined-command-error-code","exec-run-start-option","data-disassemble-a-option","simple-values-ref-types","python"]\n3^exit\n'

    def test_retained_native_transcript_and_line_endings(self):
        import hashlib
        self.assertEqual(hashlib.sha256(self.RETAINED).hexdigest(), self.RETAINED_SHA256)
        # Collector combined stderr/stdout; the first CRLF line is the retained
        # index-cache warning, not an MI record. Do not silently admit it.
        combined = self.RETAINED.decode("utf-8")
        self.assertFalse(acceptance.mcpgdb_gdb_mi_receipts_valid_v1(combined))
        warning, separator, transcript = combined.partition("\r\n")
        self.assertTrue(separator and warning.endswith("Couldn't determine a path for the index cache directory."))
        self.assertTrue(acceptance.mcpgdb_gdb_mi_receipts_valid_v1(transcript))
        lf = transcript.replace("\r\n", "\n")
        self.assertTrue(acceptance.mcpgdb_gdb_mi_receipts_valid_v1(lf.replace("\n", "\r\n")))
        self.assertTrue(acceptance.mcpgdb_gdb_mi_receipts_valid_v1(
            '=thread-group-added,id="i1"\n~"markers 1^error 3^exit"\n*stopped,reason="done"\n'
            '+download,section="x"\n(gdb) \n1^done\n2^done,features=[]\n3^exit'))

        self.assertTrue(acceptance.mcpgdb_gdb_mi_receipts_valid_v1(
            '~"GDB café 日本語 🐛 1^error"\r\n1^done\r\n2^done\r\n3^exit\r\n'))

    def test_version_configuration_are_bound_to_command_intervals(self):
        version = '~"GNU gdb (GDB) 18.1\\n"\n'
        configuration = '~"This GDB was configured as follows:\\n"\n'
        for transcript, expected in (
            (version + '1^done\n' + configuration + '2^done\n3^exit\n', True),
            (version + '1^done\n2^done\n3^exit\n', False),
            (version + configuration + '1^done\n2^done\n3^exit\n', False),
            (version.replace('~', '&') + '1^done\n' + configuration + '2^done\n3^exit\n', False),
        ):
            with self.subTest(transcript=transcript):
                self.assertEqual(acceptance.mcpgdb_gdb_mi_receipts_valid_v1(transcript, diagnostics=True), expected)
        oversize = '~"' + '\U0001f41b' * 262144 + '"\n1^done\n2^done\n3^exit\n'
        self.assertFalse(acceptance.mcpgdb_gdb_mi_receipts_valid_v1(oversize))

    def test_stream_markers_cannot_replace_result_records(self):
        for text in ('~"1^done 2^done 3^exit"\n', '@"1^done"\n&"2^done 3^exit"\n',
                     '1^done\n~"2^done"\n3^exit\n'):
            with self.subTest(text=text):
                self.assertFalse(acceptance.mcpgdb_gdb_mi_receipts_valid_v1(text))

    def test_every_unexpected_or_malformed_result_is_rejected(self):
        good = "1^done\n2^done\n3^exit\n"
        for text in ("", "1^done\n2^done\n", "2^done\n1^done\n3^exit\n",
                     good + "1^done\n", "1^error\n" + good, good + "4^unknown\n",
                     good + "^done\n", good + "4^done\n", good + "1^\n"):
            with self.subTest(text=text):
                self.assertFalse(acceptance.mcpgdb_gdb_mi_receipts_valid_v1(text))
        for header in ("01^done", "11^done", "+1^done", "-1^done", " 1^done", "1^done_extra",
                       "1^doneSuffix", "1^done ", "1^done;value", "1^done^error", "1^error", "1^running", "１^done", "1^döne", "1^done🐛"):
            with self.subTest(header=header):
                self.assertFalse(acceptance.mcpgdb_gdb_mi_receipts_valid_v1(header + "\n2^done\n3^exit\n"))


class ProductAcceptanceGapTests(unittest.TestCase):
    """Python subprocess fixtures exercise harness contracts, never native admission."""
    def test_t32_cli_checks_filtered_and_empty_catalogues(self):
        self.assertEqual(ProtocolAcceptanceTests.exercise_cli(self, "valid"), 4)

    def test_t32_cli_rejects_ignored_filter(self):
        with self.assertRaisesRegex(AssertionError, "did not filter"):
            ProtocolAcceptanceTests.exercise_cli(self, "ignores-filter")

    def test_t32_cli_rejects_catalogue_for_absent_nonce(self):
        with self.assertRaisesRegex(AssertionError, "no-match lookup returned catalogue"):
            ProtocolAcceptanceTests.exercise_cli(self, "ignores-empty")

    def test_t32_lsp_requires_natural_eof_native_zero(self):
        self.assertEqual(ProtocolAcceptanceTests.exercise(self, "parse", profile="t32_lsp_mcp"), 7)

    def test_t32_lsp_rejects_nonzero_after_eof(self):
        with self.assertRaisesRegex(AssertionError, "stdin EOF did not exit normally"):
            ProtocolAcceptanceTests.exercise(self, "parse-eof-nonzero", profile="t32_lsp_mcp")

    def test_t32_lsp_rejects_hanging_after_eof(self):
        with self.assertRaises(subprocess.TimeoutExpired):
            ProtocolAcceptanceTests.exercise(self, "parse-eof-hang", profile="t32_lsp_mcp")


if __name__ == "__main__":
    unittest.main()
