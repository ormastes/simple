"""Checker contract doubles only; no compiler, GDB or native artifact is run."""
import importlib.util
import io
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch


def owner(filename, name):
    spec = importlib.util.spec_from_file_location(name, Path(__file__).with_name(filename))
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


wire = owner("phase4-tool-binary-acceptance.py", "missing_inventory_wire")
additional = owner("phase4-additional-binary-acceptance.py", "missing_inventory_additional")
bundle = owner("build-phase4-mcpgdb-bundle.py", "missing_inventory_bundle")


def replies():
    def response(number, result):
        return {"jsonrpc": "2.0", "id": number, "result": result}
    return [response(1, {"capabilities": {}, "protocolVersion": "2025-06-18", "serverInfo": {"name": "fixture"}}),
        response(2, {"tools": [{"name": name, "inputSchema": {"type": "object"}}
                               for name in wire.MCPGDB_REQUIRED_TOOLS]}),
        response(6, {"content": [{"type": "text", "text": json.dumps({
            "workspace_root": "fixture-private", "session_count": 0, "current_session": ""})}]}),
        response(7, {"content": [{"type": "text", "text": "[]"}]}),
        response(4, {"content": [{"type": "text", "text": json.dumps({
            "status": "ok", "transport": "gdb-mi2", "stdout_eof": True, "process_exit_code": 0,
            "cleanup": "owned-process-closed", "output": '~"GNU gdb (GDB) 18.1-fixture\\n"\n'
                "1^done\n"
                '~"This GDB was configured as follows: --host=x86_64-w64-mingw32\\n"\n'
                "2^done\n3^exit\n"})}]}),
        {"jsonrpc": "2.0", "id": 3, "error": {"code": -32601}}]


class ProcessDouble:
    def __init__(self, messages, eof_status=0):
        self.stdout = io.BytesIO(b"".join(json.dumps(value).encode() + b"\n" for value in messages))
        self.stdin = io.BytesIO()
        self.returncode = None
        self.eof_status = eof_status

    def poll(self):
        return self.returncode

    def wait(self, timeout):
        if self.returncode is None:
            self.returncode = self.eof_status
        return self.returncode

    def terminate(self):
        self.returncode = -15

    def kill(self):
        self.returncode = -9


class McpGdbCheckerContracts(unittest.TestCase):
    def run_profile(self, messages, eof_status=0):
        process = ProcessDouble(messages, eof_status)
        with patch.object(wire.subprocess, "Popen", return_value=process), patch("sys.stdout", new=io.StringIO()):
            count = wire.protocol(Path("explicit-checker-double"), "mcp", 2, "mcpgdb")
        self.assertTrue(process.stdin.closed)
        return count

    def test_complete_offline_lifecycle(self):
        self.assertEqual(self.run_profile(replies()), 8)

    def test_reject_missing_catalogue_tool(self):
        messages = replies()
        messages[1]["result"]["tools"].pop()
        with self.assertRaisesRegex(AssertionError, "catalogue incomplete"):
            self.run_profile(messages)

    def test_reject_nonempty_private_sessions(self):
        messages = replies()
        messages[3]["result"]["content"][0]["text"] = '[{"session_id":"stale"}]'
        with self.assertRaisesRegex(AssertionError, "session list must be empty"):
            self.run_profile(messages)

    def test_reject_missing_real_mi_tokens(self):
        messages = replies()
        payload = json.loads(messages[4]["result"]["content"][0]["text"])
        payload["output"] = "GNU GDB fixture\n1^done\n"
        messages[4]["result"]["content"][0]["text"] = json.dumps(payload)
        with self.assertRaisesRegex(AssertionError, "version/configuration output missing"):
            self.run_profile(messages)

    def test_reject_gdb_cleanup_failure(self):
        messages = replies()
        messages[4]["result"]["isError"] = True
        with self.assertRaisesRegex(AssertionError, "tool error"):
            self.run_profile(messages)

    def test_reject_frontend_eof_crash(self):
        with self.assertRaisesRegex(AssertionError, "EOF cleanup did not exit normally"):
            self.run_profile(replies(), 139)


class ReadinessCheckerContracts(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(prefix="phase4-missing-contract-")
        resolved = Path(self.temp.name).resolve()
        self.assertEqual(resolved.parent, Path(tempfile.gettempdir()).resolve())
        self.assertTrue(resolved.name.startswith("phase4-missing-contract-"))
        self.addCleanup(self.temp.cleanup)

    def evidence(self, mode):
        class Double:
            directory = Path(self.temp.name)
            checks = 0

            def run(self, name, command):
                payload = {"command": "t32-mcp-server", "status": "ready", "frontend": "full",
                           "server": "TRACE32 MCP Server", "version": "0.1.0"}
                if name == "ready-cold": payload["frontend"] = "cold"
                if name == "version": payload.update(status="ok", version="wrong" if mode == "bad-version" else "0.1.0")
                if name in ("unknown-option", "invalid-log-mode"):
                    diagnostic = "Unknown option: --unknown" if name == "unknown-option" else "invalid --log-mode: noisy"
                    (self.directory / (name + ".stderr")).write_text("" if mode == "no-diagnostic" else diagnostic)
                    return (139 if mode == "crash" else 1), ""
                return 0, json.dumps(payload)
        return Double()

    def test_actual_readiness_fields_and_normal_negatives(self):
        evidence = self.evidence("valid")
        additional.t32_mcp_server(Path("explicit-checker-double"), evidence)
        self.assertEqual(evidence.checks, 5)

    def test_reject_wrong_version(self):
        with self.assertRaisesRegex(AssertionError, "incorrect readiness/version"):
            additional.t32_mcp_server(Path("explicit-checker-double"), self.evidence("bad-version"))

    def test_reject_crash_as_negative(self):
        with self.assertRaisesRegex(AssertionError, "ordinary exit1"):
            additional.t32_mcp_server(Path("explicit-checker-double"), self.evidence("crash"))

    def test_reject_unrelated_negative(self):
        with self.assertRaisesRegex(AssertionError, "actual rejection diagnostic"):
            additional.t32_mcp_server(Path("explicit-checker-double"), self.evidence("no-diagnostic"))


class BundleBoundaryContracts(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(prefix="phase4-bundle-boundary-")
        self.root = Path(self.temp.name).resolve()
        self.assertEqual(self.root.parent, Path(tempfile.gettempdir()).resolve())
        self.assertTrue(self.root.name.startswith("phase4-bundle-boundary-"))
        self.addCleanup(self.temp.cleanup)

    def test_reject_changed_pin(self):
        path = self.root / "explicit-data-only.fixture"
        path.write_bytes(b"not an executable")
        with self.assertRaisesRegex(ValueError, "SHA mismatch"):
            bundle.pin(path, "0" * 64)

    def test_reject_known_dll_impersonation(self):
        for name in ("KERNEL32.dll", "api-ms-win-core-test.dll"):
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "impersonate"):
                bundle.reject_windows_system_dependency(Path(name), self.root)

    def test_reject_unlisted_system32_name(self):
        system = self.root / "System32"
        system.mkdir()
        (system / "other-os-provider.dll").write_bytes(b"fixture system file")
        with self.assertRaisesRegex(ValueError, "impersonate"):
            bundle.reject_windows_system_dependency(Path("other-os-provider.dll"), self.root)

    def test_private_non_os_dependency_allowed(self):
        bundle.reject_windows_system_dependency(Path("libgmp-10.dll"), self.root)

    def test_physical_ignored_spl_bytes_are_bound(self):
        app = self.root / "src/app"
        app.mkdir(parents=True)
        (app / "main.spl").write_bytes(b"tracked source fixture")
        library = self.root / "src/lib/materialized_alias"
        library.mkdir(parents=True)
        alias = library / "ignored.spl"
        alias.write_bytes(b"physical alias fixture")
        with patch.object(bundle.subprocess, "check_output", return_value=b"src/app/main.spl\0"):
            inputs = dict(bundle.source_pool(self.root))
        self.assertEqual(inputs["src/lib/materialized_alias/ignored.spl"], bundle.digest(alias))

    def test_tracked_source_escape_rejected(self):
        checkout = self.root / "checkout"
        checkout.mkdir()
        (self.root / "outside.spl").write_bytes(b"outside fixture")
        with patch.object(bundle.subprocess, "check_output", return_value=b"../outside.spl\0"):
            with self.assertRaisesRegex(ValueError, "escapes checkout"):
                bundle.source_pool(checkout)


if __name__ == "__main__":
    unittest.main()
