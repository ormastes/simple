#!/usr/bin/env python3
"""Exercise an actual tool executable over held-open stdio; retain SDN evidence."""
import argparse
import hashlib
import json
import math
import os
import pathlib
import queue
import re
import secrets
import shutil
import subprocess
import sys
import threading
import time

MCPGDB_REQUIRED_TOOLS = frozenset(("debug_backend_probe", "workspace_open", "workspace_status", "clangd_open",
    "debug_session_create", "debug_session_list", "debug_session_select", "debug_session_close", "debug_launch",
    "debug_attach", "debug_connect_remote", "debug_disconnect", "debug_restart", "debug_continue", "debug_pause",
    "debug_step_in", "debug_step_over", "debug_step_out", "breakpoint_set", "breakpoint_remove", "breakpoint_list",
    "thread_list", "frame_list", "frame_select", "variable_list", "evaluate", "register_read", "register_write",
    "memory_read", "memory_write", "debug_command_run", "clangd_definition", "clangd_references", "clangd_hover",
    "clangd_completion", "clangd_type_definition", "clangd_symbols", "clangd_diagnostics"))


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def mcpgdb_gdb_mi_receipts_valid_v1(output: str, *, diagnostics: bool = False) -> bool:
    """Require exact ordered raw result headers; stream/OOB text is not a receipt."""
    if not isinstance(output, str):
        return False
    try:
        if len(output.encode("utf-8")) > 1048576:
            return False
    except UnicodeEncodeError:
        return False
    results = []
    version_seen = configuration_seen = False
    for original in output.split("\n"):
        line = original[:-1] if original.endswith("\r") else original
        if line in ("", "(gdb)", "(gdb) "):
            continue
        if line[0] in "~@&":
            if len(line) < 3 or line[1] != '"' or line[-1] != '"':
                return False
            if line[0] == "~":
                if not results and line.startswith(('~"GNU gdb ', '~"GNU GDB ')):
                    version_seen = True
                if len(results) == 1 and line.startswith('~"This GDB was configured as follows:'):
                    configuration_seen = True
            continue
        record = re.fullmatch(r"([0-9]*)([\^*+=])([A-Za-z][A-Za-z0-9_-]*)(?:,.*)?", line)
        if record is None:
            return False
        token, kind, cls = record.groups()
        if kind == "^":
            results.append((token, cls))
            if results != [("1", "done"), ("2", "done"), ("3", "exit")][:len(results)]:
                return False
    return results == [("1", "done"), ("2", "done"), ("3", "exit")] and (
        not diagnostics or (version_seen and configuration_seen))


def root_peak_working_set(process):
    if os.name != "nt":
        return None, "Windows GetProcessMemoryInfo unavailable on this host"
    try:
        import ctypes
        from ctypes import wintypes
        class Counters(ctypes.Structure):
            _fields_ = [("cb", wintypes.DWORD), ("page_faults", wintypes.DWORD)] + [
                (name, ctypes.c_size_t) for name in ("peak_working_set", "working_set", "peak_paged_pool", "paged_pool",
                    "peak_nonpaged_pool", "nonpaged_pool", "pagefile", "peak_pagefile")]
        query = ctypes.WinDLL("psapi", use_last_error=True).GetProcessMemoryInfo
        query.argtypes = [wintypes.HANDLE, ctypes.POINTER(Counters), wintypes.DWORD]
        query.restype = wintypes.BOOL
        counters = Counters()
        counters.cb = ctypes.sizeof(counters)
        if not query(wintypes.HANDLE(int(process._handle)), ctypes.byref(counters), counters.cb):
            raise ctypes.WinError(ctypes.get_last_error())
        return counters.peak_working_set, None
    except Exception as failure:
        return None, str(failure)


class ProtocolMetrics:
    """Raw observations on the existing session, never performance admission."""
    def __init__(self, observations, clock=None):
        self.observations, self.clock = observations, clock or time.monotonic
        self.started, self.pending, self.process = self.clock(), {}, None
        observations.update(qualification="raw observations only; no warm-start, tree RSS or NFR performance PASS",
            spawn_to_initialize_ready_ms=None, peak_rss_bytes=None,
            peak_rss_metric="root Windows GetProcessMemoryInfo.PeakWorkingSetSize; not process-tree RSS",
            memory_observation_error="process not attached", request_latencies=[])

    def attach(self, process):
        self.process = process
        self.sample_memory()

    def sample_memory(self):
        if self.process is None:
            return
        value, error = root_peak_working_set(self.process)
        if value is not None:
            previous = self.observations["peak_rss_bytes"]
            self.observations["peak_rss_bytes"] = value if previous is None else max(previous, value)
        self.observations["memory_observation_error"] = error

    def sent(self, request_id, method):
        if request_id is not None:
            self.pending[request_id] = (method, self.clock())

    def received(self, request_id, outcome):
        pending = self.pending.pop(request_id, None)
        if pending is not None:
            method, started = pending
            self.observations["request_latencies"].append(dict(id=request_id, method=method,
                client_round_trip_ms=(self.clock() - started) * 1000, outcome=outcome))
            self.sample_memory()

    def ready(self):
        self.observations["spawn_to_initialize_ready_ms"] = (self.clock() - self.started) * 1000

    def finish(self):
        for request_id in list(self.pending):
            self.received(request_id, "incomplete")
        self.sample_memory()


def performance_sdn(observations, field="performance_observations"):
    if not observations:
        return field + ": null\n"
    if "transport_sessions" in observations:
        rows = [field + ":", "  transport_sessions:"]
        for transport, session in observations["transport_sessions"].items():
            rows.extend("    " + line for line in performance_sdn(session, transport).splitlines())
        return "\n".join(rows) + "\n"
    rows = [field + ":"]
    for key, value in observations.items():
        if key != "request_latencies":
            rows.append("  " + key + ": " + json.dumps(value))
    rows.append("  request_latencies:" + (" []" if not observations["request_latencies"] else ""))
    for item in observations["request_latencies"]:
        rows.extend(("    - id: " + json.dumps(item["id"]), "      method: " + json.dumps(item["method"]),
            "      client_round_trip_ms: " + json.dumps(item["client_round_trip_ms"]),
            "      outcome: " + json.dumps(item["outcome"])))
    return "\n".join(rows) + "\n"


def collector_output_parent(directory, platform):
    if platform.startswith("linux") or platform == "darwin":
        descriptor = os.open(directory, os.O_RDONLY | getattr(os, "O_DIRECTORY", 0))
        prefix = "/dev/fd/" if platform == "darwin" else "/proc/" + str(os.getpid()) + "/fd/"
        return prefix + str(descriptor), descriptor
    return str(directory.resolve()), None


def validate_lsp_worker_receipt(receipt_path, log_path, expected_status, timeout_seconds, helper_hash, windows):
    receipt = {}
    for line in receipt_path.read_text().splitlines():
        key, separator, value = line.partition("=")
        require(separator and key not in receipt, "invalid or duplicate bounded LSP worker receipt field")
        receipt[key] = value
    raw = log_path.read_bytes()
    required = dict(schema="simple-bounded-process-log-v1", status="complete", reason="child-exit",
        raw_status=str(expected_status), max_bytes="4194304", bytes_captured=str(len(raw)),
        timeout_seconds=str(timeout_seconds), term_grace_seconds="5", combined_stream="stdout-stderr",
        artifact_limit="none", log_leaf=log_path.name, log_sha256=hashlib.sha256(raw).hexdigest())
    if windows:
        required.update(native_exit_status=str(expected_status), process_group="windows-job", termination="job-terminate",
            root_exit_policy="wait-job", helper_sha256=helper_hash, cleanup_status="not-needed",
            cleanup_wait_code="not-observed", cleanup_last_error="not-observed", bound_raw_status="not-observed",
            job_remnants_terminated="no", command_environment="inherited", environment_sha256="inherited")
    else:
        require(receipt.get("process_group") in ("setsid", "setpgid"), "bounded LSP worker POSIX process group missing")
    require(len(raw) <= 4194304 and all(receipt.get(key) == value for key, value in required.items()),
            "bounded LSP worker receipt does not match actual log, limits, native exit and ownership")
    return raw.decode("utf-8").replace("\r\n", "\n")


def lsp_worker_prerequisite(binary, expected_hash, timeout, directory):
    """New direct-worker criteria, using the same native image and existing owner."""
    directory.mkdir(parents=True, exist_ok=False)
    require(math.isfinite(timeout) and timeout > 0, "direct LSP worker requires a finite positive timeout")
    timeout_seconds = max(1, math.ceil(timeout))
    fixture = directory / "worker-fixture.spl"
    fixture.write_text("fn acceptance_probe() -> i64:\n    7\n", encoding="utf-8", newline="\n")
    missing = directory / "absent-worker-fixture.spl"
    root = pathlib.Path(__file__).resolve().parents[2]
    helper = root / "scripts/bootstrap" / ("run-process-group-bounded-log-windows.py" if os.name == "nt"
                                           else "run-process-group-bounded-log.pl")
    helper_hash = hashlib.sha256(helper.read_bytes()).hexdigest()
    launcher = [sys.executable, str(helper)] if os.name == "nt" else [shutil.which("perl"), str(helper)]
    require(launcher[0] is not None, "bounded LSP worker owner requires Perl on this host")
    output_parent, descriptor = collector_output_parent(directory, sys.platform)
    try:
        for label, source, expected_status in (("worker-positive", fixture, 0), ("worker-missing", missing, 1)):
            require(hashlib.sha256(binary.read_bytes()).hexdigest() == expected_hash, "LSP worker image bytes changed")
            argv = [str(binary), "src/app/lsp/lsp_query.spl", "type-at", source.resolve().as_posix(), "1", "5"]
            (directory / (label + ".argv.sdn")).write_text("argv:\n" + "".join("  - " + json.dumps(v) + "\n" for v in argv))
            command = [*launcher, "--output-parent=" + output_parent, "--log-leaf=" + label + ".log",
                "--receipt-leaf=" + label + ".env", "--max-bytes=4194304", "--timeout-seconds=" + str(timeout_seconds),
                "--term-grace-seconds=5"]
            if os.name == "nt":
                command += ["--helper-sha256=" + helper_hash, "--root-exit-policy=wait-job"]
            with (directory / (label + ".owner.stdout")).open("wb") as stdout, \
                    (directory / (label + ".owner.stderr")).open("wb") as stderr:
                result = subprocess.run([*command, "--", *argv], cwd=root, stdout=stdout, stderr=stderr, timeout=timeout + 30,
                    **({"pass_fds": (descriptor,)} if descriptor is not None else {}))
            require(result.returncode == expected_status,
                    "direct LSP worker did not return the required bounded native status: " + label)
            output = validate_lsp_worker_receipt(directory / (label + ".env"), directory / (label + ".log"),
                expected_status, timeout_seconds, helper_hash, os.name == "nt")
            require("Type: i64" in output if expected_status == 0 else
                    output == "No symbol found at " + missing.resolve().as_posix() + ":1\n",
                    "direct LSP worker source contract mismatch: " + label)
    finally:
        if descriptor is not None:
            os.close(descriptor)
        require(hashlib.sha256(binary.read_bytes()).hexdigest() == expected_hash, "LSP worker image bytes changed")
        require(hashlib.sha256(helper.read_bytes()).hexdigest() == helper_hash, "bounded LSP worker owner changed")
    (directory / "worker-binding.sdn").write_text("schema: same-image-lsp-worker-prerequisite-v1\n"
        "scope: direct-worker-prerequisites-only-protocol-checks-reported-separately\nchecks: 2\n"
        "probes: [worker-positive, worker-missing]\nimage: "
        + json.dumps(str(binary)) + "\nsha256: " + expected_hash + "\nhelper_sha256: " + helper_hash + "\n")
    return dict(os.environ, SIMPLE_BINARY=str(binary)), missing.resolve()


def read_messages(stream, messages, require_framing, require_json_lines=False):
    try:
        while True:
            line = stream.readline(1024 * 1024 + 1)
            if not line:
                raise EOFError("server closed stdout")
            require(len(line) <= 1024 * 1024, "oversized protocol line")
            if line.lower().startswith(b"content-length:"):
                require(not require_json_lines, "JSON Lines response must not use Content-Length framing")
                size = int(line.split(b":", 1)[1])
                require(0 < size <= 16 * 1024 * 1024, "invalid frame size")
                while True:
                    header = stream.readline()
                    require(bool(header), "EOF in frame headers")
                    if header in (b"\r\n", b"\n"):
                        break
                body = stream.read(size)
                require(len(body) == size, "truncated protocol frame")
            else:
                require(not require_framing, "LSP response must be framed with Content-Length")
                body = line
            messages.put(json.loads(body))
    except Exception as error:
        messages.put(error)


def tool_text(reply, *, expected_error=False):
    require("error" not in reply, "tools/call returned a protocol error")
    result = reply.get("result")
    require(isinstance(result, dict) and (result.get("isError") is True) == expected_error,
            "tools/call tool error flag did not match expectation")
    content = result.get("content")
    require(isinstance(content, list) and content, "tools/call missing content")
    text = "\n".join(item["text"] for item in content
                     if item.get("type") == "text" and isinstance(item.get("text"), str))
    require(bool(text), "tools/call missing text result")
    return text


def tool_payload(reply):
    return json.loads(tool_text(reply))


def protocol(binary, kind, timeout, profile="baseline", child_environment=None, performance_observations=None,
             missing_lsp_fixture=None, mcp_framed=False):
    args = [str(binary)] + (["--lsp"] if kind == "lsp" else [])
    messages = queue.Queue()
    # A temporary file prevents a verbose stderr writer from blocking the server.
    import tempfile
    with tempfile.TemporaryFile() as diagnostics:
        metrics = ProtocolMetrics(performance_observations if performance_observations is not None else {})
        process = subprocess.Popen(args, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                   stderr=diagnostics, env=child_environment)
        metrics.attach(process)
        threading.Thread(target=read_messages, args=(process.stdout, messages, kind == "lsp" or mcp_framed,
                                                       profile == "t32_mcp" and not mcp_framed),
                         daemon=True).start()

        def send(method, params=None, request_id=None):
            message = {"jsonrpc": "2.0", "method": method}
            if params is not None:
                message["params"] = params
            if request_id is not None:
                message["id"] = request_id
            body = json.dumps(message).encode()
            payload = (b"Content-Length: " + str(len(body)).encode() + b"\r\n\r\n" + body
                       if kind == "lsp" or mcp_framed else body + b"\n")
            metrics.sent(request_id, method)
            process.stdin.write(payload)
            process.stdin.flush()

        def receive(request_id):
            deadline = time.monotonic() + timeout
            while True:
                remaining = deadline - time.monotonic()
                require(remaining > 0, "request deadline exceeded")
                message = messages.get(timeout=remaining)
                if isinstance(message, Exception):
                    raise message
                require(isinstance(message, dict), "response must be an object")
                if message.get("id") == request_id:
                    require(message.get("jsonrpc") == "2.0", "invalid JSON-RPC version")
                    metrics.received(request_id, "protocol_error" if "error" in message else "response")
                    return message

        try:
            params = ({"processId": None, "rootUri": None, "capabilities": {}}
                      if kind == "lsp" else
                      {"protocolVersion": "2025-06-18", "capabilities": {},
                       "clientInfo": {"name": "phase4-acceptance", "version": "1"}})
            send("initialize", params, 1)
            initialized = receive(1)
            require("error" not in initialized, "initialize returned error")
            result = initialized.get("result")
            require(isinstance(result, dict) and isinstance(result.get("capabilities"), dict),
                    "initialize missing capabilities")
            metrics.ready()
            if kind == "lsp":
                send("initialized", {})
                checks = 3
                if profile == "cmm_lsp":
                    uri = "file:///phase4_acceptance.cmm"
                    send("textDocument/didOpen", {"textDocument": {
                        "uri": uri, "languageId": "cmm", "version": 1,
                        "text": "entry:\nENDDO\n"}})
                    send("textDocument/documentSymbol", {"textDocument": {"uri": uri}}, 6)
                    symbols = receive(6)
                    require("error" not in symbols and isinstance(symbols.get("result"), list),
                            "CMM documentSymbol request failed")
                    require(any(symbol.get("name") == "entry:" and symbol.get("kind") == 12
                                for symbol in symbols["result"]),
                            "CMM LSP did not resolve the opened label")
                    checks += 1
                send("shutdown", request_id=2)
                reply = receive(2)
                require("error" not in reply and "result" in reply, "shutdown failed")
                send("exit")
                process.stdin.close()
                require(process.wait(timeout=timeout) == 0, "LSP exit failed")
                return checks
            require(isinstance(result.get("serverInfo"), dict), "missing server identity")
            require(isinstance(result.get("protocolVersion"), str), "missing MCP protocol version")
            send("notifications/initialized", {})
            send("tools/list", {}, 2)
            listed = receive(2)
            require("error" not in listed, "tools/list returned error")
            tools = listed.get("result", {}).get("tools")
            require(isinstance(tools, list) and len(tools) > 0, "empty/missing tools inventory")
            names = []
            for tool in tools:
                require(isinstance(tool.get("name"), str) and tool["name"], "tool missing name")
                require(isinstance(tool.get("inputSchema"), dict), "tool missing input schema")
                names.append(tool["name"])
            require(len(names) == len(set(names)), "duplicate tool names")
            checks = 4
            if profile == "mcpgdb":
                require(MCPGDB_REQUIRED_TOOLS.issubset(set(names)), "MCPGDB declared tool catalogue incomplete")
                send("tools/call", {"name": "workspace_status", "arguments": {}}, 6)
                workspace_reply = receive(6)
                print("MCPGDB actual workspace reply: " + json.dumps(workspace_reply))
                workspace = tool_payload(workspace_reply)
                require(isinstance(workspace.get("workspace_root"), str) and
                        workspace.get("session_count") == 0 and workspace.get("current_session") == "",
                        "MCPGDB fresh private workspace/session status mismatch")
                send("tools/call", {"name": "debug_session_list", "arguments": {}}, 7)
                session_reply = receive(7)
                print("MCPGDB actual session reply: " + json.dumps(session_reply))
                sessions = tool_payload(session_reply)
                require(sessions == [] or (isinstance(sessions, dict) and sessions.get("sessions") == []),
                        "MCPGDB fresh private session list must be empty")
                checks += 2
                send("tools/call", {"name": "debug_backend_probe", "arguments": {}}, 4)
                probe_reply = receive(4)
                print("MCPGDB actual backend reply: " + json.dumps(probe_reply))
                probe = tool_payload(probe_reply)
                require(probe.get("status") == "ok" and probe.get("transport") == "gdb-mi2" and
                        probe.get("stdout_eof") is True and probe.get("process_exit_code") == 0 and
                        probe.get("cleanup") == "owned-process-closed", "real GDB MI lifecycle proof missing")
                output = probe.get("output", "")
                require(mcpgdb_gdb_mi_receipts_valid_v1(output, diagnostics=True),
                        "real GDB MI version/configuration output missing")
                checks += 1
                # This profile intentionally does not admit persistent debugger,
                # clangd or hardware behavior; they need separate real fixtures.
            elif profile == "t32_lsp_mcp":
                require("cmm_parse" in names, "cmm_parse missing from inventory")
                send("tools/call", {"name": "cmm_parse", "arguments": {
                    "source": "PRINT 1\nENDDO\n"}}, 4)
                parsed = tool_payload(receive(4))
                require(parsed.get("error_count") == 0 and parsed.get("errors") == [],
                        "valid CMM source did not parse cleanly")
                require(isinstance(parsed.get("node_count"), int) and parsed["node_count"] > 0,
                        "CMM parse returned no syntax nodes")
                send("tools/call", {"name": "cmm_parse", "arguments": {}}, 5)
                rejected = receive(5)
                result = rejected.get("result", {})
                content = result.get("content", [])
                require(result.get("isError") is True and any(
                    "ERROR -32602:" in item.get("text", "") for item in content),
                    "missing CMM source must return a -32602 tool error")
                checks += 2
            elif profile == "t32_mcp":
                require("t32_cmm_commands" in names, "offline CMM command tool missing")
                send("tools/call", {"name": "t32_cmm_commands",
                                    "arguments": {"search": "ENDDO"}}, 4)
                commands = tool_payload(receive(4))
                entries = commands.get("commands")
                require(isinstance(entries, list) and commands.get("count") == len(entries),
                        "CMM command inventory count mismatch")
                require(any(entry.get("name") == "ENDDO" for entry in entries),
                        "offline CMM command lookup did not return ENDDO")
                require("t32_cmm_validate" in names, "offline CMM validation tool missing")
                send("tools/call", {"name": "t32_cmm_validate", "arguments": {
                    "source": 'DIALOG.OK "acceptance"\n', "mode": "report"}}, 5)
                validation = tool_payload(receive(5))
                require(validation.get("classification") == "needs_manual_rewrite",
                        "dialog validator did not classify a blocking dialog")
                findings = validation.get("findings", [])
                require(validation.get("finding_count") == len(findings) and any(
                    item.get("command") == "DIALOG.OK" and item.get("severity") == "BLOCK"
                    for item in findings), "dialog validator missing DIALOG.OK BLOCK finding")
                checks += 2
            elif profile in ("simple_mcp_server", "simple_lsp_mcp_server"):
                fixture_parent = pathlib.Path("build/phase4-tools/fixtures")
                fixture_parent.mkdir(parents=True, exist_ok=True)
                with tempfile.TemporaryDirectory(prefix="accept-", dir=fixture_parent) as directory:
                    fixture = pathlib.Path(directory) / "acceptance.spl"
                    source = "fn acceptance_probe() -> i64:\n    7\n"
                    fixture.write_text(source, encoding="utf-8", newline="\n")
                    if profile == "simple_mcp_server":
                        require("source_open" in names, "source_open missing from core inventory")
                        relative = fixture.resolve().relative_to(pathlib.Path.cwd().resolve()).as_posix()
                        send("tools/call", {"name": "source_open", "arguments": {
                            "path": relative, "mode": "raw", "max_bytes": 4096}}, 4)
                        opened = tool_payload(receive(4))
                        require(opened.get("status") == "ok" and opened.get("mode") == "raw",
                                "raw source_open did not succeed")
                        require(opened.get("source_text") == source,
                                "raw source_open changed or truncated fixture content")
                        require(opened.get("provider_level") == "L0" and opened.get("snapshot_id"),
                                "source_open missing provider identity or snapshot")
                        send("tools/call", {"name": "source_open", "arguments": {
                            "path": relative + ".missing", "mode": "raw"}}, 5)
                        missing = json.loads(tool_text(receive(5), expected_error=True))
                        require(missing.get("status") == "error" and
                                missing.get("reason") == "bounded_regular_file_read_failed",
                                "missing source path did not report the bounded read failure")
                        rewritten = 'fn acceptance_probe() -> text:\n    "updated"\n'
                        fixture.write_text(rewritten, encoding="utf-8", newline="\n")
                        send("tools/call", {"name": "source_open", "arguments": {
                            "path": relative, "mode": "raw",
                            "snapshot_id": opened["snapshot_id"]}}, 6)
                        stale = json.loads(tool_text(receive(6), expected_error=True))
                        require(stale.get("status") == "stale" and
                                stale.get("reason") == "source_snapshot_changed",
                                "rewritten source accepted the previous snapshot identity")
                        send("tools/call", {"name": "source_open", "arguments": {
                            "path": relative, "mode": "raw", "max_bytes": 4096}}, 7)
                        refreshed = tool_payload(receive(7))
                        require(refreshed.get("status") == "ok" and
                                refreshed.get("source_text") == rewritten and
                                refreshed.get("snapshot_id") and
                                refreshed["snapshot_id"] != opened["snapshot_id"],
                                "source requery did not expose the new text and snapshot")
                        checks += 3
                    else:
                        require("lsp_type_at" in names, "lsp_type_at missing from inventory")
                        send("tools/call", {"name": "lsp_type_at", "arguments": {
                            "file": fixture.resolve().as_posix(), "line": 0, "character": 4}}, 4)
                        queried = tool_text(receive(4))
                        require("Type: i64" in queried, "language query did not resolve i64 return type")
                        if missing_lsp_fixture is not None:
                            send("tools/call", {"name": "lsp_type_at", "arguments": {
                                "file": missing_lsp_fixture.as_posix(), "line": 0, "character": 4}}, 5)
                            missing_query = tool_text(receive(5))
                            require(missing_query == "command failed with exit code 1: No symbol found at "
                                    + missing_lsp_fixture.as_posix() + ":1", "missing LSP worker query contract mismatch")
                            require(process.poll() is None, "LSP server died after missing worker query")
                            checks += 1
                        for request_id, position in ((6, {"line": -1, "character": 4}),
                                                     (7, {"line": 0, "character": "invalid"})):
                            send("tools/call", {"name": "lsp_type_at", "arguments": {
                                "file": fixture.resolve().as_posix(), **position}}, request_id)
                            rejected = tool_text(receive(request_id), expected_error=True)
                            require(rejected == "Missing required argument: file/line/character",
                                    "malformed language-query position was not rejected")
                        fixture.write_text('fn acceptance_probe() -> text:\n    "updated"\n',
                                           encoding="utf-8", newline="\n")
                        send("tools/call", {"name": "lsp_type_at", "arguments": {
                            "file": fixture.resolve().as_posix(), "line": 0, "character": 4}}, 8)
                        refreshed = tool_text(receive(8))
                        require("Type: text" in refreshed and "Type: i64" not in refreshed,
                                "same-file type requery retained the previous source snapshot")
                        checks += 3
                checks += 1
            send("phase4/unknown-method", {}, 3)
            negative = receive(3)
            require(negative.get("error", {}).get("code") == -32601,
                    "unknown method must return -32601")
            require(process.poll() is None, "server died while client stdin remained open")
            if profile in ("mcpgdb", "t32_mcp"):
                process.stdin.close()
                require(process.wait(timeout=timeout) == 0, profile + " EOF cleanup did not exit normally")
                checks += 1
            if profile == "t32_lsp_mcp":
                # Prove natural client-EOF exit before finally may terminate
                # the owned process. Timeout/nonzero must fail acceptance.
                process.stdin.close()
                require(process.wait(timeout=timeout) == 0,
                        "T32 LSP MCP stdin EOF did not exit normally")
                checks += 1
            return checks
        finally:
            metrics.finish()
            if process.poll() is None:
                process.terminate()
                try:
                    process.wait(timeout=5)
                except subprocess.TimeoutExpired:
                    process.kill()
                    process.wait(timeout=5)
            process.stdout.close()
            if not process.stdin.closed:
                process.stdin.close()


def cli(binary, timeout, profile="baseline"):
    result = subprocess.run([str(binary), "--help"], capture_output=True, timeout=timeout)
    output = (result.stdout + result.stderr).decode(errors="replace").lower()
    require(result.returncode == 0, "--help failed")
    require("usage" in output and ("t32" in output or "trace32" in output),
            "--help missing TRACE32 usage")
    checks = 1
    if profile == "t32_cli":
        commands = subprocess.run([str(binary), "cmm-commands", "--search=ENDDO"],
                                  capture_output=True, timeout=timeout)
        require(commands.returncode == 0, "offline cmm-commands failed")
        require(b"ENDDO" in commands.stdout, "offline command lookup missing ENDDO")
        require(b"CMM Commands (1 matches)" in commands.stdout and b"Data.dump" not in commands.stdout,
                "offline command lookup did not filter the catalogue")
        checks += 1
        absent = "phase4-no-cmm-command-" + secrets.token_hex(16)
        empty = subprocess.run([str(binary), "cmm-commands", "--search=" + absent],
                               capture_output=True, timeout=timeout)
        require(empty.returncode == 0, "offline no-match lookup failed")
        require(b"CMM Commands (0 matches)" in empty.stdout and
                b"ENDDO" not in empty.stdout and b"Data.dump" not in empty.stdout,
                "offline no-match lookup returned catalogue entries")
        checks += 1
        unknown = "--phase4-unknown-command-" + secrets.token_hex(16)
        negative = subprocess.run([str(binary), unknown], capture_output=True, timeout=timeout)
        require(negative.returncode != 0, "unknown CLI command returned success: " + unknown)
        error_output = (negative.stdout + negative.stderr).decode(errors="replace")
        require("T4001" in error_output and unknown in error_output,
                "unknown CLI command must identify T4001 and the actual command: " + unknown)
        checks += 1
    return checks


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", required=True, type=pathlib.Path)
    parser.add_argument("--kind", required=True, choices=("mcp", "lsp", "cli"))
    parser.add_argument("--evidence", required=True, type=pathlib.Path)
    parser.add_argument("--profile", default="baseline", choices=(
        "baseline", "cmm_lsp", "t32_cli", "t32_mcp", "t32_lsp_mcp",
        "simple_mcp_server", "simple_lsp_mcp_server", "mcpgdb"))
    parser.add_argument("--timeout", type=float, default=30)
    parser.add_argument("--child-env", action="append", default=[], metavar="NAME=VALUE",
                        help="explicit clean native child environment; host Python environment is preserved")
    args = parser.parse_args()
    started = time.monotonic()
    passed, checks, error, digest = False, 0, "", ""
    performance_observations = {}
    missing_lsp_fixture = None
    try:
        require(args.timeout > 0, "timeout must be positive")
        child_environment = None
        if args.child_env:
            require(args.kind == "mcp" and args.profile == "mcpgdb", "explicit child env is scoped to MCPGDB")
            child_environment, names = {}, set()
            for assignment in args.child_env:
                key, separator, value = assignment.partition("=")
                require(separator and re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", key) and
                        key.casefold() not in names and "\0" not in value, "invalid/duplicate native child environment")
                names.add(key.casefold())
                child_environment[key] = value
        binary = args.binary.resolve(strict=True)
        contents = binary.read_bytes()
        digest = hashlib.sha256(contents).hexdigest()
        require(contents.startswith((b"MZ", b"\x7fELF", b"\xcf\xfa\xed\xfe",
                                     b"\xfe\xed\xfa\xcf")),
                "expected a native executable, not a source wrapper")
        if args.kind == "cli":
            checks = cli(binary, args.timeout, args.profile)
        else:
            if args.profile == "simple_lsp_mcp_server":
                child_environment, missing_lsp_fixture = lsp_worker_prerequisite(
                    binary, digest, args.timeout, args.evidence.resolve().with_suffix(".artifacts"))
            if args.kind == "mcp" and args.profile == "t32_mcp":
                # Retain distinct observations even if either session fails.
                json_lines_observations, content_length_observations = {}, {}
                performance_observations["transport_sessions"] = {
                    "json_lines": json_lines_observations,
                    "content_length": content_length_observations,
                }
                checks = protocol(binary, args.kind, args.timeout, args.profile,
                                  child_environment, json_lines_observations)
                # Fresh child: transport mode is selected by its first request.
                checks += protocol(binary, args.kind, args.timeout, args.profile,
                                   child_environment, content_length_observations,
                                   mcp_framed=True)
            else:
                checks = protocol(binary, args.kind, args.timeout, args.profile, child_environment,
                                  performance_observations, missing_lsp_fixture)
        passed = True
    except Exception as failure:
        error = f"{type(failure).__name__}: {failure}"
    finally:
        if args.profile == "simple_lsp_mcp_server" and digest:
            try:
                require(hashlib.sha256(binary.read_bytes()).hexdigest() == digest, "same-image LSP worker/server bytes changed")
            except Exception as failure:
                passed, error = False, error + "; " + str(failure)
    args.evidence.parent.mkdir(parents=True, exist_ok=True)
    args.evidence.write_text(
        'schema: "phase4-tool-binary-acceptance/1"\n'
        f'binary: {json.dumps(str(args.binary))}\nsha256: "{digest}"\n'
        f'kind: "{args.kind}"\nstatus: "{"PASS" if passed else "FAIL"}"\n'
        f'profile: "{args.profile}"\n'
        f'scope: {json.dumps("catalogue, fresh workspace/session, GDB MI version/configuration and EOF; no persistent debugger, clangd or hardware admission" if args.profile == "mcpgdb" else "native profile checks")}\n'
        f'checks: {checks}\nelapsed_ms: {int((time.monotonic() - started) * 1000)}\n'
        f'error: {json.dumps(error)}\n' + performance_sdn(performance_observations), encoding="utf-8")
    print(f'{"PASS" if passed else "FAIL"}: {args.binary.name} ({checks} checks) {error}')
    return 0 if passed else 1


if __name__ == "__main__":
    raise SystemExit(main())
