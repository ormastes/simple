#!/usr/bin/env python3
"""Distinct host-only operations on the two immutable, previously accepted artifacts."""
import argparse
import ctypes
import hashlib
import importlib.util
import json
import math
import os
from pathlib import Path
import queue
import secrets
import signal
import subprocess
import threading
import time

ROOT = Path(__file__).resolve().parents[2]
SOURCE = "30ed3fe086ecf892a9f52a7f5b0b8cc5b382cc8e"
ORIGIN = "https://github.com/ormastes/simple/actions/runs/46258674576"
HASHES = {"cmm_lsp": "2497cd6868685bef63582ee9b7b74669859f2e9875b65b58472e5c0191af766e",
          "t32_lsp_mcp": "abaa338cc7a77d811818493a793faf39ca5c9c97bb9cb254d72da66fb334feef"}
SPEC = importlib.util.spec_from_file_location("phase4_framing", Path(__file__).with_name("phase4-tool-binary-acceptance.py"))
wire = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(wire)
require = wire.require


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def sdn(value, indent=0):
    prefix = " " * indent
    result = []
    if isinstance(value, dict):
        for key, item in value.items():
            if isinstance(item, (dict, list)) and item:
                result.append(prefix + key + ":")
                result.extend(sdn(item, indent + 2))
            else:
                result.append(prefix + key + ": " + json.dumps(item))
    else:
        for item in value:
            if isinstance(item, dict) and item:
                nested = sdn(item, indent + 2)
                result.append(prefix + "- " + nested[0].lstrip())
                result.extend(nested[1:])
            else:
                result.append(prefix + "- " + json.dumps(item))
    return result


class Tee:
    def __init__(self, pipe, log):
        self.pipe, self.log, self.count = pipe, log, 0

    def record(self, data):
        self.count += len(data)
        require(self.count <= 16 * 1024 * 1024, "raw protocol output exceeded bound")
        self.log.write(data)
        self.log.flush()
        return data

    def readline(self, size=1024 * 1024 + 1):
        return self.record(self.pipe.readline(size))

    def read(self, size):
        return self.record(self.pipe.read(size))


class Session:
    def __init__(self, binary, profile, directory, timeout):
        spawn_started = time.monotonic()
        self.profile, self.directory, self.timeout = profile, directory, timeout
        self.next_id, self.pending = 100, []
        self.request_timings, self.peak_rss, self.memory_error = [], 0, None
        self.cleanup_mode = None
        self.inlog = (directory / "stdin.raw").open("wb")
        self.outlog = (directory / "stdout.raw").open("wb")
        self.errlog = (directory / "stderr.raw").open("wb")
        command = [str(binary)] + (["--lsp"] if profile == "cmm_lsp" else [])
        (directory / "command.sdn").write_text("\n".join(sdn({"argv": command, "cwd": str(directory)})) + "\n")
        self.process = subprocess.Popen(command, cwd=directory, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
            stderr=self.errlog, creationflags=getattr(subprocess, "CREATE_NO_WINDOW", 0), start_new_session=os.name != "nt")
        self.messages = queue.Queue(maxsize=128)
        self.reader = threading.Thread(target=wire.read_messages,
            args=(Tee(self.process.stdout, self.outlog), self.messages, profile == "cmm_lsp"), daemon=True)
        self.reader.start()
        self.spawn_ms = (time.monotonic() - spawn_started) * 1000
        self.sample_memory()

    def sample_memory(self):
        if os.name != "nt":
            self.memory_error = "Windows process-memory API not available on this host"
            return
        try:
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
            if not query(wintypes.HANDLE(int(self.process._handle)), ctypes.byref(counters), counters.cb):
                raise ctypes.WinError(ctypes.get_last_error())
            self.peak_rss = max(self.peak_rss, counters.peak_working_set)
        except Exception as failure:
            self.memory_error = str(failure)

    def send(self, method, params=None, request_id=None):
        message = {"jsonrpc": "2.0", "method": method}
        if params is not None:
            message["params"] = params
        if request_id is not None:
            message["id"] = request_id
        data = json.dumps(message).encode()
        payload = b"Content-Length: " + str(len(data)).encode() + b"\r\n\r\n" + data if self.profile == "cmm_lsp" else data + b"\n"
        self.inlog.write(payload)
        self.inlog.flush()
        self.process.stdin.write(payload)
        self.process.stdin.flush()

    def receive(self, predicate):
        for index, value in enumerate(self.pending):
            if predicate(value):
                return self.pending.pop(index)
        deadline = time.monotonic() + self.timeout
        while True:
            remaining = deadline - time.monotonic()
            require(remaining > 0, "new operation response deadline exceeded")
            value = self.messages.get(timeout=remaining)
            if isinstance(value, Exception):
                raise value
            require(isinstance(value, dict) and value.get("jsonrpc") == "2.0", "invalid JSON-RPC response")
            if predicate(value):
                return value
            self.pending.append(value)
            require(len(self.pending) <= 128, "too many unsolicited messages")

    def rpc(self, method, params=None):
        self.next_id += 1
        request_id, started = self.next_id, time.monotonic()
        outcome = "response"
        try:
            self.send(method, params, request_id)
            response = self.receive(lambda message: message.get("id") == request_id)
            require("error" not in response, method + " returned protocol error: " + str(response.get("error")))
            return response
        except Exception:
            outcome = "error"
            raise
        finally:
            self.request_timings.append({"id": request_id, "method": method, "client_round_trip_ms": (time.monotonic() - started) * 1000,
                                         "outcome": outcome})
            self.sample_memory()

    def initialize(self, uri):
        # Required session setup, not a repeat of the prior baseline test suite.
        params = {"processId": None, "rootUri": uri, "capabilities": {}} if self.profile == "cmm_lsp" else {
            "protocolVersion": "2025-06-18", "capabilities": {}, "clientInfo": {"name": "distinct-cmm-operations", "version": "1"}}
        self.rpc("initialize", params)
        self.send("initialized" if self.profile == "cmm_lsp" else "notifications/initialized", {})

    def tool(self, name, arguments):
        return wire.tool_payload(self.rpc("tools/call", {"name": name, "arguments": arguments}))

    def diagnostics(self, uri, version):
        def matches(message):
            params = message.get("params", {})
            return message.get("method") == "textDocument/publishDiagnostics" and params.get("uri") == uri and (
                params.get("version") == version if version is not None else "version" not in params)
        return self.receive(matches)["params"]

    def stop_owned_tree(self):
        if self.process.poll() is not None:
            return
        failures = []
        tree_exit = None
        raw = b""
        try:
            if os.name == "nt":
                taskkill = Path(os.environ["SystemRoot"]) / "System32/taskkill.exe"
                result = subprocess.run([str(taskkill), "/PID", str(self.process.pid), "/T", "/F"],
                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT, creationflags=getattr(subprocess, "CREATE_NO_WINDOW", 0), timeout=5)
                raw = result.stdout
                tree_exit = result.returncode
                if tree_exit != 0:
                    failures.append("owned process-tree cleanup exit=" + str(tree_exit))
            else:
                try:
                    os.killpg(self.process.pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass
        except Exception as failure:
            raw = getattr(failure, "output", None) or b""
            failures.append("owned process-tree cleanup: " + repr(failure))
        finally:
            # A failed tree operation must never bypass direct-child reaping.
            try:
                if self.process.poll() is None:
                    self.process.kill()
            except Exception as failure:
                failures.append("direct child kill: " + repr(failure))
            try:
                self.process.wait(timeout=5)
            except Exception as failure:
                failures.append("direct child wait: " + repr(failure))
        (self.directory / "cleanup.raw").write_bytes(raw)
        (self.directory / "cleanup.sdn").write_text("\n".join(sdn({
            "tree_exit_status": tree_exit,
            "direct_exit_status": self.process.returncode,
            "failures": failures})) + "\n", encoding="utf-8")
        require(not failures, "; ".join(failures))

    def close(self):
        failures = []
        expected_termination = self.profile == "t32_lsp_mcp" and self.process.poll() is None
        try:
            self.sample_memory()
            if expected_termination:
                # MCP has no shutdown request. End the owned held-open session
                # as the original checker did; this is not an EOF acceptance test.
                self.cleanup_mode = "owned_MCP_session_termination_not_EOF_qualification"
                self.stop_owned_tree()
            if self.profile == "cmm_lsp" and self.process.poll() is None:
                self.cleanup_mode = "LSP_shutdown_exit_cleanup"
                self.rpc("shutdown")
                self.send("exit")
            self.process.stdin.close()
            self.process.wait(timeout=min(self.timeout, 5))
        except Exception as failure:
            failures.append("cleanup: " + str(failure))
            if self.process.poll() is None:
                try:
                    self.stop_owned_tree()
                except Exception as cleanup_failure:
                    failures.append("owned cleanup: " + str(cleanup_failure))
        finally:
            try:
                self.reader.join(timeout=2)
            except Exception as failure:
                failures.append("reader cleanup: " + str(failure))
            for stream in (self.inlog, self.outlog, self.errlog):
                try:
                    stream.close()
                except Exception as failure:
                    failures.append("stream cleanup: " + str(failure))
        require(not failures, "; ".join(failures))
        require(expected_termination or self.process.returncode == 0, "artifact exited unsuccessfully: " + str(self.process.returncode))
        require((self.directory / "stderr.raw").stat().st_size <= 4 * 1024 * 1024, "stderr exceeded bound")


def completion(payload, lsp=False):
    values = payload.get("items" if lsp else "completions")
    require(isinstance(values, list), "completion items missing")
    require(any(item.get("label", "").upper() == "PRINT" and item.get("kind") == (14 if lsp else "command") for item in values),
            "PRINT completion missing or wrong kind")
    if not lsp:
        require(payload.get("count") == len(values), "completion count mismatch")


def hover(payload, lsp=False):
    value = payload.get("contents", {}).get("value", "") if lsp else payload.get("hover", "")
    require(isinstance(value, str) and "PRINT" in value.upper() and "Unknown command:" not in value and len(value) > 10,
            "known PRINT documentation missing")


def validate_cli(payload, valid):
    require(payload.get("valid") is valid and isinstance(payload.get("issues"), list)
            and payload.get("issue_count") == len(payload["issues"]), "CLI validation status/count mismatch")
    require(payload["issues"] == [] if valid else "Missing SCREEN.OFF command" in payload["issues"],
            "CLI conversion rules did not distinguish the positive/negative fixture")


def symbol_payload(payload, label_name, macro):
    values = payload.get("symbols", [])
    require(payload.get("count") == len(values), "symbol count mismatch")
    # The source lexer stores Label(name) without ':'. Only the LSP display
    # appends ':', not the raw CmmSymbol returned by this MCP tool.
    require(any(value.get("name") == label_name and value.get("kind") == "label" for value in values), "input-specific label missing")
    require(any(value.get("name", "").lstrip("&") == macro and value.get("kind") == "macro" for value in values), "input-specific macro missing")


def check(run, name, action):
    started = time.monotonic()
    try:
        action()
        run.append({"name": name, "status": "PASS", "elapsed_ms": round((time.monotonic() - started) * 1000)})
    except Exception as failure:
        run.append({"name": name, "status": "FAIL", "elapsed_ms": round((time.monotonic() - started) * 1000),
                    "failure": type(failure).__name__ + ": " + str(failure)})


def exercise_lsp(session, directory, nonce, checks):
    path = directory / "actual document.cmm"
    uri = path.as_uri()
    text_document = {"uri": uri}
    def position(line, character):
        return {"textDocument": text_document, "position": {"line": line, "character": character}}
    def update(version, content):
        path.write_text(content, encoding="utf-8")
        (directory / ("document-v" + str(version) + ".cmm")).write_text(content, encoding="utf-8")
        if version == 1:
            session.send("textDocument/didOpen", {"textDocument": {"uri": uri, "languageId": "cmm", "version": version, "text": content}})
        else:
            session.send("textDocument/didChange", {"textDocument": {"uri": uri, "version": version}, "contentChanges": [{"text": content}]})
    update(1, "PRINT 1\n")
    check(checks, "lsp_clean_document_diagnostics", lambda: require(session.diagnostics(uri, 1).get("diagnostics") == [], "clean document diagnostics were not empty"))
    check(checks, "lsp_PRINT_completion", lambda: completion(session.rpc("textDocument/completion", position(0, 3))["result"], True))
    check(checks, "lsp_PRINT_hover", lambda: hover(session.rpc("textDocument/hover", position(0, 2))["result"], True))
    update(2, "PRINT 1\n)\nPRINT 2\n")
    def bad_diagnostics():
        diagnostics = session.diagnostics(uri, 2).get("diagnostics", [])
        require(any(item.get("code") == "CMM1001" and item.get("severity") == 1
                    and item.get("range") == {"start": {"line": 1, "character": 0}, "end": {"line": 1, "character": 1}}
                    for item in diagnostics), "unexpected-token diagnostic/span/version missing")
    check(checks, "lsp_changed_document_error_span", bad_diagnostics)
    def action():
        params = {"textDocument": text_document, "range": {"start": {"line": 1, "character": 0}, "end": {"line": 1, "character": 1}}, "context": {"diagnostics": []}}
        values = session.rpc("textDocument/codeAction", params)["result"]
        require(any(value.get("kind") == "quickfix" and value.get("data", {}).get("code") == "CMM1001"
                    and value["data"].get("autoApply") is False and value["data"].get("version") == 2
                    and value.get("edit", {}).get("changes", {}).get(uri) == [{"range": params["range"], "newText": ""}]
                    for value in values), "reviewable versioned delete-token action missing")
    check(checks, "lsp_reviewable_code_action", action)
    macro = "native_accept_" + nonce
    update(3, "LOCAL &" + macro + "\nPRINT &" + macro + "\nENDDO\n")
    check(checks, "lsp_changed_document_invalidates_old_diagnostics", lambda: require(
        all(value.get("code") != "CMM1001" for value in session.diagnostics(uri, 3).get("diagnostics", [])), "stale parser diagnostic survived full-sync change"))
    def definition():
        result = session.rpc("textDocument/definition", position(1, 12))["result"]
        require(isinstance(result, dict) and result.get("uri") == uri and result.get("range", {}).get("start", {}).get("line") == 0,
                "macro reference did not resolve to its actual declaration")
    check(checks, "lsp_macro_definition", definition)
    session.send("textDocument/didClose", {"textDocument": text_document})
    check(checks, "lsp_closed_document_clears_diagnostics", lambda: require(session.diagnostics(uri, None).get("diagnostics") == [], "close did not clear diagnostics"))
    check(checks, "lsp_closed_document_hover_negative", lambda: require(session.rpc("textDocument/hover", position(1, 12)).get("result") is None, "closed document retained stale hover state"))


def exercise_mcp(session, directory, nonce, checks):
    check(checks, "mcp_cmm_complete", lambda: completion(session.tool("cmm_complete", {"source": "PRIN", "line": 0, "character": 4})))
    check(checks, "mcp_cmm_hover", lambda: hover(session.tool("cmm_hover", {"source": "PRINT 1\n", "line": 0, "character": 2})))
    label, macro = "native_entry_" + nonce, "native_value_" + nonce
    def symbols():
        result = session.tool("cmm_symbols", {"source": label + ":\nLOCAL &" + macro + "\nENDDO\n"})
        symbol_payload(result, label, macro)
    check(checks, "mcp_cmm_symbols", symbols)
    def diagnostics_clean():
        result = session.tool("cmm_diagnostics", {"source": "PRINT 1\n"})
        require(result.get("count") == 0 and result.get("status") == "complete" and result.get("diagnostics_v1") == [] and result.get("diagnostics") == [], "clean source diagnostics were not empty")
    check(checks, "mcp_cmm_diagnostics_clean", diagnostics_clean)
    missing = "missing_" + nonce
    broken = "start:\nGOTO " + missing + "\nIF 1\n(\n  LOCAL\n  PRINT 2\n)\nPRINT 3\n"
    def diagnostics_bad():
        result = session.tool("cmm_diagnostics", {"source": broken})
        values = result.get("diagnostics_v1", [])
        require(result.get("status") == "partial_recovery" and result.get("count") == len(values), "recovered diagnostics status/count mismatch")
        require({"CMM1004", "CMM1102"}.issubset({value.get("code") for value in values}) and missing in json.dumps(values), "independent parse/undefined-label findings missing")
    check(checks, "mcp_cmm_diagnostics_recovery_negative", diagnostics_bad)
    good = "; @target: offline\n; @purpose: host-only " + nonce + "\nSCREEN.OFF\nAREA.Create CLI\nAREA.Select CLI\nON ERROR GOTO fail\nENDDO TRUE()\nfail:\nENDDO FALSE()\n"
    (directory / "cli-positive.cmm").write_text(good)
    (directory / "cli-negative.cmm").write_text(good.replace("SCREEN.OFF\n", ""))
    (directory / "diagnostics-recovery.cmm").write_text(broken)
    check(checks, "mcp_cmm_validate_cli_positive", lambda: validate_cli(session.tool("cmm_validate_cli", {"source": good}), True))
    check(checks, "mcp_cmm_validate_cli_negative", lambda: validate_cli(session.tool("cmm_validate_cli", {"source": good.replace("SCREEN.OFF\n", "")}), False))


def exercise_numeric_control(session, directory, nonce, checks):
    observations = {}
    def open_doc(name, version, text):
        path = directory / name
        path.write_text(text)
        uri = path.as_uri()
        session.send("textDocument/didOpen", {"textDocument": {"uri": uri, "languageId": "cmm", "version": version, "text": text}})
        message = session.receive(lambda value: value.get("method") == "textDocument/publishDiagnostics"
            and value.get("params", {}).get("uri") == uri)["params"]
        return uri, message
    uri, observed = open_doc("version-three-clean.cmm", 3, "PRINT 1\n")
    observations["version3_clean"] = observed
    check(checks, "numeric_version3_clean_no_macro", lambda: require(observed.get("version") == 3,
        "clean version3 returned " + str(observed.get("version"))))
    position_uri, position_diag = open_doc("nonzero-positions.cmm", 4, "PRINT SYStem.CPU\n   PRINT 1\nSYStem.CPU CortexM4\n")
    observations["position_doc_version4"] = position_diag
    for name, line, character, expected in (("line1_character3", 1, 3, "PRINT"), ("line1_character4", 1, 4, "PRINT"),
                                           ("line2_character1", 2, 1, "SYSTEM.CPU"), ("line0_character8", 0, 8, "SYSTEM.CPU")):
        def action(name=name, line=line, character=character, expected=expected):
            result = session.rpc("textDocument/hover", {"textDocument": {"uri": position_uri}, "position": {"line": line, "character": character}})["result"]
            observations[name] = result
            value = result.get("contents", {}).get("value", "") if isinstance(result, dict) else ""
            require("**" + expected + "**" in value.upper(), name + " expected " + expected + "; actual=" + str(result))
        check(checks, "numeric_hover_" + name, action)
    body = "LOCAL &numeric_" + nonce + "\nPRINT &numeric_" + nonce + "\nENDDO\n"
    (directory / "version4-macro-error.cmm").write_text(body)
    session.send("textDocument/didChange", {"textDocument": {"uri": uri, "version": 4}, "contentChanges": [{"text": body}]})
    version4 = session.receive(lambda value: value.get("method") == "textDocument/publishDiagnostics"
        and value.get("params", {}).get("uri") == uri)["params"]
    observations["version4_macro_error_control"] = version4
    check(checks, "numeric_version4_macro_error_does_not_clobber_version", lambda: require(
        version4.get("version") == 4 and any(value.get("code") == "CMM1004" for value in version4.get("diagnostics", [])),
        "version4/error control changed its numeric value or known lexer finding"))
    return observations


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, required=True)
    parser.add_argument("--profile", choices=HASHES, required=True)
    parser.add_argument("--evidence", type=Path, required=True)
    parser.add_argument("--timeout", type=float, default=10)
    parser.add_argument("--numeric-control", action="store_true", help="Distinct numeric-parameter diagnostic, not macro acceptance")
    args = parser.parse_args(argv)
    require(not args.evidence.exists(), "preserve existing acceptance evidence")
    args.evidence.parent.mkdir(parents=True, exist_ok=True)
    directory = args.evidence.with_suffix(".artifacts").resolve()
    directory.mkdir(exist_ok=False)
    checks, failures, identities = [], [], {}
    session = None
    started = time.monotonic()
    try:
        require(math.isfinite(args.timeout) and args.timeout > 0, "invalid timeout")
        require(not args.numeric_control or args.profile == "cmm_lsp", "numeric control requires the CMM LSP artifact")
        binary = args.binary.resolve(strict=True)
        require(binary.read_bytes()[:2] == b"MZ", "expected an actual Windows native artifact")
        require(digest(binary) == HASHES[args.profile], "artifact SHA differs from the exact retained acceptance input")
        identities = {"binary": (binary, HASHES[args.profile]), "checker": (Path(__file__).resolve(), digest(Path(__file__).resolve()))}
        paths = ["examples/10_tooling/trace32_tools/cmm_lsp/lsp_handlers.spl", "examples/10_tooling/trace32_tools/t32_lsp_mcp/tools.spl"]
        result = subprocess.run(["git", "rev-parse", SOURCE + "^{commit}", *[SOURCE + ":" + path for path in paths]], cwd=ROOT,
            stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=30, check=True, text=True)
        revisions = result.stdout.splitlines()
        require(revisions[0] == SOURCE and len(revisions) == len(paths) + 1, "source binding failed")
        source_blobs = dict(zip(paths, revisions[1:]))
        session = Session(binary, args.profile, directory, args.timeout)
        handshake_started = time.monotonic()
        session.initialize(directory.as_uri())
        handshake_ms = (time.monotonic() - handshake_started) * 1000
        if args.numeric_control:
            numeric_observations = exercise_numeric_control(session, directory, secrets.token_hex(6), checks)
        else:
            (exercise_lsp if args.profile == "cmm_lsp" else exercise_mcp)(session, directory, secrets.token_hex(6), checks)
    except Exception as failure:
        failures.append(type(failure).__name__ + ": " + str(failure))
    finally:
        if session:
            try:
                session.close()
            except Exception as failure:
                failures.append(type(failure).__name__ + ": " + str(failure))
        for name, (path, expected) in identities.items():
            if digest(path) != expected:
                failures.append(name + " bytes changed during new operations")
    failures.extend(value["name"] + ": " + value["failure"] for value in checks if value["status"] == "FAIL")
    receipt = {"schema": "phase4-distinct-cmm-host-acceptance/1", "profile": args.profile, "status": "FAIL" if failures else "PASS",
        "accepted_origin_run": ORIGIN, "accepted_build_source_revision": SOURCE, "source_blob_ids": locals().get("source_blobs", {}),
        "scope": "new offline host operations only; required session initialization/cleanup are not baseline acceptance reruns",
        "hardware_operations_attempted": False, "baseline_suite_reexecuted": False,
        "diagnostic_case": "numeric_parameter_control_not_macro_acceptance" if args.numeric_control else "expanded_offline_functions",
        "numeric_observations": locals().get("numeric_observations", {}),
        "performance_observations": {"qualification": "raw observations only; no NFR target or performance PASS",
            "spawn_ms": session.spawn_ms if session else None, "handshake_ms": locals().get("handshake_ms"),
            "peak_rss_bytes": session.peak_rss if session else None,
            "peak_rss_metric": "Windows GetProcessMemoryInfo.PeakWorkingSetSize; sampled during protocol operations",
            "memory_observation_error": session.memory_error if session else None,
            "request_latencies": session.request_timings if session else []},
        "elapsed_ms": round((time.monotonic() - started) * 1000), "artifacts": str(directory),
        "process_exit_status": session.process.returncode if session else None,
        "cleanup_mode": session.cleanup_mode if session else None,
        "identities": [{"name": name, "path": str(path), "sha256": expected} for name, (path, expected) in identities.items()],
        "new_operations": checks, "failures": failures}
    args.evidence.write_text("\n".join(sdn(receipt)) + "\n", encoding="utf-8")
    print(receipt["status"] + ": " + args.profile + "; " + str(len(checks)) + " new operations; " + "; ".join(failures))
    return 1 if failures else 0


if __name__ == "__main__":
    raise SystemExit(main())
