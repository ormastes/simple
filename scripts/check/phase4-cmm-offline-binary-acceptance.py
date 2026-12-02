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
import re
import secrets
import sys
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

CURRENT_SOURCE_PATHS = (
    "examples/10_tooling/trace32_tools/cmm_lsp/lsp_handlers.spl",
    "examples/10_tooling/trace32_tools/cmm_lsp/lsp_json.spl",
    "examples/10_tooling/trace32_tools/cmm_lsp/lsp_document.spl",
    "examples/10_tooling/trace32_tools/cmm_lsp/cmm_lexer.spl",
    "examples/10_tooling/trace32_tools/cmm_lsp/cmm_parser_core.spl",
    "examples/10_tooling/trace32_tools/cmm_lsp/cmm_parser_stmts.spl",
    "examples/10_tooling/trace32_tools/t32_lsp_mcp/tools.spl",
    "examples/10_tooling/trace32_tools/t32_lsp_mcp/main.spl",
    "examples/10_tooling/trace32_tools/t32_lsp_mcp/json_helpers.spl",
    "scripts/check/phase4-cmm-offline-binary-acceptance.py",
    "scripts/check/phase4-tool-binary-acceptance.py",
    "scripts/bootstrap/collect-windows-phase2-objects.py",
    "scripts/bootstrap/product-overlay.pl",
    "scripts/bootstrap/lib/BootstrapProductOverlay.pm",
    "scripts/bootstrap/run-process-group-bounded-log-windows.py",
)
CURRENT_SOURCE_ROOTS = ("src/compositions/kernel_llvm_cranelift", "src/compiler", "src/app", "src/lib",
    "examples/10_tooling/trace32_tools")
PROFILE_ENTRIES = {"cmm_lsp": "examples/10_tooling/trace32_tools/cmm_lsp/mod.spl",
    "t32_lsp_mcp": "examples/10_tooling/trace32_tools/t32_lsp_mcp/main.spl"}
WINDOWS_TARGETS = ("x86_64-pc-windows-gnu", "x86_64-pc-windows-msvc")
JOB_HELPER = "scripts/bootstrap/run-process-group-bounded-log-windows.py"


def trusted_receipt_reader():
    spec = importlib.util.spec_from_file_location("phase4_sdn_reader",
        ROOT / "scripts/bootstrap/collect-windows-phase2-objects.py")
    reader = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(reader)
    return reader


def git_output(arguments):
    return subprocess.run(["git", *arguments], cwd=ROOT, stdout=subprocess.PIPE,
        stderr=subprocess.PIPE, timeout=30, check=True, text=True).stdout.strip()


def windows_native_header(path):
    with path.open("rb") as stream:
        return stream.read(2) == b"MZ"


def controller_output_tail(value):
    if isinstance(value, bytes):
        return value[-4096:].decode("utf-8", errors="replace")
    return str(value or "")[-4096:]


def require_current_build_cwd():
    require(Path.cwd().resolve() == ROOT.resolve(), "current build CWD differs from repository ROOT")


def current_source_binding(source_revision, materialization_receipt):
    require_current_build_cwd()
    require(re.fullmatch(r"[0-9a-f]{40}", source_revision or "") is not None, "current source requires a full commit SHA")
    require(git_output(["rev-parse", "HEAD"]) == source_revision, "current source differs from HEAD")
    materialization_receipt = materialization_receipt.resolve(strict=True)
    require(materialization_receipt.stat().st_size <= 1024 * 1024, "materialization receipt exceeds bound")
    materialization_sha, _ = trusted_receipt_reader().parse_materialization(materialization_receipt, ROOT, source_revision)
    # Reuse the exact declared-alias classifier. It rejects changed target
    # bytes, undeclared descendants, and staged alias-mode changes.
    try:
        # Native Windows Python must give MSYS Perl forward slashes so FindBin
        # resolves the script's adjacent lib directory, including spaced roots.
        subprocess.run(["perl", (ROOT / "scripts/bootstrap/product-overlay.pl").as_posix(), "source-check", ROOT.as_posix()],
            cwd=ROOT, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
            timeout=30, check=True)
    except (subprocess.CalledProcessError, subprocess.TimeoutExpired) as failure:
        status = str(failure.returncode) if isinstance(failure, subprocess.CalledProcessError) else "timeout"
        raise RuntimeError("source alias classifier exit=" + status
            + " stdout_tail=" + repr(controller_output_tail(failure.stdout))
            + " stderr_tail=" + repr(controller_output_tail(failure.stderr))) from None
    revisions = git_output(["rev-parse", source_revision + "^{tree}",
        *[source_revision + ":" + path for path in CURRENT_SOURCE_PATHS]]).splitlines()
    require(len(revisions) == len(CURRENT_SOURCE_PATHS) + 1, "current source blob binding failed")
    observed_blobs = git_output(["hash-object", "--", *CURRENT_SOURCE_PATHS]).splitlines()
    require(observed_blobs == revisions[1:], "current selected source/checker bytes differ from HEAD")
    require(digest(materialization_receipt) == materialization_sha, "materialization receipt changed while binding")
    return {"source_revision": source_revision, "source_tree": revisions[0],
        "source_blob_ids": dict(zip(CURRENT_SOURCE_PATHS, revisions[1:])),
        "materialization_receipt": str(materialization_receipt), "materialization_sha256": materialization_sha}


def load_current_build_receipt(path):
    # Reuse the bounded structured reader used by the Windows object collector.
    require(path.stat().st_size <= 64 * 1024, "current build receipt exceeds bound")
    reader = trusted_receipt_reader()
    header, collections = reader.parse_sdn(path)
    require(not collections, "current build receipt must contain scalar fields")
    return {key: reader.unq(value) for key, value in header.items()}


def validate_build_command(command, producer, profile, target, output):
    require(target in WINDOWS_TARGETS, "unsupported current Windows target")
    require(isinstance(command, list) and all(isinstance(arg, str) for arg in command)
        and len(command) > 2 and Path(command[0]).resolve(strict=True) == producer
        and command[1] == "native-build", "current build command does not bind producer")
    values = {}
    i = 2
    while i < len(command):
        option = command[i]
        if option == "--entry-closure":
            require(option not in values, "duplicate entry closure flag")
            values[option] = True
            i += 1
        else:
            require(option in ("--source", "--entry", "--target", "--mode", "--runtime-bundle", "--threads", "--cache-dir", "--output")
                and i + 1 < len(command), "unsupported current build option")
            if option == "--source":
                values.setdefault(option, []).append(command[i + 1])
            else:
                require(option not in values, "duplicate current build option: " + option)
                values[option] = command[i + 1]
            i += 2
    expected_entry = ROOT / PROFILE_ENTRIES[profile]
    require(Path(values.get("--entry", "")).resolve() == expected_entry.resolve(), "profile entry mismatch")
    require(values.get("--target") == target, "profile target mismatch")
    expected_sources = [ROOT / path for path in CURRENT_SOURCE_ROOTS] + [expected_entry.parent]
    actual_sources = values.get("--source", [])
    require([Path(path).resolve() for path in actual_sources] == [path.resolve() for path in expected_sources],
        "profile source roots mismatch")
    require(values.get("--entry-closure") is True and values.get("--mode") == "one-binary"
        and values.get("--runtime-bundle") == "core-c-bootstrap" and values.get("--threads") == "2",
        "current build mode/resource arguments mismatch")
    require(Path(values.get("--cache-dir", "")).resolve() == (ROOT / "build/phase4-tools/cache" / profile).resolve(),
        "profile cache root mismatch")
    require(Path(values.get("--output", "")).resolve() == output, "current build command output mismatch")


def observed_runner_receipt(path, helper_sha, log):
    require(path.is_file() and not path.is_symlink() and path.stat().st_size <= 64 * 1024, "observed runner receipt missing or invalid")
    row = trusted_receipt_reader().read_scalar_file(path)
    require(row.get("schema") == "simple-bounded-process-log-v1" and row.get("status") == "complete"
        and row.get("reason") == "child-exit" and row.get("raw_status") == "0" and row.get("native_exit_status") == "0",
        "runner did not observe successful native build")
    require(row.get("helper_sha256") == helper_sha and row.get("process_group") == "windows-job"
        and row.get("timeout_seconds") == "2700" and row.get("root_exit_policy") == "wait-job"
        and row.get("cleanup_status") == "not-needed" and row.get("max_bytes") == str(64 * 1024 * 1024)
        and row.get("term_grace_seconds") == "1" and row.get("combined_stream") == "stdout-stderr"
        and row.get("termination") == "job-terminate" and row.get("artifact_limit") == "none"
        and row.get("command_environment") == "inherited", "observed runner policy mismatch")
    require(row.get("log_leaf") == log.name and row.get("log_sha256") == digest(log), "observed build log identity mismatch")
    require(row.get("bytes_captured") == str(log.stat().st_size), "observed build log extent mismatch")
    return row


def validate_current_build(binary, profile, source_revision, expected_sha, receipt_path, materialization_receipt, target):
    require_current_build_cwd()
    require(os.name == "nt", "current-build acceptance requires native Windows")
    require(re.fullmatch(r"[0-9a-f]{64}", expected_sha or "") is not None, "current build requires binary SHA256")
    binding = current_source_binding(source_revision, materialization_receipt)
    receipt_path = receipt_path.resolve(strict=True)
    receipt_hash = digest(receipt_path)
    row = load_current_build_receipt(receipt_path)
    require(row.get("schema") == "phase4-current-cmm-build-v2" and row.get("status") == "PASS"
        and type(row.get("runner_exit_status")) is int and row.get("runner_exit_status") == 0,
        "current build receipt is not an observed successful build")
    require(row.get("profile") == profile and row.get("target") == target and row.get("source_revision") == source_revision
        and row.get("source_tree") == binding["source_tree"], "current build source/profile/target mismatch")
    fingerprint = hashlib.sha256(json.dumps(binding, sort_keys=True).encode()).hexdigest()
    require(row.get("source_binding_before") == fingerprint and row.get("source_binding_after") == fingerprint,
        "current build source binding mismatch")
    require(Path(row.get("output", "")).resolve(strict=True) == binary and row.get("output_sha256") == expected_sha
        and digest(binary) == expected_sha, "current build output identity mismatch")
    producer = Path(row.get("producer", "")).resolve(strict=True)
    require(windows_native_header(producer) and digest(producer) == row.get("producer_sha256"), "current build producer identity mismatch")
    validate_build_command(row.get("build_argv"), producer, profile, target, binary)
    helper = ROOT / JOB_HELPER
    require(digest(helper) == row.get("runner_helper_sha256"), "observed runner helper identity mismatch")
    observed = Path(row.get("runner_receipt", "")).resolve(strict=True)
    log = Path(row.get("build_log", "")).resolve(strict=True)
    observed_runner_receipt(observed, digest(helper), log)
    identities = {"build_receipt": (receipt_path, receipt_hash), "producer": (producer, row["producer_sha256"]),
        "runner_receipt": (observed, row.get("runner_receipt_sha256")), "build_log": (log, row.get("build_log_sha256")),
        "materialization_receipt": (materialization_receipt.resolve(strict=True), binding["materialization_sha256"])}
    for name, relative in (("runner_helper", JOB_HELPER), ("alias_classifier", "scripts/bootstrap/product-overlay.pl"),
        ("alias_policy", "scripts/bootstrap/lib/BootstrapProductOverlay.pm"),
        ("framing_checker", "scripts/check/phase4-tool-binary-acceptance.py"),
        ("sdn_reader", "scripts/bootstrap/collect-windows-phase2-objects.py")):
        helper_path = ROOT / relative
        identities[name] = (helper_path, digest(helper_path))
    for name, (path, expected) in identities.items():
        require(digest(path) == expected, name + " identity mismatch")
    require(isinstance(row.get("origin_run"), str) and re.fullmatch(
        r"https://github\.com/ormastes/simple/actions/runs/[1-9][0-9]*", row["origin_run"]) is not None, "current build origin run missing")
    return binding, identities, row["origin_run"]


def write_binding_receipt(path, row):
    require(not path.exists(), "preserve existing build binding receipt")
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text("\n".join(key + ": " + json.dumps(value) for key, value in row.items()) + "\n", encoding="utf-8")


def run_current_build(args):
    require_current_build_cwd()
    require(os.name == "nt", "current build runner requires native Windows")
    require(not args.evidence.exists() and not args.binary.exists(), "current build requires fresh receipt and output")
    try:
        binding = current_source_binding(args.source_revision, args.materialization_receipt)
    except Exception as failure:
        # Source admission precedes the compiler process. Preserve that failure
        # as a receipt without inventing an observed compiler/runner status.
        write_binding_receipt(args.evidence, {"schema": "phase4-current-cmm-build-v2", "status": "FAIL",
            "profile": args.profile, "target": args.target, "requested_source_revision": args.source_revision,
            "failure_stage": "pre-build-source-binding", "compiler_started": False,
            "runner_exit_status": None, "native_exit_status": None,
            "failures": [type(failure).__name__ + ": " + str(failure)]})
        return 1
    producer = args.producer.resolve(strict=True)
    output = args.binary.resolve()
    validate_build_command(args.build_argv, producer, args.profile, args.target, output)
    require(windows_native_header(producer), "current producer is not a Windows native artifact")
    helper = ROOT / JOB_HELPER
    helper_sha = digest(helper)
    producer_sha = digest(producer)
    directory = args.evidence.with_suffix(".build.artifacts").resolve()
    directory.mkdir(parents=True, exist_ok=False)
    log, observed = directory / "build.log", directory / "runner.env"
    runner_command = [sys.executable, str(helper), "--output-parent", str(directory), "--log-leaf", log.name,
        "--receipt-leaf", observed.name, "--helper-sha256", helper_sha, "--max-bytes", str(64 * 1024 * 1024),
        "--timeout-seconds", "2700", "--term-grace-seconds", "1", "--root-exit-policy", "wait-job", "--", *args.build_argv]
    failures = []
    observed_code = None
    fingerprint = hashlib.sha256(json.dumps(binding, sort_keys=True).encode()).hexdigest()
    row = {"schema": "phase4-current-cmm-build-v2", "profile": args.profile, "target": args.target,
        "source_revision": args.source_revision, "source_tree": binding["source_tree"],
        "source_binding_kind": "observed Git HEAD, exact declared alias equivalence and receipt; not native SCV admission",
        "source_binding_before": fingerprint, "producer": str(producer), "producer_sha256": producer_sha,
        "build_argv": args.build_argv, "runner_argv": runner_command, "runner_helper_sha256": helper_sha,
        "output": str(output), "build_log": str(log), "runner_receipt": str(observed), "origin_run": args.origin_run}
    try:
        with (directory / "supervisor.stdout").open("xb") as stdout, (directory / "supervisor.stderr").open("xb") as stderr:
            # subprocess.run kills/waits the helper on outer timeout. Closing
            # its last non-inherited Job handle kills its compiler descendants.
            result = subprocess.run(runner_command, cwd=ROOT, stdin=subprocess.DEVNULL, stdout=stdout, stderr=stderr,
                timeout=2720, check=False)
        observed_code = result.returncode
        require(type(observed_code) is int and observed_code == 0, "bounded runner failed: " + str(observed_code))
        observed_runner_receipt(observed, helper_sha, log)
        require(output.is_file() and windows_native_header(output), "observed build output missing or invalid")
    except Exception as failure:
        failures.append(type(failure).__name__ + ": " + str(failure))
    try:
        after = current_source_binding(args.source_revision, args.materialization_receipt)
        row["source_binding_after"] = hashlib.sha256(json.dumps(after, sort_keys=True).encode()).hexdigest()
        require(after == binding, "source/materialization binding changed during observed build")
        require(digest(producer) == producer_sha and digest(helper) == helper_sha, "producer or runner helper changed during build")
    except Exception as failure:
        failures.append(type(failure).__name__ + ": " + str(failure))
    for key, path in (("output_sha256", output), ("build_log_sha256", log), ("runner_receipt_sha256", observed)):
        row[key] = digest(path) if path.is_file() else None
    row.update({"runner_exit_status": observed_code, "status": "FAIL" if failures else "PASS", "failures": failures})
    write_binding_receipt(args.evidence, row)
    return (observed_code if type(observed_code) is int and 0 < observed_code < 256 else 1) if failures else 0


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
    def __init__(self, binary, profile, directory, timeout, environment_controls=None):
        spawn_started = time.monotonic()
        self.profile, self.directory, self.timeout = profile, directory, timeout
        self.next_id, self.pending = 100, []
        self.request_timings, self.peak_rss, self.memory_error = [], 0, None
        self.cleanup_mode = None
        self.inlog = (directory / "stdin.raw").open("wb")
        self.outlog = (directory / "stdout.raw").open("wb")
        self.errlog = (directory / "stderr.raw").open("wb")
        command = [str(binary)] + (["--lsp"] if profile == "cmm_lsp" else [])
        command_record = {"argv": command, "cwd": str(directory)}
        environment = {}
        if environment_controls is not None:
            command_record["environment_controls"] = environment_controls
            environment["env"] = dict(os.environ, **environment_controls)
        (directory / "command.sdn").write_text("\n".join(sdn(command_record)) + "\n")
        self.process = subprocess.Popen(command, cwd=directory, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
            stderr=self.errlog, creationflags=getattr(subprocess, "CREATE_NO_WINDOW", 0), start_new_session=os.name != "nt", **environment)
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
    # Two simultaneous documents must not share declaration/cache state.
    other_path = directory / "second document.cmm"
    other_uri = other_path.as_uri()
    other_content = "PRINT &" + macro + "\nENDDO\n"
    other_path.write_text(other_content, encoding="utf-8")
    session.send("textDocument/didOpen", {"textDocument": {"uri": other_uri,
        "languageId": "cmm", "version": 1, "text": other_content}})
    session.diagnostics(other_uri, 1)
    def foreign_macro_definition():
        response = session.rpc("textDocument/definition", {"textDocument": {"uri": other_uri},
            "position": {"line": 0, "character": 8}})
        require("result" in response and response["result"] is None,
            "undefined macro did not return an explicit null definition result")
    check(checks, "lsp_second_document_cannot_resolve_foreign_macro", foreign_macro_definition)
    check(checks, "lsp_first_definition_survives_second_document_open", definition)
    session.send("textDocument/didClose", {"textDocument": {"uri": other_uri}})
    check(checks, "lsp_second_document_close_clears_own_diagnostics", lambda: require(
        session.diagnostics(other_uri, None).get("diagnostics") == [],
        "second document close did not clear its diagnostics"))
    check(checks, "lsp_first_definition_survives_second_document_close", definition)
    session.send("textDocument/didClose", {"textDocument": text_document})
    check(checks, "lsp_closed_document_clears_diagnostics", lambda: require(session.diagnostics(uri, None).get("diagnostics") == [], "close did not clear diagnostics"))
    check(checks, "lsp_closed_document_hover_negative", lambda: require(session.rpc("textDocument/hover", position(1, 12)).get("result") is None, "closed document retained stale hover state"))


def exercise_mcp(session, directory, nonce, checks, fallback_controls=None):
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
    if fallback_controls is not None:
        exercise_portable_fallback_negative(session, nonce, checks, fallback_controls)


def exercise_portable_fallback_negative(session, nonce, checks, fallback_controls):
    def unknown_tool_error():
        # This request ID is valid JSON-RPC data but cannot be a Windows
        # filename. The configured native backend is deliberately absent.
        request_id = 'portable/' + nonce + ':?"'
        session.send("tools/call", {"name": "__portable_unknown_" + nonce, "arguments": {}}, request_id)
        response = session.receive(lambda message: message.get("id") == request_id)
        error = response.get("error")
        require(response.get("jsonrpc") == "2.0" and "result" not in response and isinstance(error, dict)
            and error.get("code") == -32002, "unknown tool did not return a coherent JSON-RPC backend error")
        message = error.get("message", "")
        selected = fallback_controls["T32_LSP_MCP_TOOL_RUNNER_BIN"]
        require(isinstance(message, str) and message.startswith("Tool backend failed: " + selected + ": ")
            and fallback_controls["SIMPLE_RUNTIME"] not in message,
            "missing native backend silently selected an ambient/source runtime or failed before launch")
        require("/usr/bin/timeout" not in message and "/tmp/t32_lsp_mcp_args_" not in message,
            "unknown tool reached a POSIX executable or shared argument path")
        require(session.rpc("ping").get("result") == {}, "server did not remain usable after unknown-tool error")
    check(checks, "mcp_unknown_tool_controlled_missing_executable", unknown_tool_error)
    check(checks, "mcp_unknown_tool_private_arguments_cleaned", lambda: require(
        not list(Path(fallback_controls["TMPDIR"]).glob("t32-lsp-mcp-tool-*")),
        "private unknown-tool argument staging was not cleaned"))


def exercise_numeric_control(session, directory, nonce, checks, current_build=False):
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
    # parse_local requires a macro; cmm_parser_core binds that diagnostic to
    # CMM1004. Current mode uses this independent error, never the fixed lexer bug.
    body = "LOCAL\n" if current_build else "LOCAL &numeric_" + nonce + "\nPRINT &numeric_" + nonce + "\nENDDO\n"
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
    parser.add_argument("--current-build", action="store_true")
    parser.add_argument("--source-revision")
    parser.add_argument("--expected-binary-sha256")
    parser.add_argument("--build-receipt", type=Path)
    parser.add_argument("--run-current-build", action="store_true")
    parser.add_argument("--materialization-receipt", type=Path)
    parser.add_argument("--target", choices=WINDOWS_TARGETS)
    parser.add_argument("--producer", type=Path)
    parser.add_argument("--origin-run")
    parser.add_argument("--build-argv", nargs=argparse.REMAINDER)
    args = parser.parse_args(argv)
    if args.current_build or args.run_current_build:
        require_current_build_cwd()
    if args.run_current_build:
        require(not args.current_build and not args.numeric_control and args.producer is not None
            and args.origin_run and args.source_revision and args.materialization_receipt and args.target and args.build_argv,
            "observed build arguments missing or mixed with acceptance")
        return run_current_build(args)
    require(args.current_build or not any((args.source_revision, args.expected_binary_sha256, args.build_receipt,
        args.producer, args.origin_run, args.build_argv, args.materialization_receipt, args.target)),
        "current build inputs require explicit --current-build")
    require(not args.current_build or (args.source_revision and args.expected_binary_sha256 and args.build_receipt
        and args.materialization_receipt and args.target and not args.numeric_control
        and not args.producer and not args.origin_run and not args.build_argv),
        "current build requires source, output SHA, alias receipt, target and observed build receipt; operations run together")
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
        require(windows_native_header(binary), "expected an actual Windows native artifact")
        if args.current_build:
            binding, build_identities, build_origin = validate_current_build(binary, args.profile,
                args.source_revision, args.expected_binary_sha256, args.build_receipt, args.materialization_receipt, args.target)
            identities.update(build_identities)
            source_blobs = binding["source_blob_ids"]
            expected_binary_sha = args.expected_binary_sha256
        else:
            require(digest(binary) == HASHES[args.profile], "artifact SHA differs from the exact retained acceptance input")
            paths = ["examples/10_tooling/trace32_tools/cmm_lsp/lsp_handlers.spl", "examples/10_tooling/trace32_tools/t32_lsp_mcp/tools.spl"]
            result = subprocess.run(["git", "rev-parse", SOURCE + "^{commit}", *[SOURCE + ":" + path for path in paths]], cwd=ROOT,
                stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=30, check=True, text=True)
            revisions = result.stdout.splitlines()
            require(revisions[0] == SOURCE and len(revisions) == len(paths) + 1, "source binding failed")
            source_blobs = dict(zip(paths, revisions[1:]))
            expected_binary_sha = HASHES[args.profile]
        identities.update({"binary": (binary, expected_binary_sha), "checker": (Path(__file__).resolve(), digest(Path(__file__).resolve()))})
        fallback_controls = None
        if args.current_build and args.profile == "t32_lsp_mcp":
            private_temp = directory / "fallback-private-temp"
            private_temp.mkdir(exist_ok=False)
            absent_native = directory / "portable-absent-native-tool-runner.exe"
            forbidden_runtime = directory / "forbidden-source-runtime.exe"
            require(not absent_native.exists() and not absent_native.is_symlink()
                and not forbidden_runtime.exists() and not forbidden_runtime.is_symlink(), "preserve absent fallback controls")
            fallback_controls = {"T32_LSP_MCP_TOOL_RUNNER_BIN": str(absent_native), "SIMPLE_RUNTIME": str(forbidden_runtime),
                "TMPDIR": str(private_temp), "TEMP": str(private_temp), "TMP": str(private_temp)}
        if fallback_controls is None:
            session = Session(binary, args.profile, directory, args.timeout)
        else:
            session = Session(binary, args.profile, directory, args.timeout, environment_controls=fallback_controls)
        handshake_started = time.monotonic()
        session.initialize(directory.as_uri())
        handshake_ms = (time.monotonic() - handshake_started) * 1000
        if args.numeric_control:
            numeric_observations = exercise_numeric_control(session, directory, secrets.token_hex(6), checks)
        else:
            if args.profile == "cmm_lsp":
                exercise_lsp(session, directory, secrets.token_hex(6), checks)
            else:
                exercise_mcp(session, directory, secrets.token_hex(6), checks, fallback_controls=fallback_controls)
            if args.current_build and args.profile == "cmm_lsp":
                numeric_observations = exercise_numeric_control(session, directory, secrets.token_hex(6), checks, current_build=True)
    except Exception as failure:
        failures.append(type(failure).__name__ + ": " + str(failure))
    finally:
        if session:
            try:
                session.close()
            except Exception as failure:
                failures.append(type(failure).__name__ + ": " + str(failure))
        for name, (path, expected) in identities.items():
            try:
                if digest(path) != expected:
                    failures.append(name + " bytes changed during new operations")
            except Exception as failure:
                failures.append(name + " immutability check: " + str(failure))
        if args.current_build and "binding" in locals():
            try:
                require(current_source_binding(args.source_revision, args.materialization_receipt) == binding, "current source changed during new operations")
            except Exception as failure:
                failures.append("current source immutability: " + str(failure))
    failures.extend(value["name"] + ": " + value["failure"] for value in checks if value["status"] == "FAIL")
    receipt = {"schema": "phase4-distinct-cmm-host-acceptance/1", "profile": args.profile, "status": "FAIL" if failures else "PASS",
        "accepted_origin_run": ORIGIN if not args.current_build else None,
        "accepted_build_source_revision": SOURCE if not args.current_build else None,
        "input_mode": "current_build" if args.current_build else "historical_pinned",
        "build_origin_run": locals().get("build_origin"), "build_source_revision": args.source_revision if args.current_build else None,
        "source_blob_ids": locals().get("source_blobs", {}),
        "scope": "new offline host operations only; required session initialization/cleanup are not baseline acceptance reruns",
        "hardware_operations_attempted": False, "baseline_suite_reexecuted": False,
        "diagnostic_case": "expanded_offline_functions_and_numeric_parameters" if args.current_build and args.profile == "cmm_lsp"
            else "numeric_parameter_control_not_macro_acceptance" if args.numeric_control else "expanded_offline_functions",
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
    if locals().get("fallback_controls") is not None:
        receipt["fallback_negative_controls"] = fallback_controls
        receipt["fallback_negative_scope"] = "controlled missing native executable and private-argument cleanup; no configured-runner success or ambient/source-runtime execution"
    args.evidence.write_text("\n".join(sdn(receipt)) + "\n", encoding="utf-8")
    print(receipt["status"] + ": " + args.profile + "; " + str(len(checks)) + " new operations; " + "; ".join(failures))
    return 1 if failures else 0


if __name__ == "__main__":
    raise SystemExit(main())
