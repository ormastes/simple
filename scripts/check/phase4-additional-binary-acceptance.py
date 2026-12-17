#!/usr/bin/env python3
"""Accept explicit native tools; worker execution and hardware I/O stay separate."""
import argparse
import ctypes
from ctypes import wintypes
import hashlib
import importlib.util
import json
import math
import os
from pathlib import Path
import queue
import re
import secrets
import shutil
import signal
import subprocess
import sys
import tempfile
import threading
import time

SPEC = importlib.util.spec_from_file_location(
    "phase4_protocol_acceptance", Path(__file__).with_name("phase4-tool-binary-acceptance.py"))
protocol = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(protocol)
require = protocol.require
WORKSPACE = Path(__file__).resolve().parents[2]
CREATION_FLAGS = subprocess.CREATE_NO_WINDOW if os.name == "nt" else 0
_JOB_OBJECT_EXTENDED_LIMIT_INFORMATION = 9
_JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE = 0x00002000


class _WindowsKillOnCloseJob:
    """Bind a Windows child process tree to a kill-on-close Job Object."""

    def __init__(self):
        self.handle = None
        if os.name != "nt":
            return
        kernel32 = ctypes.WinDLL("kernel32", use_last_error=True)
        kernel32.CreateJobObjectW.argtypes = [ctypes.c_void_p, wintypes.LPCWSTR]
        kernel32.CreateJobObjectW.restype = wintypes.HANDLE
        kernel32.SetInformationJobObject.argtypes = [
            wintypes.HANDLE, ctypes.c_int, ctypes.c_void_p, wintypes.DWORD]
        kernel32.SetInformationJobObject.restype = wintypes.BOOL
        kernel32.AssignProcessToJobObject.argtypes = [wintypes.HANDLE, wintypes.HANDLE]
        kernel32.AssignProcessToJobObject.restype = wintypes.BOOL
        kernel32.TerminateJobObject.argtypes = [wintypes.HANDLE, wintypes.UINT]
        kernel32.TerminateJobObject.restype = wintypes.BOOL
        kernel32.CloseHandle.argtypes = [wintypes.HANDLE]
        kernel32.CloseHandle.restype = wintypes.BOOL
        self._kernel32 = kernel32
        handle = kernel32.CreateJobObjectW(None, None)
        if not handle:
            raise ctypes.WinError(ctypes.get_last_error())
        self.handle = handle
        try:
            class _IoCounters(ctypes.Structure):
                _fields_ = [("ReadOperationCount", ctypes.c_uint64),
                            ("WriteOperationCount", ctypes.c_uint64),
                            ("OtherOperationCount", ctypes.c_uint64),
                            ("ReadTransferCount", ctypes.c_uint64),
                            ("WriteTransferCount", ctypes.c_uint64),
                            ("OtherTransferCount", ctypes.c_uint64)]

            class _BasicLimitInfo(ctypes.Structure):
                _fields_ = [("PerProcessUserTimeLimit", ctypes.c_int64),
                            ("PerJobUserTimeLimit", ctypes.c_int64),
                            ("LimitFlags", wintypes.DWORD),
                            ("MinimumWorkingSetSize", ctypes.c_size_t),
                            ("MaximumWorkingSetSize", ctypes.c_size_t),
                            ("ActiveProcessLimit", wintypes.DWORD),
                            ("Affinity", ctypes.c_size_t),
                            ("PriorityClass", wintypes.DWORD),
                            ("SchedulingClass", wintypes.DWORD)]

            class _ExtendedLimitInfo(ctypes.Structure):
                _fields_ = [("BasicLimitInformation", _BasicLimitInfo),
                            ("IoInfo", _IoCounters),
                            ("ProcessMemoryLimit", ctypes.c_size_t),
                            ("JobMemoryLimit", ctypes.c_size_t),
                            ("PeakProcessMemoryUsed", ctypes.c_size_t),
                            ("PeakJobMemoryUsed", ctypes.c_size_t)]

            info = _ExtendedLimitInfo()
            info.BasicLimitInformation.LimitFlags = _JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE
            ok = kernel32.SetInformationJobObject(
                handle, _JOB_OBJECT_EXTENDED_LIMIT_INFORMATION,
                ctypes.byref(info), ctypes.sizeof(info))
            if not ok:
                raise ctypes.WinError(ctypes.get_last_error())
        except Exception:
            self.close()
            raise

    def assign(self, process):
        if not self.handle:
            return False
        return bool(self._kernel32.AssignProcessToJobObject(
            self.handle, wintypes.HANDLE(int(process._handle))))

    def terminate(self, exit_code=1):
        if not self.handle:
            return False
        return bool(self._kernel32.TerminateJobObject(self.handle, exit_code))

    def close(self):
        if self.handle:
            self._kernel32.CloseHandle(self.handle)
            self.handle = None
SCOPES = {
    "simple_interpreter": "standalone forced interpreter product; native execution, mode receipt, conflicts and parser errors; no full CLI or BDD admission",
    "t32_mcp_server": "native application readiness/options wrapper only; no MCP transport or hardware claim",
    "serial_mcp": "JSONL and Content-Length initialize/list, schema and held-open invalid-argument/unknown-method checks; no serial hardware I/O",
    "sj": "native Git passthrough; explicit --require-native-sj-status adds pinned JJ-backed status in an isolated fixture; no external repository mutation",
    "simple_test_runner": "canonical green/red/zero calibration using a separate explicit compiler",
    "simple_build_runner": "environment digest and canonical manifest validation; no worker execution or build admission",
}


def t32_mcp_server(binary, evidence):
    for name, argv, expected in (
        ("ready-default", ["--log-mode=json"], {"status": "ready", "frontend": "full", "server": "TRACE32 MCP Server", "version": "0.1.0"}),
        ("ready-cold", ["--log-mode=json", "--frontend", "cold"], {"status": "ready", "frontend": "cold", "server": "TRACE32 MCP Server", "version": "0.1.0"}),
        ("version", ["--log-mode=json", "--version"], {"status": "ok", "version": "0.1.0"}),
    ):
        rc, output = evidence.run(name, [binary, *argv])
        require(rc == 0, name + " did not exit normally")
        payload = json.loads(output)
        require(payload.get("command") == "t32-mcp-server" and
                all(payload.get(key) == value for key, value in expected.items()),
                name + " returned incorrect readiness/version data")
        evidence.checks += 1
    for name, argv, diagnostic in (("unknown-option", ["--unknown"], "Unknown option: --unknown"),
                                  ("invalid-log-mode", ["--log-mode=noisy"], "invalid --log-mode: noisy")):
        rc, output = evidence.run(name, [binary, *argv])
        require(rc == 1, name + " must reject with ordinary exit1")
        stderr = (evidence.directory / (name + ".stderr")).read_text(encoding="utf-8", errors="replace")
        require(diagnostic in output + stderr, name + " missing actual rejection diagnostic")
        evidence.checks += 1


class PrerequisiteFailure(AssertionError):
    """A required compiler operation failed before runner calibration started."""


def digest(path):
    result = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            result.update(chunk)
    return result.hexdigest()


def native_identity(path):
    path = path.resolve(strict=True)
    with path.open("rb") as stream:
        header = stream.read(4)
    require(header.startswith((b"MZ", b"\x7fELF", b"\xcf\xfa\xed\xfe", b"\xfe\xed\xfa\xcf")),
            "expected a native executable, not a source wrapper")
    return path, digest(path)


class Evidence:
    def __init__(self, directory, timeout):
        self.directory = directory
        directory.mkdir(parents=True, exist_ok=False)
        self.timeout = timeout
        self.checks = 0
        self.runner_calibrations_started = 0
        self.identities = {}
        self.performance_observations = {}

    def run(self, name, command, cwd=WORKSPACE, env=None, timeout=None):
        command = list(map(str, command))
        record = self.directory / name
        record.with_suffix(".command.sdn").write_text(
            "argv:\n" + "".join("  - " + json.dumps(arg) + "\n" for arg in command)
            + "cwd: " + json.dumps(str(cwd)) + "\n", encoding="utf-8")
        # Files retain unmodified output and cannot deadlock on a full pipe.
        with record.with_suffix(".stdout").open("wb") as stdout, \
                record.with_suffix(".stderr").open("wb") as stderr:
            job = None
            job_assigned = False
            timed_out = False
            cleanup_failures = []
            try:
                if os.name == "nt":
                    try:
                        job = _WindowsKillOnCloseJob()
                    except Exception:
                        job = None
                process = subprocess.Popen(command, cwd=cwd, env=env, stdin=subprocess.DEVNULL,
                    stdout=stdout, stderr=stderr, creationflags=CREATION_FLAGS,
                    start_new_session=os.name != "nt")
                if job is not None:
                    try:
                        job_assigned = job.assign(process)
                    except Exception:
                        job_assigned = False
                try:
                    process.wait(timeout=self.timeout if timeout is None else timeout)
                except subprocess.TimeoutExpired:
                    timed_out = True
                    try:
                        if os.name == "nt":
                            job_terminated = False
                            if job_assigned and job is not None:
                                try:
                                    job_terminated = job.terminate(1)
                                except Exception as failure:
                                    cleanup_failures.append("job terminate: " + repr(failure))
                            if not job_terminated:
                                taskkill = os.path.join(os.environ["SystemRoot"], "System32", "taskkill.exe")
                                cleanup = subprocess.run([taskkill, "/PID", str(process.pid), "/T", "/F"],
                                    stdout=stderr, stderr=stderr, creationflags=CREATION_FLAGS, timeout=5)
                                if cleanup.returncode != 0:
                                    cleanup_failures.append("owned process-tree cleanup exit=" + str(cleanup.returncode))
                        else:
                            try:
                                os.killpg(process.pid, signal.SIGKILL)
                            except ProcessLookupError:
                                pass
                    except Exception as failure:
                        cleanup_failures.append("owned process-tree cleanup: " + repr(failure))
                    finally:
                        # Tree cleanup may itself time out or fail. Always attempt
                        # to terminate/reap the direct child within a finite bound.
                        try:
                            if process.poll() is None:
                                process.kill()
                        except Exception as failure:
                            cleanup_failures.append("direct child kill: " + repr(failure))
                        try:
                            process.wait(timeout=5)
                        except Exception as failure:
                            cleanup_failures.append("direct child wait: " + repr(failure))
            finally:
                if job is not None:
                    job.close()
        record.with_suffix(".exit.sdn").write_text(
            "exit_status: " + (str(process.returncode) if process.returncode is not None else "null")
            + f"\ntimed_out: {str(timed_out).lower()}\n"
            + "cleanup_failures: " + json.dumps(cleanup_failures) + "\n")
        cleanup_detail = "; " + "; ".join(cleanup_failures) if cleanup_failures else ""
        require(not timed_out, name + " exceeded its deadline" + cleanup_detail)
        require(record.with_suffix(".stdout").stat().st_size <= 4 * 1024 * 1024,
                name + " stdout exceeded bound")
        output = record.with_suffix(".stdout").read_text(encoding="utf-8", errors="replace")
        return process.returncode, re.sub(r"\x1b\[[0-?]*[ -/]*[@-~]", "", output)


def serial_mcp(binary, evidence):
    gate = WORKSPACE / "test/02_integration/app/mcp_native_stdio_protocol_test.py"
    receipt = evidence.directory / "serial-transports.json"
    per_request = min(evidence.timeout, 60)
    rc, _ = evidence.run("serial-transports", [sys.executable, gate, "--binary", binary,
        "--receipt", receipt, "--timeout", per_request], timeout=4 * per_request + 20)
    require(rc == 0 and receipt.is_file(), "existing native transport gate failed")
    transport = json.loads(receipt.read_text(encoding="utf-8"))
    results = transport.get("results", [])
    require(transport.get("pass") is True and transport.get("sha256_before") == digest(binary)
            and transport.get("sha256_after") == digest(binary)
            and len(results) == 2 and {result.get("mode") for result in results} == {"jsonl", "content-length"}
            and all(result.get("pass") is True and result.get("response_count") == 2
                    and result.get("stdin_open_during_responses") is True for result in results),
            "native transport receipt does not prove both held-open transports")
    evidence.checks += 2
    messages = queue.Queue(maxsize=32)
    with (evidence.directory / "serial.stderr").open("wb") as stderr, \
            (evidence.directory / "serial.stdout").open("wb") as raw_stdout:
        metrics = protocol.ProtocolMetrics(evidence.performance_observations)
        process = subprocess.Popen([str(binary)], cwd=WORKSPACE, stdin=subprocess.PIPE,
            stdout=subprocess.PIPE, stderr=stderr, creationflags=CREATION_FLAGS)
        metrics.attach(process)

        class RecordingReader:
            def read(self, count=-1):
                value = process.stdout.read(count)
                raw_stdout.write(value)
                raw_stdout.flush()
                return value

            def readline(self, count=-1):
                value = process.stdout.readline(count)
                raw_stdout.write(value)
                raw_stdout.flush()
                return value

        reader = threading.Thread(target=protocol.read_messages,
            args=(RecordingReader(), messages, False), daemon=True)
        reader.start()
        transcript = evidence.directory / "serial-wire.sdn"

        def request(method, params, request_id):
            message = {"jsonrpc": "2.0", "method": method, "params": params}
            if request_id is not None:
                message["id"] = request_id
            with transcript.open("a", encoding="utf-8") as log:
                log.write("sent: " + json.dumps(json.dumps(message)) + "\n")
            metrics.sent(request_id, method)
            process.stdin.write(json.dumps(message).encode() + b"\n")
            process.stdin.flush()
            if request_id is None:
                return None
            deadline = time.monotonic() + evidence.timeout
            while True:
                remaining = deadline - time.monotonic()
                require(remaining > 0, "serial MCP response deadline exceeded")
                reply = messages.get(timeout=remaining)
                if isinstance(reply, Exception):
                    raise reply
                with transcript.open("a", encoding="utf-8") as log:
                    log.write("received: " + json.dumps(json.dumps(reply)) + "\n")
                require(isinstance(reply, dict), "serial MCP response must be an object")
                if reply.get("id") == request_id:
                    require(reply.get("jsonrpc") == "2.0", "invalid JSON-RPC version")
                    metrics.received(request_id, "protocol_error" if "error" in reply else "response")
                    return reply
        try:
            reply = request("initialize", {"protocolVersion": "2025-06-18", "capabilities": {},
                "clientInfo": {"name": "phase4-additional-acceptance", "version": "1"}}, 1)
            result = reply.get("result", {})
            require("error" not in reply and isinstance(result.get("capabilities"), dict)
                    and isinstance(result.get("protocolVersion"), str), "serial initialize failed")
            metrics.ready()
            evidence.checks += 1
            request("notifications/initialized", {}, None)
            reply = request("tools/list", {}, 2)
            require("error" not in reply, "serial tools/list failed")
            tools = reply.get("result", {}).get("tools")
            require(isinstance(tools, list) and tools, "serial tools/list empty")
            names = [tool.get("name") for tool in tools if isinstance(tool, dict)]
            require(len(names) == len(tools) and all(isinstance(name, str) and name for name in names)
                    and len(names) == len(set(names)), "serial tools/list names invalid")
            require({"ssh_serial_connect", "ssh_serial_exec", "serial_open", "serial_write", "serial_read"}
                    <= set(names), "serial tools/list missing real handlers")
            for tool in tools:
                schema = tool.get("inputSchema")
                require(isinstance(schema, dict) and schema.get("type") == "object"
                        and isinstance(schema.get("properties"), dict)
                        and isinstance(schema.get("required"), list)
                        and all(isinstance(key, str) and key in schema["properties"] for key in schema["required"]),
                        "serial tool input schema is missing or invalid: " + tool["name"])
            evidence.checks += 1
            reply = request("tools/call", {"name": "ssh_serial_connect", "arguments": {}}, 3)
            # This app's real handler returns an ordinary text result for invalid
            # parameters; do not invent an isError requirement absent from its API.
            require(protocol.tool_text(reply).strip() == "Missing required argument: device",
                    "serial connection handler did not reject the missing device argument")
            require(process.poll() is None, "serial server exited while stdin remained open")
            evidence.checks += 1
            # Missing argument above never opens a device. Exercise the actual
            # serial_open failure branch with an absent ordinary pathname, not
            # a guessed COM number or a physical serial device.
            with tempfile.TemporaryDirectory(prefix="serial-mcp-negative-") as fixture:
                device = str(Path(fixture) / "absent-parent" / "serial-device")
                require(not Path(device).parent.exists() and not Path(device).exists(),
                        "serial negative fixture must have an absent parent")
                reply = request("tools/call", {"name": "serial_open", "arguments":
                    {"device": device, "baud": 115200}}, 30)
                require("error" not in reply and protocol.tool_text(reply).strip() ==
                        "Failed to open serial port: " + device + " at 115200 baud",
                        "serial_open did not reject a nonexistent device pathname")
                require(not Path(device).parent.exists() and not Path(device).exists(),
                        "serial_open created the absent device fixture")
                require(process.poll() is None,
                        "serial server exited after failed device open with stdin open")
                evidence.checks += 1
            reply = request("phase4/unknown-method", {}, 4)
            require(reply.get("error", {}).get("code") == -32601 and "result" not in reply,
                    "serial unknown method must return -32601")
            require(process.poll() is None, "serial server exited after unknown method while stdin remained open")
            evidence.checks += 1
        finally:
            metrics.finish()
            if process.poll() is None:
                process.terminate()
                try:
                    process.wait(timeout=5)
                except subprocess.TimeoutExpired:
                    process.kill()
                    process.wait(timeout=5)
            reader.join(timeout=2)
            process.stdout.close()
            if not process.stdin.closed:
                process.stdin.close()
            (evidence.directory / "serial-exit.sdn").write_text(
                f"final_exit_status: {process.returncode}\ntermination: client_cleanup\n")


def sj_native_status(binary, evidence, cwd, env, name, dependency_receipt):
    try:
        require(dependency_receipt is not None, "verified JJ dependency receipt is required")
        receipt = Path(dependency_receipt).resolve(strict=True)
        fields = {}
        for line in receipt.read_text(encoding="utf-8-sig").splitlines():
            key, separator, value = line.partition(":")
            require(separator and key not in fields, "invalid or duplicate JJ dependency receipt field")
            fields[key] = value.strip()
        require(fields.get("schema") == "phase4-jj-dependency-v1"
                and fields.get("release") == "v0.32.0" and fields.get("asset_id") == "279973845"
                and fields.get("archive_sha256") == "40115098cbb2f1093d7040716fdda118969fa41c5be8dc5a4581a3644ee76ffa",
                "JJ dependency receipt does not bind the approved release archive")
        pinned = Path(json.loads(fields["path"]))
        require(pinned.is_absolute() and not pinned.is_symlink(), "pinned JJ path must be absolute and not a symlink")
        jj, jj_hash = native_identity(pinned)
        require(jj_hash == fields.get("binary_sha256"), "pinned JJ binary hash differs from dependency receipt")
        env = dict(env, PATH=str(jj.parent) + os.pathsep + env.get("PATH", ""))
        selected = shutil.which("jj", path=env["PATH"])
        require(selected is not None and Path(selected).resolve(strict=True) == jj,
                "bare JJ lookup does not resolve the pinned dependency image")
    except Exception as failure:
        raise PrerequisiteFailure("native SJ status BLOCKED: " + str(failure)) from failure
    evidence.identities["jj"] = (jj, jj_hash)
    evidence.identities["jj-dependency-receipt"] = (receipt, digest(receipt))
    try:
        rc, version = evidence.run("jj-version", [jj, "--version"], cwd, env)
        if rc != 0 or version.strip() != "jj 0.32.0-44de571887f261a94f543d977a7ab3a9df918aba":
            raise PrerequisiteFailure("native SJ status BLOCKED: dependency does not match official JJ 0.32.0 pin")
        evidence.checks += 1
        rc, _ = evidence.run("jj-init", [jj, "git", "init", "--colocate", "."], cwd, env)
        if rc != 0:
            raise PrerequisiteFailure("native SJ status BLOCKED: cannot initialize isolated JJ fixture")
        rc, _ = evidence.run("jj-snapshot", [jj, "-R", cwd, "--no-pager", "--color", "never", "debug", "snapshot"], cwd, env)
        if rc != 0:
            raise PrerequisiteFailure("native SJ status BLOCKED: cannot snapshot nonce fixture")
        evidence.checks += 1
        rc, expected = evidence.run("jj-status", [jj, "-R", cwd, "--ignore-working-copy", "--no-pager", "--color", "never", "status"], cwd, env)
        require(rc == 0 and name in expected, "direct pinned JJ status did not identify nonce fixture")
        evidence.checks += 1
        rc, actual = evidence.run("sj-native-status", [binary, "status"], cwd, env)
        require(rc == 0 and actual.replace("\r\n", "\n").strip() == expected.replace("\r\n", "\n").strip(),
                "native SJ status differs from the actual isolated JJ repository")
        evidence.checks += 1

    finally:
        require(digest(jj) == jj_hash, "pinned JJ bytes changed during native SJ acceptance")


def sj(binary, evidence, require_native_status=False, dependency_receipt=None):
    git = shutil.which("git")
    require(git is not None, "native Git dependency unavailable")
    git, git_hash = native_identity(Path(git))
    evidence.identities["git"] = (git, git_hash)
    env = dict(os.environ, GIT_CONFIG_NOSYSTEM="1", GIT_CONFIG_GLOBAL=os.devnull)
    for key in ("GIT_DIR", "GIT_WORK_TREE", "GIT_INDEX_FILE", "GIT_COMMON_DIR",
                "GIT_OBJECT_DIRECTORY", "GIT_ALTERNATE_OBJECT_DIRECTORIES", "GIT_CONFIG_COUNT",
                "GIT_CONFIG_PARAMETERS"):
        env.pop(key, None)
    with tempfile.TemporaryDirectory(prefix="phase4-sj-") as directory:
        cwd = Path(directory)
        rc, version = evidence.run("git-version", [git, "--version"], cwd, env)
        require(rc == 0 and version.startswith("git version "), "Git dependency cannot run")
        evidence.checks += 1
        rc, _ = evidence.run("git-init", [git, "-c", "init.defaultBranch=acceptance", "init", "--quiet"], cwd, env)
        require(rc == 0, "cannot initialize isolated Git fixture")
        name = "phase4-" + secrets.token_hex(8) + ".txt"
        (cwd / name).write_text("isolated native SJ acceptance\n")
        rc, raw_version = evidence.run("sj-version", [binary, "raw", "git", "--version"], cwd, env)
        require(rc == 0 and raw_version.strip() == version.strip(), "SJ did not pass through Git version")
        evidence.checks += 1
        rc, status = evidence.run("sj-status", [binary, "raw", "git", "status", "--porcelain=v1", "--untracked-files=all"], cwd, env)
        require(rc == 0 and status.strip() == "?? " + name, "SJ did not report the actual isolated repository")
        evidence.checks += 1
        if require_native_status:
            sj_native_status(binary, evidence, cwd, env, name, dependency_receipt)


def simple_interpreter(binary, evidence):
    shell = shutil.which("sh")
    require(shell is not None, "canonical interpreter product acceptance requires sh")
    owner = WORKSPACE / "scripts/bootstrap/tests/canonical-interpreter-product-test.shs"
    require(owner.is_file(), "canonical interpreter product acceptance owner is missing")
    retained = evidence.directory / "canonical-product"
    rc, output = evidence.run("canonical-interpreter-product", [shell, owner.as_posix(),
        binary.as_posix(), retained.as_posix()])
    require(rc == 0 and
            "PASS: canonical interpreter product mode, conflicts, errors and CLI surface" in output,
            "standalone interpreter failed canonical native product acceptance")
    evidence.checks += 1


def simple_test_runner(binary, evidence, compiler):
    try:
        require(compiler is not None, "--compiler is required for standalone test runner acceptance")
        compiler, compiler_hash = native_identity(compiler)
        require(not os.path.samefile(binary, compiler) and digest(binary) != compiler_hash,
                "test runner requires a different compiler executable")
        evidence.identities["compiler"] = (compiler, compiler_hash)
        rc, version = evidence.run("compiler-version", [compiler, "--version"])
        # Version is identity only. Independent producer qualification binds
        # this hash, and even a qualified bootstrap compiler may not support run.
        require(rc == 0 and "simple" in version.lower()
                and not any(marker in version.lower() for marker in ("bootstrap seed", "rust-built")),
                "explicit compiler version is not recognized Simple or identifies a bootstrap seed")
        evidence.checks += 1
        token = "phase4-runner-prerequisite-" + secrets.token_hex(16)
        probe = evidence.directory / "compiler-run-probe.spl"
        probe.write_text('fn main() -> i64:\n    print "' + token + '"\n    return 0\n', encoding="utf-8")
        (evidence.directory / "compiler-run-probe.expected.stdout").write_text(token + "\n", encoding="utf-8")
        rc, output = evidence.run("compiler-run-probe", [compiler, "run", probe])
        require(rc == 0 and output.replace("\r\n", "\n") == token + "\n",
                "explicit compiler cannot execute the required run FILE operation with exact output")
        evidence.checks += 1
    except Exception as failure:
        raise PrerequisiteFailure("standalone runner compiler prerequisite: " + str(failure)) from failure
    env = dict(os.environ, SIMPLE_BINARY=str(compiler), SIMPLE_RUNTIME=str(compiler),
               SIMPLE_LIB=str(WORKSPACE / "src"))
    for name, code, summary, marker in (
        ("green", 0, "Results: 1 total, 1 passed, 0 failed", "executes an it body that passes"),
        ("red", 1, "Results: 1 total, 0 passed, 1 failed", "executes an it body that fails"),
        ("zero", 1, "--assert-ran: no BDD examples executed", "")):
        fixture = WORKSPACE / "scripts/check/fixtures" / ("test_runner_calibration_" + name + "_spec.spl")
        require(fixture.is_file(), "canonical calibration fixture missing: " + str(fixture))
        evidence.runner_calibrations_started += 1
        rc, output = evidence.run("runner-" + name, [binary, fixture, "--mode=interpreter",
            "--no-session-daemon", "--sequential", "--no-db", "--no-cache", "--assert-ran", "--fail-fast"], env=env)
        require(rc == code and summary in output and marker in output,
                "standalone test runner failed " + name + " calibration")
        if name == "red":
            require("expected 1 to equal 2" in output, "red calibration did not execute its false assertion")
        evidence.checks += 1


def manifest_fixture(binary, binary_hash, source_hash, invalid=False):
    """Canonical SIMPLE-BUILD-RUN-4 scalar wire, check-only (never executed).

    Field order/escaping: std.common.build_manager.codec.builder_encode_run_v1
    and builder_wire_task_body_v1. All supplied hashes identify real files;
    this parsing fixture does not claim that the manager is a worker provider.
    """
    fields = ["SIMPLE-BUILD-RUN-4", "1", "1", "1", "local", "local", "", ".",
              str(binary), binary_hash, "1", "1", "acceptance", "1", "unit",
              "invalid-digest" if invalid else binary_hash, source_hash, binary_hash,
              str(binary), binary_hash, "1000", "1048576", "0", "1", "--help",
              "0", "0", "1", "not-executed.bin"]
    return "".join(value.replace("%", "%25").replace("\t", "%09").replace("\r", "%0D").replace("\n", "%0A")
                   + "\n" for value in fields)


def simple_build_runner(binary, evidence):
    rc, output = evidence.run("environment-digest", [binary, "task-environment-digest"])
    require(rc == 0 and re.fullmatch(r"[0-9a-f]{64}\s*", output) is not None,
            "build runner did not return its real environment digest")
    evidence.checks += 1
    binary_hash = digest(binary)
    for invalid in (False, True):
        name = "manifest-invalid" if invalid else "manifest-valid"
        manifest = evidence.directory / (name + ".wire")
        manifest.write_text(manifest_fixture(binary, binary_hash, digest(Path(__file__)), invalid), encoding="utf-8")
        rc, output = evidence.run(name, [binary, "check", "--manifest", manifest])
        if invalid:
            require(rc == 2 and "invalid task identity digest" in output,
                    "build runner did not reject invalid manifest identity")
        else:
            require(rc == 0 and "builder: manifest valid tasks=1 hosts=1" in output,
                    "build runner did not validate the canonical manifest")
        evidence.checks += 1


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", required=True, type=Path)
    parser.add_argument("--profile", required=True, choices=SCOPES)
    parser.add_argument("--compiler", type=Path)
    parser.add_argument("--require-native-sj-status", action="store_true")
    parser.add_argument("--jj-dependency-receipt", type=Path)
    parser.add_argument("--evidence", required=True, type=Path)
    parser.add_argument("--timeout", type=float, default=60)
    args = parser.parse_args(argv)
    started = time.monotonic()
    passed, error, binary_hash, evidence = False, "", "", None
    failure_kind = "none"
    require(not args.evidence.exists(), "evidence path already exists; preserve the prior attempt")
    try:
        require(math.isfinite(args.timeout) and args.timeout > 0, "timeout must be finite and positive")
        require(not args.require_native_sj_status or args.profile == "sj",
                "--require-native-sj-status applies only to the SJ profile")
        binary, binary_hash = native_identity(args.binary)
        require(binary != args.evidence.resolve(), "evidence must not overwrite the executable")
        evidence = Evidence(args.evidence.resolve().with_suffix(".artifacts"), args.timeout)
        evidence.identities["binary"] = (binary, binary_hash)
        if args.profile == "simple_test_runner":
            simple_test_runner(binary, evidence, args.compiler)
        elif args.profile == "sj":
            sj(binary, evidence, args.require_native_sj_status, args.jj_dependency_receipt)
        else:
            globals()[args.profile](binary, evidence)
        passed = True
    except Exception as failure:
        error = type(failure).__name__ + ": " + str(failure)
        failure_kind = "prerequisite" if isinstance(failure, PrerequisiteFailure) else "artifact"
    finally:
        if evidence is not None:
            for name, (path, expected) in evidence.identities.items():
                try:
                    require(digest(path) == expected, name + " bytes changed during acceptance")
                except Exception as failure:
                    passed = False
                    failure_kind = "identity"
                    error += "; " + str(failure)
    rows = ['schema: "phase4-additional-binary-acceptance/1"',
            'producer_qualification: "external receipt required; version alone is not qualification"',
            "binary: " + json.dumps(str(args.binary)), 'sha256: "' + binary_hash + '"',
            "profile: " + json.dumps(args.profile), "scope: " + json.dumps(SCOPES[args.profile]),
            'native_sj_status: "' + ("REQUIRED" if args.require_native_sj_status else "NOT_REQUESTED") + '"',
            'status: "' + ("PASS" if passed else "FAIL") + '"',
            "failure_kind: " + json.dumps(failure_kind),
            "checks: " + str(evidence.checks if evidence else 0),
            "runner_calibrations_started: " + str(evidence.runner_calibrations_started if evidence else 0),
            "elapsed_ms: " + str(round((time.monotonic() - started) * 1000)),
            "error: " + json.dumps(error),
            protocol.performance_sdn(evidence.performance_observations if evidence else None).rstrip(), "dependencies:"]
    if evidence:
        for name, (path, value) in evidence.identities.items():
            if name != "binary":
                rows.extend(["  - name: " + name, "    path: " + json.dumps(str(path)),
                             '    sha256: "' + value + '"'])
    args.evidence.parent.mkdir(parents=True, exist_ok=True)
    args.evidence.write_text("\n".join(rows) + "\n", encoding="utf-8")
    print(("PASS" if passed else "FAIL") + ": " + args.profile + " " + error)
    return 0 if passed else 1


if __name__ == "__main__":
    raise SystemExit(main())
