"""Subprocess checker fixtures only; these tests never qualify native artifacts."""
import importlib.util
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time
import unittest
from unittest.mock import patch

SPEC = importlib.util.spec_from_file_location(
    "additional_acceptance", Path(__file__).with_name("phase4-additional-binary-acceptance.py"))
acceptance = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(acceptance)

FAKE = r'''
import json, os, subprocess, sys
from pathlib import Path
mode, role = sys.argv[1:3]
args = sys.argv[3:]
if role == 'compiler':
    if args == ['--version']:
        print('Simple self-hosted checker fixture')
    elif args[0] == 'run':
        import re
        if mode == 'unsupported-run':
            print('Unknown command: run')
            sys.exit(2)
        source = Path(args[1]).read_text()
        token = re.search(r'print "([^"]+)"', source).group(1)
        print('wrong-token' if mode == 'wrong-run-token' else token)
elif role == 'transport-gate':
    import hashlib
    binary = Path(args[args.index('--binary') + 1])
    receipt = Path(args[args.index('--receipt') + 1])
    value = hashlib.sha256(binary.read_bytes()).hexdigest()
    result = {'binary': str(binary), 'sha256_before': value, 'sha256_after': value,
              'pass': True, 'results': [
                  {'mode': name, 'pass': True, 'response_count': 2, 'stdin_open_during_responses': True}
                  for name in ('jsonl', 'content-length')]}
    if mode == 'one-transport': result['results'].pop()
    receipt.write_text(json.dumps(result))
elif role == 'serial_mcp':
    if mode == 'crash': sys.exit(7)
    for line in sys.stdin.buffer:
        request = json.loads(line)
        if 'id' not in request: continue
        method = request['method']
        if method == 'initialize':
            result = {'capabilities': {}, 'protocolVersion': '2025-06-18'}
        elif method == 'tools/list':
            names = ['ssh_serial_connect','ssh_serial_exec','serial_open','serial_write','serial_read']
            if mode == 'missing-handler': names.pop()
            result = {'tools': [{'name': name, 'inputSchema': {'type': 'object', 'properties': {}, 'required': []}} for name in names]}
            if mode == 'missing-schema': result['tools'][0].pop('inputSchema')
            if mode == 'invalid-schema': result['tools'][0]['inputSchema']['required'] = ['missing']
        elif method == 'phase4/unknown-method' and mode != 'accepts-unknown-method':
            print(json.dumps({'jsonrpc':'2.0','id':request['id'],'error':{'code':-32601,'message':'Method not found'}}), flush=True)
            continue
        else:
            if method == 'tools/call' and request['params']['name'] == 'serial_open':
                device = request['params']['arguments']['device']
                if mode == 'creates-device': Path(device).parent.mkdir()
                message = ('Connected' if mode == 'accepts-device' else
                           'Failed to open serial port: wrong at 115200 baud' if mode == 'wrong-device' else
                           'Failed to open serial port: ' + device + ' at 115200 baud')
            else:
                message = 'Missing required argument: device' if mode != 'accepts-invalid' else 'Connected'
            result = {'content': [{'type':'text','text':message}]}
        print(json.dumps({'jsonrpc':'2.0','id':request['id'],'result':result}), flush=True)
elif role == 'sj':
    if mode == 'fake-status' and 'status' in args:
        print('?? fixed-name.txt')
    else:
        result = subprocess.run(args[1:])
        sys.exit(result.returncode)
elif role == 'simple_test_runner':
    name = Path(args[0]).name
    if 'green' in name:
        if mode != 'load-only': print('PASS executes an it body that passes')
        print('Results: 1 total, 1 passed, 0 failed')
    elif 'red' in name:
        print('FAIL executes an it body that fails')
        print('expected 1 to equal 2')
        print('Results: 1 total, 0 passed, 1 failed')
        sys.exit(0 if mode == 'red-exit-zero' else 1)
    else:
        print('--assert-ran: no BDD examples executed')
        sys.exit(0 if mode == 'accepts-empty' else 1)
elif role == 'simple_build_runner':
    if args == ['task-environment-digest']:
        print('Usage: buildrunner') if mode == 'help-only' else print('a' * 64)
    else:
        payload = Path(args[-1]).read_text()
        if 'invalid-digest' in payload and mode != 'accepts-invalid':
            print('builder: invalid task identity digest')
            sys.exit(2)
        print('builder: manifest valid tasks=1 hosts=1')
'''


class AdditionalAcceptanceTests(unittest.TestCase):
    def exercise(self, profile, mode="valid"):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            binary = root / "checker-fixture.py"
            binary.write_text(FAKE, encoding="utf-8")
            compiler = Path(sys.executable).resolve()
            evidence = acceptance.Evidence(root / "logs", 5)
            self.last_evidence = evidence
            real_popen = subprocess.Popen

            def launch(command, **kwargs):
                if str(command[0]) == str(binary):
                    command = [sys.executable, str(binary), mode, profile, *map(str, command[1:])]
                elif profile == "serial_mcp" and len(command) > 1 and str(command[1]).endswith("mcp_native_stdio_protocol_test.py"):
                    command = [sys.executable, str(binary), mode, "transport-gate", *map(str, command[2:])]
                elif profile == "simple_test_runner" and str(command[0]) == str(compiler):
                    command = [sys.executable, str(binary), mode, "compiler", *map(str, command[1:])]
                return real_popen(command, **kwargs)

            with patch.object(acceptance.subprocess, "Popen", side_effect=launch):
                if profile == "simple_test_runner":
                    acceptance.simple_test_runner(binary, evidence, compiler)
                else:
                    getattr(acceptance, profile)(binary, evidence)
            return evidence.checks

    def test_serial_held_open_real_handler_validation(self):
        self.assertEqual(self.exercise("serial_mcp"), 7)

    def test_serial_schema_and_unknown_method_parity(self):
        self.assertEqual(self.exercise("serial_mcp"), 7)

    def test_serial_metrics_record_existing_requests_and_absent_device_probe(self):
        self.exercise("serial_mcp")
        observations = self.last_evidence.performance_observations
        self.assertEqual([item["id"] for item in observations["request_latencies"]], [1, 2, 3, 30, 4])
        self.assertIsNotNone(observations["spawn_to_initialize_ready_ms"])
        self.assertEqual(self.last_evidence.checks, 7)

    def test_serial_rejects_missing_input_schema(self):
        with self.assertRaisesRegex(AssertionError, "input schema"):
            self.exercise("serial_mcp", "missing-schema")

    def test_serial_rejects_invalid_required_schema(self):
        with self.assertRaisesRegex(AssertionError, "input schema"):
            self.exercise("serial_mcp", "invalid-schema")

    def test_serial_rejects_unknown_method_success(self):
        with self.assertRaisesRegex(AssertionError, "unknown method must return -32601"):
            self.exercise("serial_mcp", "accepts-unknown-method")

    def test_serial_rejects_incomplete_transport_receipt(self):
        with self.assertRaisesRegex(AssertionError, "both held-open transports"):
            self.exercise("serial_mcp", "one-transport")

    def test_serial_rejects_missing_handler(self):
        with self.assertRaisesRegex(AssertionError, "missing real handlers"):
            self.exercise("serial_mcp", "missing-handler")

    def test_serial_rejects_accepted_invalid_arguments(self):
        with self.assertRaisesRegex(AssertionError, "did not reject"):
            self.exercise("serial_mcp", "accepts-invalid")

    def test_serial_rejects_premature_eof(self):
        with self.assertRaises(EOFError):
            self.exercise("serial_mcp", "crash")

    @unittest.skipUnless(shutil.which("git"), "native Git dependency unavailable")
    def test_sj_checks_actual_isolated_repository(self):
        self.assertEqual(self.exercise("sj"), 3)

    @unittest.skipUnless(shutil.which("git"), "native Git dependency unavailable")
    def test_sj_rejects_canned_status(self):
        with self.assertRaisesRegex(AssertionError, "actual isolated repository"):
            self.exercise("sj", "fake-status")

    def test_runner_discriminates_green_red_and_zero(self):
        self.assertEqual(self.exercise("simple_test_runner"), 5)

    def test_runner_unsupported_run_is_prerequisite_failure(self):
        with self.assertRaisesRegex(acceptance.PrerequisiteFailure, "run FILE"):
            self.exercise("simple_test_runner", "unsupported-run")
        self.assertEqual(self.last_evidence.runner_calibrations_started, 0)

    def test_runner_wrong_probe_token_is_prerequisite_failure(self):
        with self.assertRaisesRegex(acceptance.PrerequisiteFailure, "exact output"):
            self.exercise("simple_test_runner", "wrong-run-token")
        self.assertEqual(self.last_evidence.runner_calibrations_started, 0)

    def test_prerequisite_receipt_does_not_claim_runner_regression(self):
        with tempfile.TemporaryDirectory() as directory:
            receipt = Path(directory) / "prerequisite.sdn"
            with patch.object(acceptance, "simple_test_runner", side_effect=acceptance.PrerequisiteFailure("unsupported run")):
                self.assertEqual(acceptance.main(["--binary", sys.executable,
                    "--profile", "simple_test_runner", "--compiler", sys.executable,
                    "--evidence", str(receipt)]), 1)
            self.assertIn('failure_kind: "prerequisite"', receipt.read_text())
            self.assertIn('status: "FAIL"', receipt.read_text())
            self.assertIn("runner_calibrations_started: 0", receipt.read_text())

    def test_runner_rejects_summary_without_executed_body(self):
        with self.assertRaisesRegex(AssertionError, "green calibration"):
            self.exercise("simple_test_runner", "load-only")

    def test_runner_rejects_false_green_exit(self):
        with self.assertRaisesRegex(AssertionError, "red calibration"):
            self.exercise("simple_test_runner", "red-exit-zero")

    def test_runner_rejects_empty_success(self):
        with self.assertRaisesRegex(AssertionError, "zero calibration"):
            self.exercise("simple_test_runner", "accepts-empty")

    def test_runner_rejects_self_as_child(self):
        with tempfile.TemporaryDirectory() as directory:
            evidence = acceptance.Evidence(Path(directory) / "logs", 5)
            with self.assertRaisesRegex(AssertionError, "different compiler"):
                acceptance.simple_test_runner(Path(sys.executable), evidence, Path(sys.executable))

    def test_build_runner_checks_real_manifest_commands(self):
        self.assertEqual(self.exercise("simple_build_runner"), 3)

    def test_build_runner_rejects_invalid_manifest_acceptance(self):
        with self.assertRaisesRegex(AssertionError, "reject invalid manifest"):
            self.exercise("simple_build_runner", "accepts-invalid")

    def test_build_runner_rejects_help_only(self):
        with self.assertRaisesRegex(AssertionError, "environment digest"):
            self.exercise("simple_build_runner", "help-only")

    def test_source_wrapper_rejected_with_failure_evidence(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            wrapper = root / "wrapper"
            wrapper.write_text("#!/bin/sh\nexit 0\n")
            receipt = root / "result.sdn"
            self.assertEqual(acceptance.main(["--binary", str(wrapper), "--profile", "sj",
                                             "--evidence", str(receipt)]), 1)
            self.assertIn('status: "FAIL"', receipt.read_text())
            self.assertIn("not a source wrapper", receipt.read_text())

    def test_timeout_reaps_owned_descendant_process(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            marker = root / "orphan-marker"
            child = "import time; from pathlib import Path; time.sleep(1.5); Path(" + repr(str(marker)) + ").write_text('orphan')"
            parent = ("import subprocess,sys,time; subprocess.Popen([sys.executable,'-c',"
                      + repr(child) + "], creationflags=" + str(acceptance.CREATION_FLAGS)
                      + "); print('child launched',flush=True); time.sleep(10)")
            evidence = acceptance.Evidence(root / "logs", 0.8)
            with self.assertRaisesRegex(AssertionError, "exceeded its deadline"):
                evidence.run("timeout", [sys.executable, "-c", parent])
            self.assertIn("child launched", (root / "logs/timeout.stdout").read_text())
            time.sleep(1.6)
            self.assertFalse(marker.exists(), "owned child outlived its timed-out runner")
            self.assertIn("timed_out: true", (root / "logs/timeout.exit.sdn").read_text())

    def test_windows_job_object_terminates_on_timeout_and_falls_back_when_unassigned(self):
        class FakeJob:
            calls = []
            assign_result = True
            terminate_result = True

            def __init__(self):
                FakeJob.calls.append("init")

            def assign(self, process):
                FakeJob.calls.append(("assign", process.pid))
                return FakeJob.assign_result

            def terminate(self, exit_code=1):
                FakeJob.calls.append(("terminate", exit_code))
                return FakeJob.terminate_result

            def close(self):
                FakeJob.calls.append("close")

        class FakeProc:
            pid = 4321
            _handle = 99
            returncode = None

            def __init__(self):
                self.waits = 0
                self.killed = False

            def wait(self, timeout=None):
                self.waits += 1
                if self.waits == 1:
                    raise subprocess.TimeoutExpired(["fake"], timeout)
                return 1

            def poll(self):
                return None if not self.killed else 1

            def kill(self):
                self.killed = True

        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            ev1 = acceptance.Evidence(root / "logs1", 0.1)
            with patch.object(acceptance.os, "name", "nt"), \
                    patch.object(acceptance, "_WindowsKillOnCloseJob", FakeJob), \
                    patch.object(acceptance.subprocess, "Popen", return_value=FakeProc()), \
                    patch.object(acceptance.subprocess, "run") as mock_run:
                with self.assertRaisesRegex(AssertionError, "exceeded its deadline"):
                    ev1.run("nt-job", ["fake"])
                mock_run.assert_not_called()
            self.assertEqual(FakeJob.calls, ["init", ("assign", 4321), ("terminate", 1), "close"])

            FakeJob.calls = []
            FakeJob.assign_result = False
            ev2 = acceptance.Evidence(root / "logs2", 0.1)
            with tempfile.TemporaryDirectory() as sysroot:
                with patch.object(acceptance.os, "name", "nt"), \
                        patch.dict(acceptance.os.environ, {"SystemRoot": sysroot}), \
                        patch.object(acceptance, "_WindowsKillOnCloseJob", FakeJob), \
                        patch.object(acceptance.subprocess, "Popen", return_value=FakeProc()), \
                        patch.object(acceptance.subprocess, "run",
                                     return_value=subprocess.CompletedProcess([], 0)) as mock_run:
                    with self.assertRaisesRegex(AssertionError, "exceeded its deadline"):
                        ev2.run("nt-fallback", ["fake"])
                    mock_run.assert_called_once()
                    self.assertIn("taskkill.exe", mock_run.call_args.args[0][0])
            self.assertEqual(FakeJob.calls, ["init", ("assign", 4321), "close"])

            FakeJob.calls = []
            ev3 = acceptance.Evidence(root / "logs3", 0.1)
            with patch.object(acceptance.os, "name", "nt"), \
                    patch.object(acceptance, "_WindowsKillOnCloseJob", FakeJob), \
                    patch.object(acceptance.subprocess, "Popen", side_effect=OSError("missing")):
                with self.assertRaises(OSError):
                    ev3.run("nt-popen-error", ["missing"])
            self.assertEqual(FakeJob.calls, ["init", "close"])


class NativeSjStatusTests(unittest.TestCase):
    def test_cli_explicit_native_status_requirement(self):
        with tempfile.TemporaryDirectory() as directory:
            receipt = Path(directory) / "acceptance.sdn"
            binary = Path(sys.executable).resolve()
            dependency = Path(directory) / "verified-jj-dependency.sdn"
            with patch.object(acceptance, "sj") as handler:
                code = acceptance.main(["--profile", "sj", "--binary", str(binary),
                    "--evidence", str(receipt), "--require-native-sj-status",
                    "--jj-dependency-receipt", str(dependency)])
            self.assertEqual(code, 0)
            self.assertTrue(handler.call_args.args[2])
            self.assertEqual(handler.call_args.args[3], dependency)
            self.assertIn('native_sj_status: "REQUIRED"', receipt.read_text())

    def test_cli_rejects_native_status_flag_on_other_profile(self):
        with tempfile.TemporaryDirectory() as directory:
            receipt = Path(directory) / "acceptance.sdn"
            with patch.object(acceptance, "native_identity") as identity:
                code = acceptance.main(["--profile", "serial_mcp", "--binary", sys.executable,
                    "--evidence", str(receipt), "--require-native-sj-status"])
            self.assertEqual(code, 1)
            identity.assert_not_called()
            self.assertIn("applies only to the SJ profile", receipt.read_text())

    def exercise(self, mode="valid"):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            evidence = acceptance.Evidence(root / "logs", 5)
            binary = root / "sj-command-double"
            jj = root / "pinned" / "jj.exe"
            jj.parent.mkdir()
            jj.write_bytes(b"MZ-native-command-double-only")
            dependency = root / "jj-dependency.sdn"
            dependency.write_text("schema: phase4-jj-dependency-v1\nrelease: v0.32.0\nasset_id: 279973845\n"
                "archive_sha256: 40115098cbb2f1093d7040716fdda118969fa41c5be8dc5a4581a3644ee76ffa\n"
                + 'path: "' + jj.as_posix() + '"\n'
                + "binary_sha256: " + ("0" * 64 if mode == "wrong-binary-hash" else acceptance.digest(jj)) + "\n")
            shadow = root / "shadow-jj.exe"
            shadow.write_bytes(b"MZ-other-command-double-only")
            name = "nonce-file-" + mode + ".txt"
            expected = "Working copy changes:\nA " + name + "\n"
            calls = []

            def run(label, command, cwd, env):
                calls.append((label, list(map(str, command))))
                first_path = Path(env["PATH"].split(os.pathsep, 1)[0])
                self.assertTrue(first_path.samefile(jj.parent), f"PATH begins with {first_path}, expected {jj.parent}")
                if label == "jj-version":
                    if mode == "bare-release-prefix": return 0, "jj 0.32.0\n"
                    if mode == "different-release-commit": return 0, "jj 0.32.0-deadbeef\n"
                    return (0, "jj 0.32.1\n" if mode == "same-minor-wrong-release" else "jj 0.33.0\n" if mode == "off-pin" else "jj 0.32.0-44de571887f261a94f543d977a7ab3a9df918aba\n")
                if label == "jj-snapshot": return (1 if mode == "snapshot-failed" else 0, "")
                if label == "jj-status": return (0, "canned" if mode == "missing-nonce" else expected)
                if label == "sj-native-status":
                    if mode == "changed-binary": jj.write_bytes(b"MZ-replaced-during-command-double")
                    return (0, "canned" if mode == "canned-status" else expected)
                return 0, ""

            with patch.object(acceptance.shutil, "which", return_value=None if mode == "missing-jj" else str(shadow if mode == "shadowed-jj" else jj)) as lookup, \
                    patch.object(evidence, "run", side_effect=run):
                acceptance.sj_native_status(binary, evidence, root, {"PATH": "fixture-only"}, name,
                    None if mode == "missing-receipt" else dependency)
            lookup_first = Path(lookup.call_args.kwargs["path"].split(os.pathsep, 1)[0])
            self.assertTrue(lookup_first.samefile(jj.parent), f"PATH begins with {lookup_first}, expected {jj.parent}")
            self.assertEqual(calls[-1], ("sj-native-status", [str(binary), "status"]))
            return evidence.checks

    def test_native_status_matches_pinned_jj_nonce(self):
        self.assertEqual(self.exercise(), 4)

    def test_native_status_verified_receipt_binds_parent_first_lookup(self):
        self.assertEqual(self.exercise("receipt-bound"), 4)

    def test_native_status_rejects_unbound_dependency_receipt(self):
        for mode in ("missing-receipt", "wrong-binary-hash", "shadowed-jj"):
            with self.subTest(mode=mode), self.assertRaises(acceptance.PrerequisiteFailure):
                self.exercise(mode)

    def test_native_status_accepts_exact_observed_official_version(self):
        self.assertEqual(self.exercise("observed-official-version"), 4)

    def test_native_status_rejects_nonmatching_official_version_strings(self):
        for mode in ("bare-release-prefix", "different-release-commit", "same-minor-wrong-release"):
            with self.subTest(mode=mode), self.assertRaisesRegex(acceptance.PrerequisiteFailure, "official JJ 0.32.0 pin"):
                self.exercise(mode)

    def test_native_status_rehashes_actual_dependency_after_run(self):
        with self.assertRaisesRegex(AssertionError, "pinned JJ bytes changed"):
            self.exercise("changed-binary")

    def test_native_status_rejects_canned_output(self):
        with self.assertRaisesRegex(AssertionError, "differs from the actual isolated JJ"):
            self.exercise("canned-status")

    def test_native_status_requires_nonce_in_direct_status(self):
        with self.assertRaisesRegex(AssertionError, "nonce fixture"):
            self.exercise("missing-nonce")

    def test_native_status_requires_pinned_dependency(self):
        for mode in ("missing-jj", "off-pin", "snapshot-failed"):
            with self.subTest(mode=mode), self.assertRaises(acceptance.PrerequisiteFailure):
                self.exercise(mode)


class CanonicalInterpreterOwnerTests(unittest.TestCase):
    """Real shell owner plus a compiled native command double, not a product.

    One tiny C fixture is compiled with an already installed compiler. No tool
    download, Simple build, seed invocation, or product admission occurs here.
    """

    def test_shell_owner_rejects_false_native_success_and_crashes(self):
        git_bash = Path("C:/Program Files/Git/usr/bin/bash.exe")
        bash = str(git_bash) if git_bash.is_file() else shutil.which("bash")
        self.assertIsNotNone(bash)
        installed = sorted((Path.home() / ".simple/toolchains").glob("llvm-mingw-*/bin/clang.exe")) if os.name == "nt" else []
        configured_compiler = os.environ.get("CANONICAL_OWNER_CC")
        compiler = configured_compiler or (str(installed[-1]) if installed else shutil.which("clang"))
        if configured_compiler:
            self.assertTrue(Path(configured_compiler).is_file(), "configured native fixture compiler is missing")
        elif os.name == "nt" and not installed:
            self.skipTest("Windows native fixture requires CANONICAL_OWNER_CC or installed LLVM-MinGW")
        if not compiler:
            self.skipTest("native harness double requires an already installed clang; no download allowed")
        source_text = r'''#include <stdio.h>
#include <stdlib.h>
#include <string.h>
/* Harness command double only. A returned 139 models an abnormal status. */
int main(int argc, char **argv) {
  const char *mode = getenv("CANONICAL_OWNER_FIXTURE_MODE");
  const char *name;
  FILE *source;
  if (!mode || argc < 2) return 3;
  if (!strcmp(argv[1], "--help")) {
    if (!strcmp(mode, "empty-help")) return 0;
    puts("Simple Language v1.2.3-fixture\nUsage:\n  simple <file.spl>  Run source file");
    return 0;
  }
  if (!strcmp(argv[1], "--version")) {
    puts(!strcmp(mode, "wrong-version") ? "not-a-Simple-version" : "Simple v1.2.3-fixture");
    return 0;
  }
  if (!strcmp(argv[1], "--compile") || !strcmp(argv[1], "compile") ||
      !strcmp(argv[1], "build") || !strcmp(argv[1], "native-build")) return 2;
  name = strrchr(argv[1], '/');
  if (!name) name = strrchr(argv[1], '\\');
  name = name ? name + 1 : argv[1];
  if (!strcmp(name, "broken.spl")) {
    if (!strcmp(mode, "missing-parser-diagnostic")) return 1;
    fprintf(stderr, "Parse error in %s:\n  fixture syntax error\n", argv[1]);
    return !strcmp(mode, "parser-crash") ? 139 : 1;
  }
  if (strcmp(name, "program.spl")) return 3;
  source = fopen(argv[1], "rb");
  if (!source) return 4;
  fclose(source);
  puts(argc > 2 && !strcmp(mode, "forced-wrong-output") ? "wrong program output" : "canonical interpreter product");
  if (argc > 2 && !strcmp(mode, "forced-extra-output")) puts("unexpected extra line");
  fputs("simple_execution_mode_v1 requested=interpreter actual=interpreter fallback=false\n", stderr);
  return 0;
}
'''
        with tempfile.TemporaryDirectory(prefix="canonical-interpreter-native-double-") as directory:
            compile_root = Path(directory)
            source = compile_root / "fixture.c"
            source.write_text(source_text, encoding="utf-8", newline="\n")
            fixture = compile_root / ("fixture-command.exe" if os.name == "nt" else "fixture-command")
            compile_evidence = acceptance.Evidence(compile_root / "compile-logs", 120)
            code, output = compile_evidence.run("clang", [compiler, "-O0", source, "-o", fixture], cwd=compile_root)
            self.assertEqual(code, 0, output + (compile_evidence.directory / "clang.stderr").read_text())
            acceptance.native_identity(fixture)
            self.exercise_modes(bash, git_bash, fixture)

    def exercise_modes(self, bash, git_bash, fixture):
        all_modes = ("valid", "parser-crash", "missing-parser-diagnostic",
                     "forced-wrong-output", "forced-extra-output", "empty-help", "wrong-version")
        selected = os.environ.get("CANONICAL_OWNER_FIXTURE_MODES")
        modes = tuple(selected.split(",")) if selected is not None else all_modes
        self.assertTrue(modes and all(mode in all_modes for mode in modes), "unknown native fixture mode selection")
        trace = os.environ.get("CANONICAL_OWNER_FIXTURE_TRACE") == "1"
        retained_root = Path(os.environ.get("CANONICAL_OWNER_EVIDENCE_ROOT",
            str(acceptance.WORKSPACE / "build/runner-interpreter-review")))
        if selected is not None:
            print("DIAGNOSTIC native fixture subset only: " + ",".join(modes), file=sys.stderr)
        for mode in modes:
            with self.subTest(mode=mode), tempfile.TemporaryDirectory(
                    prefix="canonical-interpreter-owner-" + mode + "-") as directory:
                root = Path(directory)
                retained = root / "retained evidence"
                env = dict(os.environ, CANONICAL_OWNER_FIXTURE_MODE=mode)
                for key in ("BASH_ENV", "ENV", "SHELLOPTS", "BASHOPTS"):
                    env.pop(key, None)
                if git_bash.is_file():
                    env["PATH"] = str(git_bash.parent) + os.pathsep + str(git_bash.parents[2] / "bin")
                evidence = acceptance.Evidence(root / "harness-logs", 120)
                try:
                    code, output = evidence.run("canonical-owner", [bash, "--noprofile", "--norc", *(["-x"] if trace else []),
                        (acceptance.WORKSPACE / "scripts/bootstrap/tests/canonical-interpreter-product-test.shs").as_posix(),
                        fixture.as_posix(), retained.as_posix()], cwd=root, env=env)
                    if mode == "valid":
                        self.assertEqual(code, 0, output + (evidence.directory / "canonical-owner.stderr").read_text())
                        self.assertIn("PASS: canonical interpreter product", output)
                        self.assertTrue((retained / "conflict-3.stderr").is_file())
                        self.assertIn("Parse error in ", (retained / "error.stderr").read_text())
                    else:
                        self.assertNotEqual(code, 0, mode)
                        self.assertNotIn("PASS: canonical interpreter product", output)
                        # Confirm the intended boundary was reached; unrelated
                        # early rejection cannot satisfy these negative cases.
                        if mode in ("parser-crash", "missing-parser-diagnostic"):
                            self.assertTrue((retained / "conflict-3.stderr").is_file())
                            error = (retained / "error.stderr").read_text()
                            if mode == "parser-crash": self.assertIn("Parse error in ", error)
                            else: self.assertEqual(error, "")
                            self.assertFalse((retained / "help.stdout").exists())
                        elif mode in ("forced-wrong-output", "forced-extra-output"):
                            forced = (retained / "forced.stdout").read_text()
                            self.assertEqual(forced, "wrong program output\n" if mode == "forced-wrong-output"
                                             else "canonical interpreter product\nunexpected extra line\n")
                            self.assertFalse((retained / "conflict-0.stderr").exists())
                        elif mode == "empty-help":
                            self.assertEqual((retained / "help.stdout").read_text(), "")
                            self.assertIn("Parse error in ", (retained / "error.stderr").read_text())
                            self.assertFalse((retained / "version.stdout").exists())
                        elif mode == "wrong-version":
                            self.assertEqual((retained / "version.stdout").read_text(), "not-a-Simple-version\n")
                            self.assertIn("Simple Language v", (retained / "help.stdout").read_text())
                    self.assertTrue((retained / "stdout").is_file())
                    self.assertTrue((retained / "program.spl").is_file())
                    if trace:
                        retained_root.mkdir(parents=True, exist_ok=True)
                        diagnostic = Path(tempfile.mkdtemp(prefix="native-fixture-diagnostic-" + mode + "-", dir=retained_root))
                        shutil.copytree(root, diagnostic, dirs_exist_ok=True)
                        print("Retained diagnostic subset evidence: " + str(diagnostic), file=sys.stderr)
                except Exception:
                    retained_root.mkdir(parents=True, exist_ok=True)
                    failure = Path(tempfile.mkdtemp(prefix="native-fixture-failure-" + mode + "-", dir=retained_root))
                    shutil.copytree(root, failure, dirs_exist_ok=True)
                    print("Retained harness failure: " + str(failure), file=sys.stderr)
                    raise


class InterpreterCompanionTests(unittest.TestCase):
    """Checker contract tests using explicit mocks, never native admission."""

    def test_invokes_canonical_owner_with_retained_evidence(self):
        with tempfile.TemporaryDirectory() as directory:
            evidence = acceptance.Evidence(Path(directory) / "logs", 5)
            binary = Path(sys.executable).resolve()
            with patch.object(acceptance.shutil, "which", return_value="fixture-sh"), \
                    patch.object(evidence, "run", return_value=(0,
                        "PASS: canonical interpreter product mode, conflicts, errors and CLI surface\n")) as run:
                acceptance.simple_interpreter(binary, evidence)
            command = run.call_args.args[1]
            self.assertEqual(command[0], "fixture-sh")
            self.assertEqual(Path(command[1]), acceptance.WORKSPACE /
                             "scripts/bootstrap/tests/canonical-interpreter-product-test.shs")
            self.assertEqual(command[2], binary.as_posix())
            self.assertEqual(command[3], (evidence.directory / "canonical-product").as_posix())
            self.assertEqual(evidence.checks, 1)

    def test_interpreter_rejects_crash_even_with_pass_text(self):
        with tempfile.TemporaryDirectory() as directory:
            evidence = acceptance.Evidence(Path(directory) / "logs", 5)
            with patch.object(acceptance.shutil, "which", return_value="fixture-sh"), \
                    patch.object(evidence, "run", return_value=(139,
                        "PASS: canonical interpreter product mode, conflicts, errors and CLI surface\n")):
                with self.assertRaisesRegex(AssertionError, "canonical native product"):
                    acceptance.simple_interpreter(Path(sys.executable), evidence)
            self.assertEqual(evidence.checks, 0)

    def test_interpreter_rejects_empty_success(self):
        with tempfile.TemporaryDirectory() as directory:
            evidence = acceptance.Evidence(Path(directory) / "logs", 5)
            with patch.object(acceptance.shutil, "which", return_value="fixture-sh"), \
                    patch.object(evidence, "run", return_value=(0, "")):
                with self.assertRaisesRegex(AssertionError, "canonical native product"):
                    acceptance.simple_interpreter(Path(sys.executable), evidence)
            self.assertEqual(evidence.checks, 0)

    def test_interpreter_native_identity_failure_is_artifact_failure(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            source = root / "interpreter-wrapper"
            source.write_text("#!/bin/sh\nexit 0\n")
            receipt = root / "receipt.sdn"
            self.assertEqual(acceptance.main(["--binary", str(source),
                "--profile", "simple_interpreter", "--evidence", str(receipt)]), 1)
            self.assertIn('failure_kind: "artifact"', receipt.read_text())
            self.assertIn('status: "FAIL"', receipt.read_text())
            self.assertIn("checks: 0", receipt.read_text())

    def test_compiler_failure_prevents_any_runner_calibration(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            evidence = acceptance.Evidence(root / "logs", 5)
            compiler = root / "interpreter"
            with patch.object(acceptance, "native_identity", return_value=(compiler, "different-hash")), \
                    patch.object(acceptance.os.path, "samefile", return_value=False), \
                    patch.object(evidence, "run", return_value=(139, "")) as run:
                with self.assertRaises(acceptance.PrerequisiteFailure):
                    acceptance.simple_test_runner(Path(sys.executable), evidence, compiler)
            self.assertEqual(run.call_count, 1)
            self.assertEqual(evidence.runner_calibrations_started, 0)


class SerialAbsentDeviceAcceptanceTests(unittest.TestCase):
    """Absent ordinary paths only; no physical port or native artifact is opened."""
    def test_absent_path_failure_remains_live_and_records_new_request(self):
        self.assertEqual(AdditionalAcceptanceTests.exercise(self, "serial_mcp"), 7)
        requests = self.last_evidence.performance_observations["request_latencies"]
        self.assertEqual([item["id"] for item in requests], [1, 2, 3, 30, 4])

    def test_accepting_absent_device_is_rejected(self):
        with self.assertRaisesRegex(AssertionError, "did not reject a nonexistent device pathname"):
            AdditionalAcceptanceTests.exercise(self, "serial_mcp", "accepts-device")

    def test_wrong_device_diagnostic_is_rejected(self):
        with self.assertRaisesRegex(AssertionError, "did not reject a nonexistent device pathname"):
            AdditionalAcceptanceTests.exercise(self, "serial_mcp", "wrong-device")

    def test_creating_absent_fixture_is_rejected(self):
        with self.assertRaisesRegex(AssertionError, "created the absent device fixture"):
            AdditionalAcceptanceTests.exercise(self, "serial_mcp", "creates-device")


if __name__ == "__main__":
    unittest.main()
