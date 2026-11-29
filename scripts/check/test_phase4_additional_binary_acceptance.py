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
            result = {'tools': [{'name': name} for name in names]}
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
        self.assertEqual(self.exercise("serial_mcp"), 5)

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
            child = "import time; from pathlib import Path; time.sleep(1); Path(" + repr(str(marker)) + ").write_text('orphan')"
            parent = ("import subprocess,sys,time; subprocess.Popen([sys.executable,'-c',"
                      + repr(child) + "], creationflags=" + str(acceptance.CREATION_FLAGS)
                      + "); print('child launched',flush=True); time.sleep(10)")
            evidence = acceptance.Evidence(root / "logs", 0.4)
            with self.assertRaisesRegex(AssertionError, "exceeded its deadline"):
                evidence.run("timeout", [sys.executable, "-c", parent])
            time.sleep(1.2)
            self.assertFalse(marker.exists(), "owned child outlived its timed-out runner")
            self.assertIn("timed_out: true", (root / "logs/timeout.exit.sdn").read_text())


if __name__ == "__main__":
    unittest.main()
