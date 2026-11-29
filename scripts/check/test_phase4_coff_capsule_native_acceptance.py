#!/usr/bin/env python3
"""Checker-only guards; these tests do not execute/admit a product capsule.

Persists the exact seven rejection and two Windows cleanup assertions already
run during checker review. It imports the checker API, not a duplicate writer.
"""
from __future__ import annotations

import importlib.util
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest import mock


CHECKER_PATH = Path(__file__).resolve().with_name("phase4-coff-capsule-native-acceptance.py")
SPEC = importlib.util.spec_from_file_location("phase4_coff_capsule_acceptance_checker", CHECKER_PATH)
CHECKER = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(CHECKER)


class OwnedChild:
    """Mock child for cleanup control flow only; no product process is faked."""

    pid = 1234567

    def __init__(self):
        self.dead = False
        self.kills = 0
        self.waits = 0

    def poll(self):
        return -9 if self.dead else None

    def kill(self):
        self.kills += 1
        self.dead = True

    def wait(self, timeout):
        self.waits += 1
        self.dead = True
        return -9


class ControlledRejectionTests(unittest.TestCase):
    cause = "capsule unsupported symbol storage class"
    diagnostic = 'error: "fixture: ' + cause + '"\n'

    def setUp(self):
        build = CHECKER_PATH.parents[2] / "build"
        build.mkdir(exist_ok=True)
        self.build = build.resolve()
        self.root = Path(tempfile.mkdtemp(prefix="coff-checker-unit-", dir=build)).resolve()
        self.assertTrue(self.root.is_relative_to(self.build))
        self.stdout = self.root / "probe.stdout.txt"
        self.stderr = self.root / "probe.stderr.txt"
        self.output = self.root / "must-not-exist.obj"

    def tearDown(self):
        # Only these exact three test-owned files can be removed; no recursive
        # cleanup and no enumeration of unrelated workspace artifacts.
        self.assertTrue(self.root.is_relative_to(self.build))
        for path in (self.stdout, self.stderr, self.output):
            self.assertEqual(path.resolve().parent, self.root)
            path.unlink(missing_ok=True)
        self.root.rmdir()

    def check_rejection(self, *, code=1, stdout=None, stderr="", timed_out=False,
                        created=False, accepted=False):
        self.stdout.write_text(self.diagnostic if stdout is None else stdout)
        self.stderr.write_text(stderr)
        if created:
            self.output.write_bytes(b"not-a-product-object")
        record = dict(exit_code=code, stdout=str(self.stdout), stderr=str(self.stderr),
                      timed_out=timed_out)
        if accepted:
            CHECKER.controlled_rejection(record, self.output, self.cause)
        else:
            with self.assertRaises(CHECKER.CheckFailure):
                CHECKER.controlled_rejection(record, self.output, self.cause)

    def test_controlled_exit_one_with_writer_cause_is_accepted(self):
        self.check_rejection(accepted=True)

    def test_access_violation_exit_is_rejected(self):
        self.check_rejection(code=3221225477)

    def test_empty_loader_failure_is_rejected(self):
        self.check_rejection(stdout="", stderr="loader failure")

    def test_wrong_writer_cause_is_rejected(self):
        self.check_rejection(stdout="error: unrelated\n")

    def test_crash_diagnostic_is_rejected_even_with_exit_one(self):
        self.check_rejection(stderr="access violation")

    def test_timeout_is_rejected_even_with_writer_diagnostic(self):
        self.check_rejection(timed_out=True)

    def test_published_output_is_rejected(self):
        self.check_rejection(created=True)


class OwnedCleanupTests(unittest.TestCase):
    def check_tree_failure(self, failure):
        child = OwnedChild()
        record = {}
        # Exercise the Windows branch on every test host. The patched operation
        # cannot run taskkill or affect a real process.
        with mock.patch.object(CHECKER.os, "name", "nt"):
            with mock.patch.object(CHECKER.subprocess, "run", side_effect=failure):
                with self.assertRaises(CHECKER.CheckFailure):
                    CHECKER.stop_owned_child(child, record)
        self.assertEqual(child.kills, 1)
        self.assertEqual(child.waits, 1)
        self.assertTrue(record["cleanup_failed"])

    def test_taskkill_timeout_still_kills_and_waits_for_direct_child(self):
        self.check_tree_failure(subprocess.TimeoutExpired("taskkill", 10))

    def test_taskkill_oserror_still_kills_and_waits_for_direct_child(self):
        self.check_tree_failure(OSError("taskkill unavailable"))


if __name__ == "__main__":
    unittest.main()
