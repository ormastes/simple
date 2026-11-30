import hashlib
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

HELPER = Path(__file__).with_name("phase4-stderr-retention.py")
PAYLOAD = b"native child stderr\n"
SPILL = "native-build-stderr-42-1.log"


class SpillRetentionTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory(prefix="phase4-stderr-retention-")
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name).resolve()
        self.source = self.root / "attempt one"
        self.source.mkdir()
        self.log = self.root / "tool.build.log"
        self.output = self.root / "evidence" / self.source.name

    def report(self, path, size=len(PAYLOAD)):
        return f"[native-build] FULL stderr ({size} bytes) saved to: {path}\n"

    def collect(self, reports):
        self.log.write_text(reports, encoding="utf-8")
        return subprocess.run(
            [sys.executable, str(HELPER), str(self.source), str(self.log), str(self.output), "1"],
            capture_output=True, text=True, timeout=10,
        )

    def successful_receipt(self, reports):
        result = self.collect(reports)
        self.assertEqual(result.returncode, 0, result.stderr)
        return (self.output / "retention.sdn").read_text(encoding="utf-8")

    def test_reported_spill_bytes_hash_and_duplicate_record(self):
        path = self.source / SPILL
        path.write_bytes(PAYLOAD)
        unreported = self.source / "native-build-stderr-42-2.log"
        unreported.write_bytes(b"unreported")
        reports = self.report(path.as_posix()) + self.report(path)
        receipt = self.successful_receipt(reports)
        self.assertEqual((self.output / SPILL).read_bytes(), PAYLOAD)
        self.assertIn(f"sha256: {hashlib.sha256(PAYLOAD).hexdigest()}", receipt)
        self.assertIn("reported_records: 2", receipt)
        self.assertIn("retained_files: 1", receipt)
        self.assertIn("complete: true", receipt)
        self.assertFalse((self.output / unreported.name).exists())
        self.assertEqual(path.read_bytes(), PAYLOAD)

    def test_missing_malformed_relative_and_outside_reports(self):
        outside = self.root / SPILL
        outside.write_bytes(PAYLOAD)
        invalid = self.source / "native-build-stderr-missing-pid.log"
        invalid.write_bytes(PAYLOAD)
        receipt = self.successful_receipt(
            self.report(self.source / SPILL)
            + self.report(invalid)
            + self.report(SPILL)
            + self.report(outside)
            + "[native-build] FULL stderr (bad report)\n"
        )
        self.assertIn("rejected_missing: 1", receipt)
        self.assertIn("rejected_malformed_path: 1", receipt)
        self.assertIn("rejected_malformed_report: 1", receipt)
        self.assertIn("rejected_outside_attempt: 2", receipt)
        self.assertIn("retained_files: 0", receipt)
        self.assertIn("complete: false", receipt)

    def test_dangling_and_outside_symlinks_do_not_hide_valid_spill(self):
        outside = self.root / SPILL
        outside.write_bytes(PAYLOAD)
        dangling = self.source / "native-build-stderr-1-1.log"
        escaped = self.source / "native-build-stderr-1-2.log"
        try:
            dangling.symlink_to(self.root / "missing")
            escaped.symlink_to(outside)
        except OSError as error:
            if getattr(error, "winerror", None) == 1314:
                self.skipTest("Windows host does not grant file symlink creation")
            raise
        path = self.source / SPILL
        path.write_bytes(PAYLOAD)
        receipt = self.successful_receipt(self.report(dangling) + self.report(escaped) + self.report(path))
        self.assertIn("rejected_not_regular: 2", receipt)
        self.assertIn("retained_files: 1", receipt)
        self.assertIn("complete: false", receipt)
        self.assertEqual((self.output / SPILL).read_bytes(), PAYLOAD)
        self.assertFalse((self.output / escaped.name).exists())

    def test_attempt_directory_below_a_link_is_rejected(self):
        alias = self.root / "alias"
        try:
            alias.symlink_to(self.root, target_is_directory=True)
        except OSError as error:
            if getattr(error, "winerror", None) == 1314:
                self.skipTest("Windows host does not grant directory symlink creation")
            raise
        self.source = alias / self.source.name
        path = self.source / SPILL
        path.write_bytes(PAYLOAD)
        result = self.collect(self.report(path))
        self.assertNotEqual(result.returncode, 0)
        self.assertFalse(self.output.exists())
        self.assertEqual(path.read_bytes(), PAYLOAD)

    def test_hardlink_and_size_mismatch_are_rejected(self):
        outside = self.root / "outside.log"
        outside.write_bytes(PAYLOAD)
        path = self.source / SPILL
        os.link(outside, path)
        mismatch = self.source / "native-build-stderr-43-1.log"
        mismatch.write_bytes(b"short")
        receipt = self.successful_receipt(self.report(path) + self.report(mismatch))
        self.assertIn("rejected_not_regular: 1", receipt)
        self.assertIn("rejected_size_mismatch: 1", receipt)
        self.assertIn("complete: false", receipt)
        self.assertEqual(outside.read_bytes(), PAYLOAD)

    def test_refuses_existing_evidence_and_keeps_attempts_distinct(self):
        path = self.source / SPILL
        path.write_bytes(PAYLOAD)
        reports = self.report(path)
        self.successful_receipt(reports)
        previous_output = self.output
        prior = (previous_output / "retention.sdn").read_bytes()
        result = self.collect(reports)
        self.assertNotEqual(result.returncode, 0)
        self.assertEqual((previous_output / SPILL).read_bytes(), PAYLOAD)
        self.assertEqual((previous_output / "retention.sdn").read_bytes(), prior)

        self.source = self.root / "attempt two"
        self.source.mkdir()
        self.output = previous_output.parent / self.source.name
        receipt = self.successful_receipt(reports)
        self.assertIn("rejected_outside_attempt: 1", receipt)
        self.assertIn("complete: false", receipt)
        self.assertFalse((self.output / SPILL).exists())
        self.assertEqual((previous_output / "retention.sdn").read_bytes(), prior)

    def test_unreported_truncation_and_failed_spill_are_incomplete(self):
        receipt = self.successful_receipt(
            "[native-build] WARNING: could not save full stderr to unknown\n"
            "[native-build] TRUNCATED: 100 of 1000 bytes\n"
            "[native-build] TRUNCATED: 100 of 1000 bytes\n"
        )
        self.assertIn("rejected_spill_write_failed: 1", receipt)
        self.assertIn("rejected_unreported_truncation: 1", receipt)
        self.assertIn("complete: false", receipt)

    def test_attempt_with_no_spill_or_truncation_is_complete(self):
        receipt = self.successful_receipt("ordinary diagnostic output\n")
        self.assertIn("reported_records: 0", receipt)
        self.assertIn("retained_files: 0", receipt)
        self.assertIn("complete: true", receipt)
