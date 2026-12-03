"""Regression checks for the cold-app library-cache trace witness."""
import os
import sys
import subprocess
import tempfile
from pathlib import Path
import unittest
from unittest.mock import patch

from warm_library_companion import fresh_target_met, library_witness, timed_compile


class LibraryWitnessTest(unittest.TestCase):
    def test_unadmitted_executable_cannot_emit_passing_target(self):
        with tempfile.TemporaryDirectory() as scratch:
            receipt = Path(scratch) / "unadmitted.env"
            receipt.write_bytes(b"schema=unadmitted-seed\n")
            result = subprocess.run([sys.executable, str(Path(__file__).with_name("warm_library_companion.py")),
                                     "--compiler", sys.executable, "--target", "host", "--provenance", str(receipt)],
                                    capture_output=True, timeout=120)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn(b"failed Stage 3/4 provenance admission", result.stderr)
        self.assertNotIn(b"fresh_compile_link_target=PASS", result.stdout)

    def test_late_completed_process_fails_deadline(self):
        with patch("warm_library_companion.time.monotonic_ns", side_effect=[100, 500_000_101]):
            result, elapsed = timed_compile([sys.executable, "-c", "print('finished')"], Path.cwd(), os.environ, 5)
        self.assertEqual(result.returncode, 0)
        self.assertEqual(result.stdout.strip(), b"finished")
        self.assertFalse(fresh_target_met(elapsed))
        self.assertTrue(fresh_target_met(500_000_000))

    def test_requires_one_distinct_library_identity(self):
        key, payload = "a" * 64, "b" * 64
        hit = f"SHARED_PARSE_CAS\tHIT\tkey={key}\tpayload_sha256={payload}\tpath=src/greeting.spl"
        self.assertEqual(library_witness(hit + "\n" + hit, "HIT"), (key, payload))
        for invalid in (hit.replace("greeting", "main"), hit.replace("HIT", "STORE"),
                        hit + "\n" + hit.replace(key, "c" * 64), hit.replace(key, "zz")):
            with self.subTest(invalid=invalid), self.assertRaises(ValueError):
                library_witness(invalid, "HIT")


if __name__ == "__main__":
    unittest.main()
