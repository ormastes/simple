"""Regression checks for the cold-app library-cache trace witness."""
import os
import sys
from pathlib import Path
import unittest
from unittest.mock import patch

from warm_library_companion import fresh_target_met, library_witness, timed_compile


class LibraryWitnessTest(unittest.TestCase):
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
