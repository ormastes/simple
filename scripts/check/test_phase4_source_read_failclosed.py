"""Source-boundary contracts only; these do not execute the Simple compiler."""
from pathlib import Path
import unittest

ROOT = Path(__file__).resolve().parents[2]
CORE = ROOT / "src/compiler/80.driver/driver_entry_closure_core.spl"


class SourceReadBoundaryTests(unittest.TestCase):
    def test_typed_io_preserves_empty_success_and_error_reason(self):
        source = CORE.read_text(encoding="utf-8")
        helper = source.split("pub fn driver_entry_source_read_v1(", 1)[1].split("pub fn ", 1)[0]
        self.assertIn("match file_read_result(path):", helper)
        self.assertIn("case Ok(content): Ok(content)", helper)
        self.assertIn("path='{path}': {reason}", helper)
        self.assertNotIn('?? ""', helper)

    def test_failed_read_aborts_before_preprocessing_or_cache_publication(self):
        source = CORE.read_text(encoding="utf-8")
        scan = source.split("pub fn _driver_cached_entry_source_scan(", 1)[1].split("\npub fn ", 1)[0]
        failure = scan.index("case Err(read_error): panic(read_error)")
        self.assertLess(failure, scan.index("_pp_preprocess_conditionals(content)"))
        self.assertLess(failure, scan.index("_g_entry_scan_content_by_path[key] = content"))
        self.assertNotIn("file_read_nullable(path)", scan)

    def test_empty_fixture_is_real_and_missing_fixture_is_absent(self):
        fixture = ROOT / "test/fixtures/compiler/entry_closure_empty_source.spl"
        self.assertTrue(fixture.is_file())
        self.assertEqual(fixture.read_bytes(), b"")
        self.assertFalse((fixture.parent / "entry_closure_source_must_not_exist.spl").exists())


if __name__ == "__main__":
    unittest.main()
