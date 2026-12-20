"""Portable input-contract regressions for checker tooling."""
import importlib.util
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[3]


def load_module(name, path):
    spec = importlib.util.spec_from_file_location(name, ROOT / path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


class CheckerInputParsingTest(unittest.TestCase):
    def test_proc_command_names_preserve_descendant_accounting(self):
        bench = load_module("checker_performance", "scripts/bench/checker-performance.py")
        with tempfile.TemporaryDirectory() as directory:
            proc = Path(directory)
            for pid, ppid, comm, rss in ((41, 1, "root", 100), (42, 41, "build worker", 250),
                                         (43, 42, "worker (child)", 75)):
                entry = proc / str(pid)
                entry.mkdir()
                (entry / "stat").write_text(f"{pid} ({comm}) S {ppid} 0 0 0\n", encoding="utf-8")
                (entry / "status").write_text(f"VmRSS: {rss} kB\n", encoding="utf-8")
            with patch.object(bench, "Path", side_effect=lambda name: proc if name == "/proc" else Path(name)):
                self.assertEqual(bench.proc_snapshot([41]), (3, 0, 425))

    def test_discovery_requires_positive_explicit_limit(self):
        checker = load_module("compiled_check_tree", "scripts/check/compiled-check-tree.py")
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            for name in ("a.spl", "b.spl", "c.spl"):
                (root / name).write_text("fn main(): pass\n", encoding="utf-8")
            self.assertEqual(len(checker.discover([str(root)], None)), 3)
            self.assertEqual(len(checker.discover([str(root)], 2)), 2)
            for invalid in (0, -1):
                with self.subTest(limit=invalid):
                    with self.assertRaisesRegex(ValueError, "max-files.*positive"):
                        checker.discover([str(root)], invalid)


if __name__ == "__main__":
    unittest.main()
