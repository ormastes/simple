#!/usr/bin/env python3
"""Check that partial host traces never produce a zero observation."""
import importlib.util
from pathlib import Path
import tempfile
import unittest


spec = importlib.util.spec_from_file_location(
    "observe_trace_build", Path(__file__).with_name("observe-trace-build.py")
)
observer = importlib.util.module_from_spec(spec)
spec.loader.exec_module(observer)

EXEC = 'execve("/usr/bin/sh", ["sh", "-c", "true"], 0x1234 /* 4 vars */) = 0\n'
END = "+++ exited with 0 +++\n"


class ObservationTests(unittest.TestCase):
    def summarize(self, parent, child=None):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "task.123").write_text(parent, encoding="utf-8")
            if child is not None:
                (root / "task.124").write_text(child, encoding="utf-8")
            return observer.capture_summary(root, 0, "/usr/bin/sh")

    def test_real_zero_requires_root_exec(self):
        self.assertEqual(self.summarize(EXEC + END), (0, 0))
        with self.assertRaisesRegex(ValueError, "missing initial root execution"):
            self.summarize(END)

    def test_missing_or_truncated_child(self):
        parent = EXEC + "vfork() = 124\n" + END
        with self.assertRaisesRegex(ValueError, "missing or duplicate descendant"):
            self.summarize(parent)
        with self.assertRaisesRegex(ValueError, "missing exit marker"):
            self.summarize(parent, EXEC)
        self.assertEqual(self.summarize(parent, END), (0, 0))

    def test_markdown_descriptor_and_gate_script(self):
        gate = 'execve("/usr/bin/sh", ["sh", "scripts/check/trace-enforce-gate.shs"], 0x1234) = 0\n'
        md = 'openat(AT_FDCWD, "note.md", O_RDONLY) = 3</tmp/note.md>\n'
        self.assertEqual(self.summarize(gate + md + END), (1, 1))
        with self.assertRaisesRegex(ValueError, "unresolved open descriptor"):
            self.summarize(gate + md.replace("</tmp/note.md>", "") + END)


if __name__ == "__main__":
    unittest.main()
