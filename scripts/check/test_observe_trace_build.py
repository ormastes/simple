#!/usr/bin/env python3
"""Check that partial host traces never produce a zero observation."""
import importlib.util
import os
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch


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

    def test_source_probes_use_measured_worktree_with_adjacent_git_context(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            measured = root / "measured"
            adjacent = root / "adjacent"
            measured.mkdir()
            git_env = {name: value for name, value in os.environ.items() if not name.upper().startswith("GIT_")}

            def git(checkout, *args, env=git_env):
                return subprocess.run(
                    ["git", "-c", "user.name=Observer Fixture", "-c", "user.email=fixture@example.invalid",
                     "-c", "commit.gpgsign=false", *args],
                    cwd=checkout, env=env, check=True, capture_output=True, text=True,
                ).stdout.strip()

            git(measured, "init", "-q")
            source = measured / "source.spl"
            source.write_text("old\n", encoding="utf-8")
            git(measured, "add", "--", source.name)
            git(measured, "commit", "-qm", "old")
            adjacent_sha = git(measured, "rev-parse", "HEAD")
            git(measured, "worktree", "add", "--detach", str(adjacent), adjacent_sha)
            source.write_text("measured\n", encoding="utf-8")
            git(measured, "add", "--", source.name)
            git(measured, "commit", "-qm", "measured")
            measured_sha = git(measured, "rev-parse", "HEAD")
            adjacent_git_dir = Path(git(adjacent, "rev-parse", "--absolute-git-dir"))
            inherited = {
                "GIT_DIR": str(adjacent_git_dir),
                "GIT_WORK_TREE": str(adjacent),
                "GIT_INDEX_FILE": str(adjacent_git_dir / "index"),
            }

            with patch.dict(os.environ, inherited):
                self.assertEqual(git(measured, "rev-parse", "HEAD", env=os.environ), adjacent_sha)
                observer.verify_source(measured_sha, measured)
                with self.assertRaisesRegex(ValueError, "Git HEAD differs"):
                    observer.verify_source(adjacent_sha, measured)
                source.write_text("changed during observation\n", encoding="utf-8")
                self.assertEqual(git(measured, "status", "--porcelain", env=os.environ), "")
                with self.assertRaisesRegex(ValueError, "tracked source checkout is dirty"):
                    observer.verify_source(measured_sha, measured)
                self.assertEqual(os.environ["GIT_INDEX_FILE"], inherited["GIT_INDEX_FILE"])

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

    def test_quoted_return_pattern_cannot_spoof_outcome(self):
        gate = 'execve("/usr/bin/sh", ["sh", "scripts/check/trace-enforce-gate.shs", "foo) = -1 bar"], 0x1234) = 0\n'
        md = 'openat(AT_FDCWD, "/tmp/a) = -1 b.md", O_RDONLY) = 3</tmp/a) = -1 b.md>\n'
        failed = (
            'execve("/usr/bin/sh", ["sh", "scripts/check/trace-enforce-gate.shs", "x) = 0 "], 0x1234)'
            " = -1 ENOENT (No such file or directory)\n"
        )
        self.assertEqual(self.summarize(gate + md + failed + END), (1, 1))

    def test_open_flags_o_path_and_variants(self):
        o_path_rdonly = 'openat(AT_FDCWD, "note.md", O_RDONLY|O_CLOEXEC|O_PATH) = 3</tmp/note.md>\n'
        o_path_only = 'openat(AT_FDCWD, "note.md", O_PATH|O_CLOEXEC) = 3</tmp/note.md>\n'
        wronly = 'openat(AT_FDCWD, "note.md", O_WRONLY|O_CREAT, 0644) = 3</tmp/note.md>\n'
        openat2_rd = 'openat2(AT_FDCWD, "a.md", {flags=O_RDONLY|O_CLOEXEC, resolve=0}, 24) = 4</tmp/a.md>\n'
        openat2_path = 'openat2(AT_FDCWD, "b.md", {flags=O_RDONLY|O_PATH, resolve=0}, 24) = 5</tmp/b.md>\n'
        deleted = 'openat(3</tmp,dir>, "c.md", O_RDONLY) = 6</tmp,dir/c.md (deleted)>\n'
        self.assertEqual(
            self.summarize(EXEC + o_path_rdonly + o_path_only + wronly + openat2_rd + openat2_path + deleted + END),
            (0, 2),
        )

    def test_unfinished_resumed_and_signal(self):
        body = (
            EXEC
            + 'openat(AT_FDCWD, "note.md", O_RDONLY <unfinished ...>\n'
            + "--- SIGCHLD {si_signo=SIGCHLD} ---\n"
            + "<... openat resumed>) = 3</tmp/note.md>\n"
            + END
        )
        self.assertEqual(self.summarize(body), (0, 1))


if __name__ == "__main__":
    unittest.main()
