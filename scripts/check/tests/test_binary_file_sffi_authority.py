"""Check binary write delegation against temporary Simple source trees."""
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest


class BinaryWriteAuthority(unittest.TestCase):
    def test_only_live_forwarding_qualifies(self):
        repo = Path(__file__).resolve().parents[3]
        with tempfile.TemporaryDirectory() as tmp:
            guard = Path(tmp) / "scripts/audit/binary-file-sffi-authority.shs"
            guard.parent.mkdir(parents=True)
            shutil.copyfile(repo / guard.relative_to(tmp), guard)
            module = Path(tmp) / "src/app/io/binary_file_ops.spl"
            module.parent.mkdir(parents=True)
            for body, expected in [
                ("file_write_bytes(path, data)", 0),
                ("# file_write_bytes(path, data)\n    true", 1),
                ('"file_write_bytes(path, data)"', 1),
                ("rt_file_write_bytes(path, data)", 1),
                ("file_write_bytes(path, [])", 1),
            ]:
                with self.subTest(body=body):
                    module.write_text(
                        "use std.io_runtime.{file_write_bytes}\n"
                        "pub fn binary_file_write(path: text, data: [u8]) -> bool:\n"
                        f"    {body}\n\nexport binary_file_write\n"
                    )
                    result = subprocess.run(["sh", guard], capture_output=True)
                    self.assertEqual(result.returncode, expected, result.stderr)


if __name__ == "__main__":
    unittest.main()
