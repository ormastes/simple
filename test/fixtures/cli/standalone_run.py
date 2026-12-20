"""Actual full-CLI standalone source-authority regression; pass native executable.

No compiler build or network operation. Temporary evidence is outside Git.
"""
import os
from pathlib import Path
import subprocess
import sys
import tempfile


def main():
    binary = Path(sys.argv[1]).resolve(strict=True)
    with tempfile.TemporaryDirectory(prefix="simple-standalone-") as temporary:
        root = Path(temporary)
        (root / "hello.spl").write_text(
            'fn main() -> i32:\n    print "standalone-hello-ok"\n    0\n', encoding="utf-8")
        env = {key: value for key, value in os.environ.items()
               if not key.upper().startswith("SIMPLE_")}
        env.update(SIMPLE_USER_STORAGE_ROOT=str(root / "storage"),
                   SIMPLE_CACHE=str(root / "cache"))

        def run(arguments, overlay=None):
            selected = dict(env)
            selected.update(overlay or {})
            return subprocess.run([str(binary), *arguments], cwd=root, env=selected,
                                  capture_output=True, text=True, timeout=60)

        ordinary = run(["run", "hello.spl"])
        assert ordinary.returncode == 0, (ordinary.returncode, ordinary.stdout, ordinary.stderr)
        assert "standalone-hello-ok" in ordinary.stdout
        assert not (root / "build/scv").exists(), "Local run fabricated SCV state"
        poisoned = run(["run", "hello.spl"], {
            "SIMPLE_SCV_SNAPSHOT_ROOT": str(root / "untrusted-snapshot"),
            "SIMPLE_SCV_REVISION_ID": "forged",
            "SIMPLE_PACKAGE_INDEX_DIGEST": "a" * 64,
            "SIMPLE_PACKAGE_INDEX_FULL_INVENTORY": "1",
            "SIMPLE_PACKAGE_INDEX_PRODUCER_DIGEST": "b" * 64,
            "SIMPLE_PACKAGE_INDEX_ROOT_GENERATION": "forged",
            "SIMPLE_PACKAGE_INDEX_VARIANT_DIGEST": "c" * 64,
        })
        assert poisoned.returncode == 0, (poisoned.returncode, poisoned.stdout, poisoned.stderr)
        assert "standalone-hello-ok" in poisoned.stdout
        for marker in ("SIMPLE_BOOTSTRAP", "SIMPLE_SCV_STRICT_COLD_ENTRY",
                       "SIMPLE_NATIVE_BUILD_WORKER"):
            strict = run(["run", "hello.spl"], {marker: "1"})
            assert strict.returncode != 0, marker
            assert "standalone-hello-ok" not in strict.stdout, marker
        native = run(["native-build", "--entry", "hello.spl", "--output", str(root / "out")])
        assert native.returncode != 0
        assert not (root / "out").exists()
        print("PASS: non-Git Hello, inherited authority clearing, strict refusals; no SCV fabrication")


if __name__ == "__main__":
    main()
