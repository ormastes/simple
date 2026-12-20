"""Exercise admission using git identity and real checksummed on-disk envelopes."""
import hashlib
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory


def main():
    helper = Path(__file__).resolve().parents[1] / "p3b-windows-cache.py"
    with TemporaryDirectory() as temp:
        root = Path(temp)
        src = root / "source"
        src.mkdir()
        subprocess.run(["git", "init", "-q", src], check=True)
        subprocess.run(["git", "-C", src, "-c", "user.name=Fixture", "-c",
                        "user.email=fixture@example.invalid", "commit", "-qm", "fixture",
                        "--allow-empty"], check=True)
        producer = "1" * 64
        settings = [str(src), producer, "x86_64-pc-windows-msvc",
                    "llvm", "dynlib", "shard", "msvc", str(root / "simple.exe")]

        def invoke(dest, old, arguments, expected):
            proc = subprocess.run([sys.executable, helper, root / dest, old, *arguments],
                                  capture_output=True, text=True)
            if (proc.returncode == 0) != expected:
                raise AssertionError((dest, proc.stdout, proc.stderr))
            return proc.stdout + proc.stderr

        cache = root / "fresh"
        invoke("fresh", "", settings, True)
        assert "admitted 0" in invoke("empty", cache, settings, True)
        hir = cache / "hir"
        hir.mkdir()
        name = "2" * 64 + ".parser-v4.hir"
        body = b"fixture\n"
        envelope = (b"spl-hircache-v4-parser frontend-exe=" + producer.encode() + b";\nC "
                    + hashlib.sha256(body).hexdigest().encode() + b"\n" + body)
        (hir / name).write_bytes(envelope)
        (hir / "worker.tmp").write_bytes(b"unfinished")
        assert "admitted 1" in invoke("continued", cache, settings, True)
        imported = root / "continued" / "hir"
        assert [p.name for p in imported.iterdir()] == [name]
        assert (imported / name).read_bytes() == envelope
        for index in (1, 2, 3, 4, 5, 6):
            changed = settings.copy()
            changed[index] += "-changed"
            assert "mismatch" in invoke("wrong" + str(index), cache, changed, False)
        child = cache / "nested" / "build"
        result = invoke(child / "phase3-b" / "cache", cache, [*settings, str(child)], False)
        assert "outside previous cache" in result
        assert not (cache / "nested").exists()
        (hir / name).write_bytes(envelope[:-1])
        output = invoke("corrupt", cache, settings, True)
        assert "admitted 0" in output and "skipped 1" in output
        assert not (root / "corrupt" / "hir" / name).exists()
    print("Windows P3b cache admission controls passed")


if __name__ == "__main__":
    main()
