#!/usr/bin/env python3
"""Windows collector behavior with private temp fixtures and a mocked WER helper.

Never invokes the production capture helper or mutates Windows registry state.
"""
import ctypes
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

if os.name != "nt":
    raise SystemExit("Windows-only collector fixture")
root = Path(__file__).resolve().parents[3]
engine = shutil.which("pwsh") or shutil.which("powershell.exe")
assert engine, "Windows PowerShell required"
source = root / "scripts/check/phase-ladder-windows-crash-collect.ps1"
mock = """
param([string]$Mode, [string]$EvidenceDirectory)
$Mode | Set-Content -LiteralPath (Join-Path $EvidenceDirectory 'mock-invocation.txt')
'restored' | Set-Content -LiteralPath (Join-Path $EvidenceDirectory 'restoration.sdn')
exit 0
"""

def fixture(scope, label, quiescent=True, output_failure=False):
    base = scope / label
    base.mkdir()
    private = base / "runner" / "capture"
    private.mkdir(parents=True)
    worktemp = base / "temp"
    worktemp.mkdir()
    out = base / "out"
    if output_failure:
        out.write_text("file prevents directory creation")
    else:
        out.mkdir()
        if quiescent:
            (out / "windows-rung-rss.env").write_text("quiescent=1\n")
        else:
            (out / "windows-rung-rss.env").write_text("quiescent=0\n")
    env = dict(os.environ, RUNNER_TEMP=str(private.parent), TEMP=str(worktemp))
    return private, worktemp, out, env

def invoke(script, private, out, env):
    return subprocess.run([engine, "-NoProfile", "-ExecutionPolicy", "Bypass", "-File", str(script),
                           "-PrivateEvidence", str(private), "-OutputDirectory", str(out)],
                          env=env, capture_output=True, text=True, timeout=30)

def marker(path, size):
    return f"[native-build] FULL stderr ({size} bytes) saved to: {path}\n"

with tempfile.TemporaryDirectory(prefix="phase-ladder-crash-test-") as directory:
    scope = Path(directory).resolve()
    assert scope.is_relative_to(Path(tempfile.gettempdir()).resolve())
    script = scope / source.name
    shutil.copyfile(source, script)
    (scope / "windows-native-crash-capture.ps1").write_text(mock)

    private, temp, out, env = fixture(scope, "stale", quiescent=False)
    (out / "windows-crash-capture.sdn").write_text("stale marker")
    run = invoke(script, private, out, env)
    assert run.returncode == 0, run.stderr
    assert (private / "mock-invocation.txt").read_text().strip() == "restore"
    assert (out / "windows-crash-capture/restoration.sdn").exists()
    assert "quiescence_unavailable" in (out / "windows-crash-capture/worker-stderr.sdn").read_text()
    print("PASS stale marker/nonquiescent restore")

    private, temp, out, env = fixture(scope, "blocked-out", output_failure=True)
    run = invoke(script, private, out, env)
    assert run.returncode != 0, "expected output directory failure"
    assert (private / "mock-invocation.txt").read_text().strip() == "restore"
    print("PASS output failure cannot bypass restore")

    private, temp, out, env = fixture(scope, "exact")
    original = temp / "native-build-stderr-1-1.log"
    original.write_bytes(b"exact worker stderr\n")
    oversize = temp / "native-build-stderr-2-1.log"
    oversize.write_bytes(b"x" * 1048577)
    (out / "step.log").write_text(marker(original, original.stat().st_size) + marker(oversize, oversize.stat().st_size))
    run = invoke(script, private, out, env)
    assert run.returncode == 0, run.stderr
    assert (private / "mock-invocation.txt").read_text().strip() == "collect"
    evidence = out / "windows-crash-capture"
    assert (evidence / "worker-stderr-1.log").read_bytes() == original.read_bytes()
    assert not (evidence / "worker-stderr-2.log").exists()
    assert "unavailable" in (evidence / "worker-stderr.sdn").read_text()
    print("PASS exact stderr and oversize rejection")

    private, temp, out, env = fixture(scope, "short-alias")
    original = temp / "native-build-stderr-6-1.log"
    original.write_bytes(b"verified short-form parent")
    buffer = ctypes.create_unicode_buffer(32768)
    length = ctypes.windll.kernel32.GetShortPathNameW(str(temp), buffer, len(buffer))
    if 0 < length < len(buffer) and buffer.value.lower() != str(temp).lower():
        (out / "step.log").write_text(marker(Path(buffer.value) / original.name, original.stat().st_size))
        run = invoke(script, private, out, env)
        assert run.returncode == 0, run.stderr
        retained = out / "windows-crash-capture/worker-stderr-1.log"
        assert retained.is_file(), (run.stderr, (out / "windows-crash-capture/worker-stderr.sdn").read_text(), buffer.value, str(temp))
        assert retained.read_bytes() == original.read_bytes()
        print("PASS OS-verified short-form TEMP parent")
    else:
        print("SKIP distinct short-form TEMP parent not enabled on this volume")

    private, temp, out, env = fixture(scope, "malicious")
    original = temp / "native-build-stderr-3-1.log"
    original.write_bytes(b"secret not admitted")
    (out / "step.log").write_text(
        marker(r"\\?\C:\Temp\native-build-stderr-3-1.log", original.stat().st_size) +
        marker(r"\\not-a-real-host\share\native-build-stderr-3-1.log", original.stat().st_size))
    run = invoke(script, private, out, env)
    assert run.returncode == 0, run.stderr
    evidence = out / "windows-crash-capture"
    assert not list(evidence.glob("worker-stderr-*.log"))
    assert (evidence / "worker-stderr.sdn").read_text().count("original_path_or_length_not_verified") == 2
    print("PASS device and UNC rejection without file access")

    private, temp, out, env = fixture(scope, "traversal")
    original = temp / "native-build-stderr-4-1.log"
    original.write_bytes(b"not admitted via traversal")
    (out / "step.log").write_text(marker(str(temp) + r"\..\temp\native-build-stderr-4-1.log", original.stat().st_size))
    run = invoke(script, private, out, env)
    assert run.returncode == 0, run.stderr
    assert not list((out / "windows-crash-capture").glob("worker-stderr-*.log"))
    print("PASS traversal spelling rejection")

    private, temp, out, env = fixture(scope, "reparse")
    target = scope / "outside-summary.txt"
    target.write_text("not an admitted summary")
    link = private / "setup.sdn"
    try:
        link.symlink_to(target)
        stderr_link = temp / "native-build-stderr-5-1.log"
        stderr_link.symlink_to(target)
    except OSError as error:
        print(f"SKIP reparse fixture unavailable: {error}")
    else:
        (out / "step.log").write_text(marker(stderr_link, target.stat().st_size))
        run = invoke(script, private, out, env)
        assert run.returncode == 0, run.stderr
        evidence = out / "windows-crash-capture"
        assert not (evidence / "setup.sdn").exists()
        assert not list(evidence.glob("worker-stderr-*.log"))
        print("PASS reparse summary and stderr sources rejected")
print("PASS Windows collector fixture; mocked restoration only, no WER activation")
