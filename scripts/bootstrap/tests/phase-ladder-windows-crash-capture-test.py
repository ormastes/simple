#!/usr/bin/env python3
"""Static contract for opt-in Windows phase-ladder crash evidence (not build evidence)."""
from pathlib import Path

root = Path(__file__).resolve().parents[3]
workflow = (root / ".github/workflows/phase-ladder.yml").read_text()
rung = (root / ".github/workflows/phase-ladder-rung.yml").read_text()
hook = (root / "scripts/bootstrap/build-next-phase-ci.shs").read_text()
capture = (root / "scripts/check/windows-native-crash-capture.ps1").read_text()
collect = (root / "scripts/check/phase-ladder-windows-crash-collect.ps1").read_text()

assert "windows_crash_capture:" in workflow and "windows_crash_capture:" in rung
for text in (workflow, rung):
    config = text.split("windows_crash_capture:", 1)[1].split("commit:", 1)[0]
    assert "type: boolean" in config and "default: false" in config
assert workflow.count("windows_crash_capture: \"${{ inputs.windows_crash_capture == true }}\"") == 8
assert hook.index("compiler=${picked% *}") < hook.index("-Mode setup -EvidenceDirectory")
assert '-Producer "$crash_producer"' in hook
assert 'crash_producer=$(cygpath -w "$compiler")' in hook
assert 'crash_setup_rc=$?' in hook and 'setup-exit.sdn' in hook
assert 'pinned-source-lacks-compatible-crash-hook' in rung
assert rung.index('exit "$rc"') < rung.index("Collect opt-in Windows producer crash diagnostics")
assert rung.index("Collect opt-in Windows producer crash diagnostics") < rung.index("Retain diagnostic logs")
collect_step = rung.split("Collect opt-in Windows producer crash diagnostics", 1)[1].split("Project complete", 1)[0]
assert "continue-on-error: true" in collect_step
assert "if (Test-Path -LiteralPath \"$out/windows-crash-capture.sdn\")" not in collect_step
assert collect_step.index("if (!(Test-Path") < collect_step.index("New-Item -ItemType Directory")
assert "-PrivateEvidence $private -OutputDirectory $out" in collect_step
assert "ValidateSet('setup','collect','restore')" in capture
restore = capture.split("if ($Mode -eq 'restore')", 1)[1].split("$failures = @()", 1)[0]
assert "Restore-Wer $private" in restore and "NOT_COLLECTED" in restore
assert "Get-ChildItem" not in restore
assert "quiescent=1" in collect and "else { 'restore' }" in collect
assert "setup-exit.sdn" in collect and "private-root.txt" in collect
assert "1048576" in collect and "original_path_or_length_not_verified" in collect
assert "Get-Item -LiteralPath $logged" not in collect
assert "Test-Path -LiteralPath $logged" not in collect
assert "GetShortPathNameW(sys.argv[1]" in collect and "$trustedParents -contains $parent" in collect
assert "Test-LocalUnredirectedPath $candidate" in collect and "Test-LocalUnredirectedPath $source" in collect
assert "cache_save_safe" not in collect and "GITHUB_OUTPUT" not in collect
print("PASS: opt-in Windows crash-capture static contract (no build/replay)")
