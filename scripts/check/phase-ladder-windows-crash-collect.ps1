param(
    [Parameter(Mandatory)][string]$PrivateEvidence,
    [Parameter(Mandatory)][string]$OutputDirectory
)
$ErrorActionPreference = 'Stop'
# Only follow a trusted local drive path one component at a time. Reject
# reparse points before traversing them, including a reparse-point parent.
function Test-LocalUnredirectedPath([string]$Path) {
    if ($Path -notmatch '^[A-Za-z]:\\' -or $Path.Substring(2).Contains(':')) { return $false }
    $full = [IO.Path]::GetFullPath($Path)
    $root = [IO.Path]::GetPathRoot($full)
    if ([IO.DriveInfo]::new($root).DriveType -ne [IO.DriveType]::Fixed) { return $false }
    $current = $root
    foreach ($segment in $full.Substring($root.Length).Split('\', [StringSplitOptions]::RemoveEmptyEntries)) {
        $current = Join-Path $current $segment
        $entry = Get-Item -LiteralPath $current -Force -ErrorAction SilentlyContinue
        if (!$entry -or ($entry.Attributes -band [IO.FileAttributes]::ReparsePoint)) { return $false }
    }
    return $true
}
# Resolve a short alias from the trusted TEMP directory, never from log text.
function Get-TrustedTempParents([string]$Temp) {
    if (!(Test-LocalUnredirectedPath $Temp)) { return @() }
    $full = [IO.Path]::GetFullPath($Temp).TrimEnd('\')
    $parents = @($full)
    $short = & python -I -c 'import ctypes,sys; b=ctypes.create_unicode_buffer(32768); n=ctypes.windll.kernel32.GetShortPathNameW(sys.argv[1],b,len(b)); print(b.value if 0<n<len(b) else str())' $full
    if ($LASTEXITCODE -eq 0 -and $short -and $short -match '^[A-Za-z]:\\') {
        $parents += $short.TrimEnd('\')
    }
    return $parents
}
$private = [IO.Path]::GetFullPath($PrivateEvidence)
$runnerRoot = [IO.Path]::GetFullPath($env:RUNNER_TEMP).TrimEnd('\') + '\'
if (!$private.StartsWith($runnerRoot, [StringComparison]::OrdinalIgnoreCase)) {
    throw 'Crash evidence escaped runner-private root'
}
$out = Join-Path $OutputDirectory 'windows-crash-capture'
$receipt = Join-Path $OutputDirectory 'windows-rung-rss.env'
$quiescent = $false
try {
    $quiescent = (Test-Path -LiteralPath $receipt -PathType Leaf) -and
        ((Get-Content -LiteralPath $receipt) -contains 'quiescent=1')
} catch {
    # An unreadable receipt never prevents registry restoration.
    $quiescent = $false
}
$mode = if ($quiescent) { 'collect' } else { 'restore' }
$exitCode = 0
$hookObserved = $false
try {
    if (Test-LocalUnredirectedPath $private) {
        $hookObserved = $true
        # Separate PowerShell process: the capture helper owns its exit code
        # and WER finally/restore; the rung's already recorded verdict is untouched.
        & (Get-Process -Id $PID).Path -NoProfile -File (Join-Path $PSScriptRoot 'windows-native-crash-capture.ps1') -Mode $mode -EvidenceDirectory $private
        $exitCode = $LASTEXITCODE
    }
} finally {
    # Restoration is attempted before writing workspace evidence: even a full
    # or unavailable output volume cannot bypass the cleanup helper.
    New-Item -ItemType Directory -Path $out -Force | Out-Null
    if (!$hookObserved) {
        @('schema: phase-ladder-windows-crash-capture/1', 'status: not_armed', 'reason: no_resolved_producer_hook') |
            Set-Content -LiteralPath (Join-Path $out 'capture.sdn')
    }
    # Only bounded summaries, never private-root.txt, registry backups, raw
    # dumps, executables, PDBs, or maps.
    $names = @('setup.sdn', 'setup-exit.sdn', 'collection.sdn', 'collection-error.sdn', 'restoration.sdn',
        'dump-1.sdn', 'dump-2.sdn', 'dump-1-debugger.stdout', 'dump-1-debugger.stderr',
        'dump-2-debugger.stdout', 'dump-2-debugger.stderr')
    foreach ($name in $names) {
        $source = Join-Path $private $name
        if ($hookObserved -and (Test-LocalUnredirectedPath $source) -and (Test-Path -LiteralPath $source -PathType Leaf) -and (Get-Item -LiteralPath $source).Length -le 1048576) {
            Copy-Item -LiteralPath $source -Destination (Join-Path $out $name)
        }
    }
    @('schema: phase-ladder-windows-crash-capture/1', ('mode: ' + $mode),
        ('quiescent: ' + $quiescent.ToString().ToLowerInvariant()),
        ('helper_exit: ' + $exitCode), 'product_status: not_qualified_by_capture') |
        Set-Content -LiteralPath (Join-Path $out 'collection-mode.sdn')
}
# Preserve only the exact truncated worker stderr named by the rung's log,
# if its original runner-temp path and advertised length can be verified.
# No reconstruction from truncated head/tail, no unrelated Temp enumeration.
'schema: phase-ladder-windows-worker-stderr/1' | Set-Content -LiteralPath (Join-Path $out 'worker-stderr.sdn')
$stderrStatus = 'unavailable: no_retained_worker_stderr_marker'
$stepLog = Join-Path $OutputDirectory 'step.log'
if (!$quiescent) {
    $stderrStatus = 'unavailable: process_tree_quiescence_unavailable'
} elseif (Test-Path -LiteralPath $stepLog -PathType Leaf) {
    $records = @(Select-String -LiteralPath $stepLog -Pattern '\[native-build\] FULL stderr \((\d+) bytes\) saved to: (.+native-build-stderr-\d+-\d+\.log)\s*$' | Select-Object -First 2)
    $index = 0
    foreach ($match in $records) {
        $index++
        $groups = $match.Matches[0].Groups
        $bytes = [long]$groups[1].Value
        $logged = $groups[2].Value.Trim()
        $status = 'unavailable: original_path_or_length_not_verified'
        $trustedParents = @(Get-TrustedTempParents $env:TEMP)
        # Strict local drive path and fixed basename; reject device, UNC,
        # traversal, ADS and reparse routes without touching the logged path.
        if ($logged -match '^(?<parent>[A-Za-z]:\\(?:[^\\/:*?"<>|]+\\)*[^\\/:*?"<>|]+)\\(?<name>native-build-stderr-\d+-\d+\.log)$') {
            $parent = $Matches['parent']
            $name = $Matches['name']
            if ($trustedParents -contains $parent) {
                $candidate = Join-Path $env:TEMP $name
                if ($bytes -le 1048576 -and (Test-LocalUnredirectedPath $candidate) -and
                    (Test-Path -LiteralPath $candidate -PathType Leaf) -and (Get-Item -LiteralPath $candidate).Length -eq $bytes) {
                    $name = "worker-stderr-$index.log"
                    Copy-Item -LiteralPath $candidate -Destination (Join-Path $out $name)
                    $hash = (Get-FileHash -LiteralPath (Join-Path $out $name) -Algorithm SHA256).Hash.ToLowerInvariant()
                    $status = "retained: bytes=$bytes sha256=$hash"
                }
            }
        }
        Add-Content -LiteralPath (Join-Path $out 'worker-stderr.sdn') -Value ("worker_" + $index + ": " + $status)
    }
    if ($records.Count) { $stderrStatus = 'see_per_worker_records' }
}
Add-Content -LiteralPath (Join-Path $out 'worker-stderr.sdn') -Value "status: $stderrStatus"
exit $exitCode
