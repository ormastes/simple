param(
    [Parameter(Mandatory)][ValidateSet('setup','collect','restore')][string]$Mode,
    [Parameter(Mandatory)][string]$EvidenceDirectory,
    [string]$Producer,
    [string]$LlvmBin = ''
)
$ErrorActionPreference = 'Stop'
function Q([string]$Value) { ConvertTo-Json -InputObject $Value -Compress }
function Write-Record($Name, $Lines) {
    $Lines | Set-Content -LiteralPath (Join-Path $EvidenceDirectory $Name) -Encoding utf8
}
. (Join-Path $PSScriptRoot 'windows-native-crash-registry.ps1')
function Copy-BoundedText([string]$From, [string]$To) {
    if (!(Test-Path -LiteralPath $From)) { return }
    $inputStream = [IO.File]::OpenRead($From)
    try {
        $buffer = [byte[]]::new(65536)
        $count = $inputStream.Read($buffer, 0, $buffer.Length)
        if ($count) { [IO.File]::WriteAllBytes($To, $buffer[0..($count - 1)]) }
        else { [IO.File]::WriteAllBytes($To, [byte[]]@()) }
        if ($inputStream.Length -gt $count) { Add-Content -LiteralPath $To -Value "`n[diagnostic text truncated at 65536 bytes]" }
    } finally { $inputStream.Dispose() }
}
New-Item -ItemType Directory -Force -Path $EvidenceDirectory | Out-Null
if ($Mode -eq 'setup') {
    $producerPath = (Resolve-Path -LiteralPath $Producer).Path
    $imageName = [IO.Path]::GetFileName($producerPath)
    if ($imageName -notmatch '^[^\\/:*?"<>|]+\.exe$') { throw 'Expected an explicit Windows producer executable' }
    $private = Join-Path $env:RUNNER_TEMP ('phase4-native-crash-' + [guid]::NewGuid().ToString('N'))
    New-Item -ItemType Directory -Path $private | Out-Null
    New-Item -ItemType Directory -Path (Join-Path $private 'dumps') | Out-Null
    $key = 'HKLM:\SOFTWARE\Microsoft\Windows\Windows Error Reporting\LocalDumps\' + $imageName
    $key | Set-Content -LiteralPath (Join-Path $private 'registry-key.txt') -Encoding utf8
    # Native registry export is private restoration state, never an artifact.
    Save-WerManagedState $key $private
    if (Test-Path -LiteralPath $key) {
        & reg.exe export ($key.Replace('HKLM:\','HKLM\')) (Join-Path $private 'previous.reg') /y *> (Join-Path $private 'registry-backup.log')
        if ($LASTEXITCODE -ne 0) { throw 'Could not snapshot existing per-executable WER registry' }
    }
    Copy-Item -LiteralPath $producerPath -Destination (Join-Path $private $imageName)
    foreach ($extension in @('.pdb','.map')) {
        $sidecar = [IO.Path]::ChangeExtension($producerPath, $extension)
        if (Test-Path -LiteralPath $sidecar -PathType Leaf) { Copy-Item -LiteralPath $sidecar -Destination $private }
    }
    $producerHash = (Get-FileHash -LiteralPath $producerPath -Algorithm SHA256).Hash.ToLowerInvariant()
    if ((Get-FileHash -LiteralPath (Join-Path $private $imageName) -Algorithm SHA256).Hash.ToLowerInvariant() -ne $producerHash) {
        throw 'Retained producer bytes differ'
    }
    $producerPath | Set-Content -LiteralPath (Join-Path $private 'producer-original.txt') -Encoding utf8
    $producerHash | Set-Content -LiteralPath (Join-Path $private 'producer-sha256.txt') -Encoding utf8
    $imageName | Set-Content -LiteralPath (Join-Path $private 'producer-name.txt') -Encoding utf8
    $private | Set-Content -LiteralPath (Join-Path $EvidenceDirectory 'private-root.txt') -Encoding utf8
    $lines = @('schema: phase4-windows-crash-capture-setup/1', 'scope: next_authorized_build_only',
        'product_replayed: false', 'raw_dumps_uploaded: false', 'dump_type: 1', 'dump_count: 2',
        ('producer_path: ' + (Q $producerPath)), ('producer_sha256: ' + (Q $producerHash)),
        ('producer_bytes: ' + (Get-Item -LiteralPath $producerPath).Length),
        ('basename_pdb_present: ' + (Test-Path -LiteralPath ([IO.Path]::ChangeExtension($producerPath, '.pdb')) -PathType Leaf).ToString().ToLowerInvariant()),
        ('basename_map_present: ' + (Test-Path -LiteralPath ([IO.Path]::ChangeExtension($producerPath, '.map')) -PathType Leaf).ToString().ToLowerInvariant()),
        'external_symbol_match_proven: false', 'available_debuggers:')
    $debugger = $null
    $pinnedLldb = if ($LlvmBin) { Join-Path $LlvmBin 'lldb.exe' } else { $null }
    foreach ($candidate in @($pinnedLldb, (Join-Path ${env:ProgramFiles(x86)} 'Windows Kits/10/Debuggers/x64/cdb.exe'),
            (Get-Command lldb.exe -ErrorAction SilentlyContinue).Source, (Get-Command cdb.exe -ErrorAction SilentlyContinue).Source)) {
        if ($candidate -and (Test-Path -LiteralPath $candidate -PathType Leaf)) {
            $lines += '  - path: ' + (Q $candidate)
            $lines += '    sha256: ' + (Q (Get-FileHash -LiteralPath $candidate -Algorithm SHA256).Hash.ToLowerInvariant())
            $lines += '    file_version: ' + (Q (Get-Item -LiteralPath $candidate).VersionInfo.FileVersion)
            if (!$debugger) { $debugger = $candidate }
        }
    }
    if ($debugger) { $debugger | Set-Content -LiteralPath (Join-Path $private 'debugger.txt') -Encoding utf8 }
    Write-Record 'setup.sdn' $lines
    try {
        New-Item -Path $key -Force | Out-Null
        New-ItemProperty -LiteralPath $key -Name DumpFolder -Value (Join-Path $private 'dumps') -PropertyType ExpandString -Force | Out-Null
        New-ItemProperty -LiteralPath $key -Name DumpType -Value 1 -PropertyType DWord -Force | Out-Null
        New-ItemProperty -LiteralPath $key -Name DumpCount -Value 2 -PropertyType DWord -Force | Out-Null
    } catch {
        Restore-Wer $private
        throw
    }
    exit 0
}
$privateRecord = Join-Path $EvidenceDirectory 'private-root.txt'
if (!(Test-Path -LiteralPath $privateRecord -PathType Leaf)) {
    Write-Record 'collection.sdn' @('schema: phase4-windows-crash-capture-collection/1', 'capture_status: NOT_ARMED',
        'reason: setup_did_not_publish_private_recovery_state', 'product_status: not_qualified_by_capture')
    exit 0
}
$private = (Get-Content -LiteralPath $privateRecord -Raw).Trim()
$resolvedPrivate = [IO.Path]::GetFullPath($private)
$runnerRoot = [IO.Path]::GetFullPath($env:RUNNER_TEMP).TrimEnd('\') + '\'
if (!$resolvedPrivate.StartsWith($runnerRoot, [StringComparison]::OrdinalIgnoreCase)) { throw 'Crash state escaped runner-private root' }
# Unknown/non-quiescent watchdog state: no live dump inspection, but restore
# the per-executable WER state after the supervised tree was killed.
if ($Mode -eq 'restore') {
    try {
        Restore-Wer $private
        Write-Record 'restoration.sdn' @('schema: phase4-windows-crash-registry-restoration/1', 'registry_status: RESTORED')
        Write-Record 'collection.sdn' @('schema: phase4-windows-crash-capture-collection/1', 'capture_status: NOT_COLLECTED', 'reason: process_tree_quiescence_unavailable', 'product_status: not_qualified_by_capture')
    } catch {
        Write-Record 'restoration.sdn' @('schema: phase4-windows-crash-registry-restoration/1', 'registry_status: FAIL', ('failure: ' + (Q $_.Exception.Message)))
        throw
    }
    exit 0
}
$failures = @()
try {
    $imageName = (Get-Content -LiteralPath (Join-Path $private 'producer-name.txt') -Raw).Trim()
    $retainedProducer = Join-Path $private $imageName
    $expectedHash = (Get-Content -LiteralPath (Join-Path $private 'producer-sha256.txt') -Raw).Trim()
    if ((Get-FileHash -LiteralPath $retainedProducer -Algorithm SHA256).Hash.ToLowerInvariant() -ne $expectedHash) { throw 'Retained producer changed' }
    $originalProducer = (Get-Content -LiteralPath (Join-Path $private 'producer-original.txt') -Raw).Trim()
    if ((Get-FileHash -LiteralPath $originalProducer -Algorithm SHA256).Hash.ToLowerInvariant() -ne $expectedHash) { throw 'Original producer changed' }
    # WER writes after the faulting process exits; wait at most twenty seconds.
    $deadline = [DateTime]::UtcNow.AddSeconds(20)
    do {
        $dumps = @(Get-ChildItem -LiteralPath (Join-Path $private 'dumps') -Filter '*.dmp' -File | Sort-Object CreationTimeUtc | Select-Object -First 2)
        if ($dumps.Count -or [DateTime]::UtcNow -ge $deadline) { break }
        Start-Sleep -Milliseconds 500
    } while ($true)
    $index = 0
    foreach ($dump in $dumps) {
        $index++
        & python (Join-Path $PSScriptRoot 'windows-minidump-summary.py') --dump $dump.FullName --evidence (Join-Path $EvidenceDirectory "dump-$index.sdn")
        if ($LASTEXITCODE -ne 0) { $failures += "dump-$index-parser-failed" }
        $debuggerFile = Join-Path $private 'debugger.txt'
        if (!(Test-Path -LiteralPath $debuggerFile)) { continue }
        $debugger = (Get-Content -LiteralPath $debuggerFile -Raw).Trim()
        if ([IO.Path]::GetFileName($debugger) -eq 'cdb.exe') {
            $arguments = @('-sins', '-y', $private, '-z', $dump.FullName, '-c', '.ecxr; .exr -1; kv 40; r; u @rip L24; lm; q')
        } else {
            $arguments = @('--no-lldbinit','--batch','-O','settings set symbols.enable-external-lookup false', '-c', $dump.FullName,
                '-f', $retainedProducer, '-o', 'thread backtrace -c 40', '-o', 'register read', '-o', 'image list -o -f', '-o', 'disassemble -p -c 24')
        }
        # Controlled arguments have no trailing backslash or embedded quotes;
        # quote each argv element for CreateProcess, without invoking a shell.
        $arguments | ForEach-Object { if ($_.Contains('"') -or $_.EndsWith('\')) { throw 'Unexpected debugger argument quoting' } }
        $stdout = Join-Path $private "debugger-$index.stdout"
        $stderr = Join-Path $private "debugger-$index.stderr"
        $process = Start-Process -FilePath $debugger -ArgumentList ($arguments | ForEach-Object { '"' + $_ + '"' }) -WindowStyle Hidden -PassThru -RedirectStandardOutput $stdout -RedirectStandardError $stderr
        if (!$process.WaitForExit(20000)) {
            $failures += "dump-$index-debugger-timeout"
            try { if (!$process.HasExited) { $process.Kill($true) } }
            catch { if (!$process.HasExited) { $failures += "dump-$index-debugger-kill-failed" } }
            if (!$process.WaitForExit(5000)) {
                $failures += "dump-$index-debugger-cleanup-failed"
                continue
            }
        }
        if ($process.HasExited -and $process.ExitCode -ne 0) { $failures += "dump-$index-debugger-exit-$($process.ExitCode)" }
        Copy-BoundedText $stdout (Join-Path $EvidenceDirectory "dump-$index-debugger.stdout")
        Copy-BoundedText $stderr (Join-Path $EvidenceDirectory "dump-$index-debugger.stderr")
    }
    Write-Record 'collection.sdn' @('schema: phase4-windows-crash-capture-collection/1', ('dump_count: ' + $dumps.Count),
        ('capture_status: ' + $(if ($dumps.Count) { 'DUMPS_OBSERVED' } else { 'NO_DUMP_OBSERVED' })),
        'raw_dumps_uploaded: false', 'product_status: not_qualified_by_capture', ('capture_failures: ' + (Q ($failures -join ';'))))
} catch {
    $failures += $_.Exception.Message
    Write-Record 'collection-error.sdn' @('schema: phase4-windows-crash-capture-error/1', ('failure: ' + (Q $_.Exception.Message)))
} finally {
    try {
        Restore-Wer $private
        Write-Record 'restoration.sdn' @('schema: phase4-windows-crash-registry-restoration/1', 'registry_status: RESTORED')
    } catch {
        Write-Record 'restoration.sdn' @('schema: phase4-windows-crash-registry-restoration/1', 'registry_status: FAIL', ('failure: ' + (Q $_.Exception.Message)))
        throw
    }
}
if ($failures.Count) { exit 1 }
