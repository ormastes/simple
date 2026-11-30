param(
    [Parameter(Mandatory)][ValidateRange(1, 2147483647)][int]$MsysPid,
    [Parameter(Mandatory)][ValidateRange(1, 4102444800)][long]$StartedUnixSeconds,
    [Parameter(Mandatory)][string]$WorkspaceRoot,
    [Parameter(Mandatory)][ValidatePattern('^simple_interpreter\.[A-Za-z0-9]+$')][string]$Attempt,
    [ValidateRange(100, 30000)][int]$IntervalMilliseconds = 15000,
    [ValidateRange(1, 2730)][int]$MaximumSeconds = 2730
)

$ErrorActionPreference = 'Stop'
$workspaceItem = Get-Item -LiteralPath $WorkspaceRoot -Force
if (!$workspaceItem.PSIsContainer -or ($workspaceItem.Attributes -band [IO.FileAttributes]::ReparsePoint)) {
    throw 'Invalid workspace root'
}
$workspace = $workspaceItem.FullName
$attemptRoot = Join-Path $workspace "build/phase4-tools/tmp/$Attempt"
$evidence = Join-Path $workspace 'build/phase4-tools/evidence'
$stop = Join-Path $attemptRoot '.process-sampler-stop'
$file = Join-Path $evidence "$Attempt.process-samples.sdn"
$earliest = [DateTimeOffset]::FromUnixTimeSeconds($StartedUnixSeconds).UtcDateTime
$ps = (Get-Command ps.exe -CommandType Application | Select-Object -First 1).Source

function Quote([string]$Value) {
    ConvertTo-Json -InputObject $Value -Compress
}

function Safe-Directory([string]$RelativePath) {
    $location = $workspace
    foreach ($component in ($RelativePath -split '/')) {
        $location = Join-Path $location $component
        $item = Get-Item -LiteralPath $location -Force -ErrorAction SilentlyContinue
        if (!$item -or !$item.PSIsContainer -or ($item.Attributes -band [IO.FileAttributes]::ReparsePoint)) {
            return
        }
    }
    return $location
}

function Get-MsysTree {
    # bootstrap-progress-watch uses this MSYS parent table to bridge fork+exec.
    # Parse only numeric columns and keep the table in memory.
    $rows = @{}
    $lines = @(& $ps -l)
    if ($LASTEXITCODE -ne 0) { throw 'MSYS process table unavailable' }
    foreach ($line in $lines) {
        $columns = $line.Trim() -split '\s+'
        $offset = if ($columns[0] -match '^\d+$') { 0 } else { 1 }
        if ($columns.Count -lt ($offset + 4)) { continue }
        if ($columns[$offset] -notmatch '^\d+$' -or
            $columns[$offset + 1] -notmatch '^\d+$' -or
            $columns[$offset + 3] -notmatch '^\d+$') { continue }
        $rows[[int]$columns[$offset]] = @{
            parent = [int]$columns[$offset + 1]
            native = [int]$columns[$offset + 3]
        }
    }
    return $rows
}

function Write-Metadata([string]$Key, [string]$RelativePath) {
    $directory = Safe-Directory $RelativePath
    if (!$directory) {
        $writer.WriteLine("      $($Key): unavailable")
        return
    }
    $writer.WriteLine("      $($Key):")
    $queue = [Collections.Generic.Queue[object]]::new()
    $queue.Enqueue(@{ directory = $directory; depth = 0 })
    $count = 0
    while ($queue.Count -gt 0 -and $count -lt 48) {
        $parent = $queue.Dequeue()
        foreach ($name in [IO.Directory]::EnumerateFileSystemEntries($parent.directory)) {
            if ($count -ge 48) { break }
            $count++
            $item = Get-Item -LiteralPath $name -Force -ErrorAction SilentlyContinue
            if (!$item -or ($item.Attributes -band [IO.FileAttributes]::ReparsePoint)) { continue }
            $relative = [IO.Path]::GetRelativePath($directory, $item.FullName).Replace('\', '/')
            $kind = if ($item.PSIsContainer) { 'directory' } else { 'file' }
            $size = if ($item.PSIsContainer) { 0 } else { $item.Length }
            $mtime = $item.LastWriteTimeUtc.ToString('o')
            $writer.WriteLine("        - path: $(Quote $relative)")
            $writer.WriteLine("          kind: $kind")
            $writer.WriteLine("          size: $size")
            $writer.WriteLine("          modified_utc: $mtime")
            if ($item.PSIsContainer -and $parent.depth -lt 2) {
                $queue.Enqueue(@{ directory = $item.FullName; depth = $parent.depth + 1 })
            }
        }
    }
}

if (!$workspace -or !(Safe-Directory 'build/phase4-tools/evidence') -or
    !(Safe-Directory "build/phase4-tools/tmp/$Attempt")) { throw 'Attempt paths unavailable' }
$stream = [IO.File]::Open($file, [IO.FileMode]::CreateNew, [IO.FileAccess]::Write, [IO.FileShare]::Read)
$writer = [IO.StreamWriter]::new($stream)
$writer.AutoFlush = $true
$clock = [Diagnostics.Stopwatch]::StartNew()
$rootBorn = $null
$rootId = 0
$reason = 'sampler_deadline'
try {
    $writer.WriteLine('schema: phase4-windows-attempt-process-samples-v1')
    $writer.WriteLine('samples:')
    while ($clock.Elapsed.TotalSeconds -lt $MaximumSeconds) {
        if (Test-Path -LiteralPath $stop -PathType Leaf) { $reason = 'target_exited'; break }
        $writer.WriteLine("  - sampled_utc: $([DateTime]::UtcNow.ToString('o'))")
        try {
            $msys = Get-MsysTree
            $snapshot = @(Get-CimInstance -ClassName Win32_Process -OperationTimeoutSec 5 -Property @(
                'ProcessId', 'ParentProcessId', 'CreationDate', 'Name', 'KernelModeTime',
                'UserModeTime', 'WorkingSetSize', 'ReadTransferCount', 'WriteTransferCount'
            ))
            $byId = @{}
            foreach ($process in $snapshot) { $byId[[int]$process.ProcessId] = $process }
            if ($msys.ContainsKey($MsysPid)) {
                $native = $msys[$MsysPid].native
                $root = $byId[$native]
            } else {
                $root = $null
            }
            if (!$root -or !$root.CreationDate -or $root.CreationDate.ToUniversalTime() -lt $earliest) {
                $writer.WriteLine('    process_state: root_unavailable')
            } elseif ($rootBorn -and ($rootId -ne $native -or $rootBorn -ne $root.CreationDate)) {
                $writer.WriteLine('    process_state: root_generation_changed')
                $reason = 'root_generation_changed'
                break
            } else {
                $rootBorn = $root.CreationDate
                $rootId = $native
                $parents = @{}
                foreach ($row in $msys.Values) {
                    if ($row.native -gt 0 -and $msys.ContainsKey($row.parent)) {
                        $parents[$row.native] = $msys[$row.parent].native
                    }
                }
                $owned = @{ $rootId = $root }
                do {
                    $added = 0
                    foreach ($process in $snapshot) {
                        $id = [int]$process.ProcessId
                        if ($owned.ContainsKey($id) -or !$process.CreationDate) { continue }
                        $parent = if ($parents.ContainsKey($id)) { $parents[$id] } else { [int]$process.ParentProcessId }
                        if (!$owned.ContainsKey($parent) -or $process.CreationDate -lt $owned[$parent].CreationDate) { continue }
                        $owned[$id] = $process
                        $parents[$id] = $parent
                        $added++
                    }
                } while ($added)
                $writer.WriteLine('    process_state: sampled')
                $writer.WriteLine('    processes:')
                foreach ($process in ($owned.Values | Sort-Object ProcessId | Select-Object -First 64)) {
                    $id = [int]$process.ProcessId
                    $cpu = [uint64]$process.KernelModeTime + [uint64]$process.UserModeTime
                    $writer.WriteLine("      - pid: $id")
                    if ($id -ne $rootId) { $writer.WriteLine("        parent_pid: $($parents[$id])") }
                    $writer.WriteLine("        birth_utc: $($process.CreationDate.ToUniversalTime().ToString('o'))")
                    $writer.WriteLine("        name: $(Quote $process.Name)")
                    $writer.WriteLine("        cpu_100ns: $cpu")
                    $writer.WriteLine("        rss_bytes: $($process.WorkingSetSize)")
                    $writer.WriteLine("        read_bytes: $($process.ReadTransferCount)")
                    $writer.WriteLine("        write_bytes: $($process.WriteTransferCount)")
                }
            }
        } catch {
            $writer.WriteLine('    process_state: unavailable')
            $writer.WriteLine("    process_error: $($_.Exception.GetType().Name)")
            $writer.WriteLine("    process_error_line: $($_.InvocationInfo.ScriptLineNumber)")
        }
        $writer.WriteLine('    metadata:')
        try {
            Write-Metadata 'scv' 'build/scv'
            Write-Metadata 'scv_alt' '.simple/scv'
            Write-Metadata 'cache' 'build/phase4-tools/cache/runner-interpreter'
            Write-Metadata 'temp' "build/phase4-tools/tmp/$Attempt"
        } catch {
            $writer.WriteLine('      sample_error: metadata_unavailable')
        }
        $next = $clock.ElapsedMilliseconds + $IntervalMilliseconds
        do {
            if (Test-Path -LiteralPath $stop -PathType Leaf) { break }
            Start-Sleep -Milliseconds ([math]::Min(250, [math]::Max(1, $next - $clock.ElapsedMilliseconds)))
        } while ($clock.ElapsedMilliseconds -lt $next -and $clock.Elapsed.TotalSeconds -lt $MaximumSeconds)
    }
    $writer.WriteLine("stop_reason: $reason")
} finally {
    $writer.Dispose()
}
