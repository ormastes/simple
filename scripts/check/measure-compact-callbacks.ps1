param(
    [Parameter(Mandatory = $true)] [string] $SimpleBinary,
    [ValidateRange(1, 30)] [int] $Samples = 3,
    [switch] $SameSourceRuntimeCount
)

$ErrorActionPreference = 'Stop'
$cli = (Resolve-Path -LiteralPath $SimpleBinary).Path
$root = (Resolve-Path -LiteralPath "$PSScriptRoot/../..").Path
$run = Join-Path $root ('build/compact-callbacks/' + [guid]::NewGuid().ToString('N'))
New-Item -ItemType Directory -Path "$run/src" -Force | Out-Null

# Same post-exit Windows counter as check-native-container-s123-p5.shs.
# Only the retained CLI handle is queried, never a PID or a descendant.
if (-not ('CallbackProcessMemory' -as [type])) {
    Add-Type -TypeDefinition @'
using System;
using System.Runtime.InteropServices;

public static class CallbackProcessMemory {
    [StructLayout(LayoutKind.Sequential)]
    private struct Counters {
        public uint cb, PageFaultCount;
        public UIntPtr PeakWorkingSetSize, WorkingSetSize;
        public UIntPtr QuotaPeakPagedPoolUsage, QuotaPagedPoolUsage;
        public UIntPtr QuotaPeakNonPagedPoolUsage, QuotaNonPagedPoolUsage;
        public UIntPtr PagefileUsage, PeakPagefileUsage;
    }

    [DllImport("kernel32.dll")]
    private static extern bool K32GetProcessMemoryInfo(IntPtr process, ref Counters counters, uint size);

    public static ulong PeakBytes(IntPtr handle) {
        var counters = new Counters();
        counters.cb = (uint)Marshal.SizeOf(typeof(Counters));
        if (!K32GetProcessMemoryInfo(handle, ref counters, counters.cb)) return 0;
        return counters.PeakWorkingSetSize.ToUInt64();
    }
}
'@
}

$template = @'
fn apply_typed(f: fn(i64) -> i64, x: i64) -> i64:
    f(x)

fn apply_untyped(f, x):
    f(x)

fn named(x: i64) -> i64:
    x + 1

fn accumulate(index: i64, sum: i64) -> i64:
    if index == 128:
        return sum
    accumulate(index + 1, sum + APPLY(CALLBACK, index))
'@

$literalMain = @'
fn main():
    val sum = accumulate(START, 0)
    assert(sum == EXPECTED)
    print sum
'@

$runtimeMain = @'
extern fn rt_env_get(key: text) -> text?

fn main():
    val calls = rt_env_get("SIMPLE_COMPACT_CALLBACK_CALLS") ?? ""
    assert(calls == "0" or calls == "128")
    val start = if calls == "128": 0 else: 128
    val expected = if calls == "128": 8256 else: 0
    val sum = accumulate(start, 0)
    assert(sum == expected)
    print sum
'@

$forms = [ordered]@{ placeholder = '_1 + 1'; explicit = '\v: v + 1'; named = 'named' }
$expected = @{ 0 = 0; 128 = 8256 }
$runtimeSources = @{}
$cases = foreach ($parameter in 'typed', 'untyped') {
    foreach ($form in $forms.Keys) {
        $name = "${parameter}_$form"
        $code = $template.Replace('APPLY', "apply_$parameter").Replace('CALLBACK', $forms[$form])
        if ($SameSourceRuntimeCount) {
            $program = "$code`n`n$runtimeMain"
            $sourceBytes = [Text.Encoding]::ASCII.GetBytes($program.Replace("`r`n", "`n") + "`n")
            $runtimeSources["$name.spl"] = [Convert]::ToBase64String($sourceBytes)
            [IO.File]::WriteAllBytes("$run/src/$name.spl", $sourceBytes)
        } else {
            foreach ($calls in 0, 128) {
                $main = $literalMain.Replace('START', [string](128 - $calls)).Replace('EXPECTED', [string]$expected[$calls])
                $program = "$code`n`n$main"
                [IO.File]::WriteAllText("$run/src/$name-$calls.spl", $program.Replace("`r`n", "`n") + "`n", [Text.Encoding]::ASCII)
            }
        }
        $name
    }
}

# The CLI requires a tracked source inventory even for tiny programs.
git -C $run init -q
if ($LASTEXITCODE -ne 0) { throw 'Could not initialize the measurement checkout' }
git -C $run -c core.autocrlf=false add -- src
if ($LASTEXITCODE -ne 0) { throw 'Could not stage the measurement sources' }
git -C $run -c user.name=Benchmark -c user.email=benchmark@example.invalid commit -qm 'Record callback fixture'
if ($LASTEXITCODE -ne 0) { throw 'Could not commit the measurement sources' }
$source = git -C $run rev-parse 'HEAD^{tree}'
if ($LASTEXITCODE -ne 0) { throw 'Could not identify the measurement sources' }
if ($SameSourceRuntimeCount -and $source -cne '33734e708cfc7ccab9b9cd7e8fcfa6920fe198bb') {
    throw 'The runtime-count fixture tree does not match the measurement schema'
}
$digest = (Get-FileHash -LiteralPath $cli -Algorithm SHA256).Hash.ToLowerInvariant()
$arch = [System.Runtime.InteropServices.RuntimeInformation]::OSArchitecture
$results = "$run/results.sdn"
$runtimeRows = [Collections.Generic.List[string]]::new()
$schema = if ($SameSourceRuntimeCount) { 'simple-compact-callback-measurement-v3' } else { 'simple-compact-callback-measurement-v2' }
$pairFields = if ($SameSourceRuntimeCount) {
    ''
    'pair_input: SIMPLE_COMPACT_CALLBACK_CALLS'
    'pair_source: "src/<case>.spl"'
    'pair_stdout: "0=0,128=8256"'
}
$pairMetadata = $pairFields -join "`n"
$receiptHeader = @"
schema: $schema
source_tree: $source
cli_sha256: $digest
host_os: windows
host_arch: $arch
mode: interpreter
peak_scope: cli_process_lifetime
peak_counter: K32GetProcessMemoryInfo.PeakWorkingSetSize$pairMetadata
samples |case, iteration, calls, wall_ms, peak_working_set_bytes, status|
"@
if (!$SameSourceRuntimeCount) { $receiptHeader | Set-Content -LiteralPath $results -Encoding ascii }

function Invoke-CallbackSample([string]$name, [int]$iteration, [int]$calls) {
    $log = "$run/$name-$calls.$iteration"
    $entry = if ($SameSourceRuntimeCount) { "src/$name.spl" } else { "src/$name-$calls.spl" }
    $previousCalls = $env:SIMPLE_COMPACT_CALLBACK_CALLS
    try {
        if ($SameSourceRuntimeCount) { $env:SIMPLE_COMPACT_CALLBACK_CALLS = [string] $calls }
        $watch = [Diagnostics.Stopwatch]::StartNew()
        $process = Start-Process -FilePath $cli -ArgumentList @('run', $entry, '--mode=interpreter') `
            -WorkingDirectory $run -WindowStyle Hidden -PassThru `
            -RedirectStandardOutput "$log.stdout" -RedirectStandardError "$log.stderr"
    } finally {
        if ($SameSourceRuntimeCount) { $env:SIMPLE_COMPACT_CALLBACK_CALLS = $previousCalls }
    }
    try {
        $handle = $process.Handle
        $finished = $process.WaitForExit(40000)
        $watch.Stop()
        if (!$finished) {
            $status = 'timeout'
            try { $process.Kill() }
            catch [InvalidOperationException], [ComponentModel.Win32Exception] {
                # A child that exited between the deadline and Kill still timed out.
                if (!$process.HasExited) { throw }
            }
        }
        $process.WaitForExit()
        $peak = [CallbackProcessMemory]::PeakBytes($handle)
        if ($peak -eq 0) { $peak = 'unavailable' }
        if ($finished) {
            $marker = "\A$($expected[$calls])(?:\r?\n)?\z"
            $stdout = [Text.Encoding]::ASCII.GetString([IO.File]::ReadAllBytes("$log.stdout"))
            $status = if ($process.ExitCode -ne 0 -or $stdout -cnotmatch $marker) {
                'fail'
            } elseif ($peak -eq 'unavailable') {
                'peak_unavailable'
            } else {
                'pass'
            }
        }
        if ($iteration -gt 0) {
            $row = "    $name, $iteration, $calls, $($watch.ElapsedMilliseconds), $peak, $status"
            if ($SameSourceRuntimeCount) {
                $runtimeRows.Add($row)
            } else {
                Add-Content -LiteralPath $results -Encoding ascii -Value $row
            }
        }
        return $status
    } finally {
        $process.Dispose()
    }
}

$failed = $false
# Warm both members, rotate the pairs and alternate which member runs first.
for ($iteration = 0; $iteration -le $Samples; $iteration++) {
    for ($offset = 0; $offset -lt $cases.Count; $offset++) {
        $caseIndex = ($iteration + $offset) % $cases.Count
        $name = $cases[$caseIndex]
        $order = if (($iteration + $caseIndex) % 2) { 128, 0 } else { 0, 128 }
        foreach ($calls in $order) {
            if ((Invoke-CallbackSample $name $iteration $calls) -ne 'pass') { $failed = $true }
        }
    }
}

if ($SameSourceRuntimeCount) {
    if ($failed) { throw "Runtime-count warmup or sample failed. Logs are in $run" }
    $files = @(Get-ChildItem -LiteralPath "$run/src" -Force)
    if ($files.Count -ne $runtimeSources.Count) { throw 'The runtime-count fixture inventory changed' }
    foreach ($file in $files) {
        if (!$runtimeSources.ContainsKey($file.Name) -or $file.PSIsContainer -or
            ($file.Attributes -band [IO.FileAttributes]::ReparsePoint)) {
            throw 'The runtime-count fixture inventory changed'
        }
        $actual = [Convert]::ToBase64String([IO.File]::ReadAllBytes($file.FullName))
        if ($actual -cne $runtimeSources[$file.Name]) { throw "Runtime-count fixture changed: $($file.Name)" }
    }
    if ((Get-FileHash -LiteralPath $cli -Algorithm SHA256).Hash.ToLowerInvariant() -cne $digest) {
        throw 'The runtime-count CLI changed during measurement'
    }
    # The final receipt appears atomically after every sample and integrity check passes.
    $pendingReceipt = "$results.pending"
    @(
        $receiptHeader
        $runtimeRows
        'complete: true'
    ) | Set-Content -LiteralPath $pendingReceipt -Encoding ascii
    [IO.File]::Move($pendingReceipt, $results)
}
Write-Output $results
if ($failed) { exit 1 }
