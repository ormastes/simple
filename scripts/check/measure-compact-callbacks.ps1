param(
    [Parameter(Mandatory = $true)] [string] $SimpleBinary,
    [ValidateRange(1, 30)] [int] $Samples = 3
)

$ErrorActionPreference = 'Stop'
$cli = (Resolve-Path -LiteralPath $SimpleBinary).Path
$root = (Resolve-Path -LiteralPath "$PSScriptRoot/../..").Path
$run = Join-Path $root ('build/compact-callbacks/' + [guid]::NewGuid().ToString('N'))
New-Item -ItemType Directory -Path "$run/src" -Force | Out-Null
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

fn main():
    val sum = accumulate(0, 0)
    assert(sum == 8256)
    print sum
'@

$forms = [ordered]@{ placeholder = '_1 + 1'; explicit = '\v: v + 1'; named = 'named' }
$cases = foreach ($parameter in 'typed', 'untyped') {
    foreach ($form in $forms.Keys) {
        $name = "${parameter}_$form"
        $code = $template.Replace('APPLY', "apply_$parameter").Replace('CALLBACK', $forms[$form])
        Set-Content -LiteralPath "$run/src/$name.spl" -Encoding ascii -Value $code
        $name
    }
}

# The CLI requires a tracked source inventory even for tiny programs.
git -C $run init -q
if ($LASTEXITCODE -ne 0) { throw 'Could not initialize the measurement checkout' }
git -C $run add -- src
if ($LASTEXITCODE -ne 0) { throw 'Could not stage the measurement sources' }
git -C $run -c user.name=Benchmark -c user.email=benchmark@example.invalid commit -qm 'Record callback fixture'
if ($LASTEXITCODE -ne 0) { throw 'Could not commit the measurement sources' }
$source = git -C $run rev-parse 'HEAD^{tree}'
$digest = (Get-FileHash -LiteralPath $cli -Algorithm SHA256).Hash.ToLowerInvariant()
$arch = [System.Runtime.InteropServices.RuntimeInformation]::OSArchitecture
$results = "$run/results.sdn"
@"
schema: simple-compact-callback-measurement-v1
source_tree: $source
cli_sha256: $digest
host_os: windows
host_arch: $arch
mode: interpreter
calls_per_case: 128
samples |case, iteration, wall_ms, sampled_peak_working_set_bytes, status|
"@ | Set-Content -LiteralPath $results -Encoding ascii

$failed = $false
# Warm the source inventory once, then rotate the order across measured passes.
for ($iteration = 0; $iteration -le $Samples; $iteration++) {
    for ($offset = 0; $offset -lt $cases.Count; $offset++) {
        $name = $cases[($iteration + $offset) % $cases.Count]
        $log = "$run/$name.$iteration"
        $watch = [Diagnostics.Stopwatch]::StartNew()
        $process = Start-Process -FilePath $cli -ArgumentList @('run', "src/$name.spl", '--mode=interpreter') `
            -WorkingDirectory $run -WindowStyle Hidden -PassThru `
            -RedirectStandardOutput "$log.stdout" -RedirectStandardError "$log.stderr"
        $null = $process.Handle
        $peak = 0
        while (!$process.WaitForExit(25) -and $watch.Elapsed.TotalSeconds -lt 40) {
            $process.Refresh()
            try { $peak = [Math]::Max($peak, $process.PeakWorkingSet64) }
            catch [InvalidOperationException] { continue }
            catch [System.ComponentModel.Win32Exception] { continue }
        }
        $process.Refresh()
        if (!$process.HasExited) {
            Stop-Process -Id $process.Id
            $status = 'timeout'
            $watch.Stop()
        } else {
            $process.WaitForExit()
            $watch.Stop()
            $status = if ($process.ExitCode -eq 0 -and (Select-String -Quiet -LiteralPath "$log.stdout" -Pattern '^8256$')) {
                'pass'
            } else {
                'fail'
            }
        }
        if ($status -ne 'pass') { $failed = $true }
        if ($iteration -gt 0) {
            Add-Content -LiteralPath $results -Encoding ascii -Value "    $name, $iteration, $($watch.ElapsedMilliseconds), $peak, $status"
        }
        $process.Dispose()
    }
}

Write-Output $results
if ($failed) { exit 1 }
