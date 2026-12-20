# Native x64 offscreen capture only. No desktop, swapchain or GPU claim.
[CmdletBinding()]
param([Parameter(Mandatory)][string]$Compiler)
$ErrorActionPreference = 'Stop'
Set-StrictMode -Version Latest

function Test-HostedFrame([string]$Path) {
    # The renderer writes one RGB triple per line after the P3 header.
    $lines = [IO.File]::ReadAllLines($Path)
    if ($lines.Length -ne 40503 -or $lines[0] -cne 'P3' -or
        $lines[1] -cne '270 150' -or $lines[2] -cne '255') {
        throw 'Expected a complete 270x150 P3 capture'
    }
    $lit = 0
    $accent = 0
    $painted = 0
    foreach ($i in 3..40502) {
        if ($lines[$i] -notmatch '^([0-9]{1,3}) ([0-9]{1,3}) ([0-9]{1,3})$') {
            throw "Invalid P3 triple at line $($i + 1)"
        }
        $r = [byte]$Matches[1]
        $g = [byte]$Matches[2]
        $b = [byte]$Matches[3]
        if ($r -ne 15 -or $g -ne 23 -or $b -ne 42) { $painted++ }
        if ($r -gt 210 -and $g -gt 210 -and $b -gt 210) { $lit++ }
        if ([Math]::Max([int]$r,[Math]::Max([int]$g,[int]$b)) -
            [Math]::Min([int]$r,[Math]::Min([int]$g,[int]$b)) -gt 65) { $accent++ }
    }
    # Match validate_hosted_wm_capture_ppm.spl, plus fixed crop landmarks
    # for desktop, Terminal title, close box, and the Simple Web client.
    if ($painted -lt 16000 -or $lit -lt 200 -or $accent -lt 4000 -or
        $lines[3] -ne '15 23 42' -or $lines[3 + 9*270 + 11] -ne '37 99 235' -or
        $lines[3 + 9*270 + 223] -ne '204 51 51' -or $lines[3 + 37*270 + 15] -ne '32 80 160') {
        throw 'WM frame lacks expected window, client or text pixels'
    }
    "painted=$painted bright=$lit chromatic=$accent"
}

if (-not $IsWindows) { throw 'Windows x64 is required' }
$Compiler = (Resolve-Path -LiteralPath $Compiler).Path
Set-Location (Join-Path $PSScriptRoot '../..')
$dir = (New-Item -ItemType Directory -Force -Path 'build/windows-wm').FullName
$exe = Join-Path $dir 'hosted_wm.exe'
$ppm = Join-Path $dir 'first-frame.ppm'
foreach ($item in @($exe, $ppm, "$dir/result.txt")) {
    if (Test-Path -LiteralPath $item) { Remove-Item -LiteralPath $item }
}
$version = & $Compiler --version 2>&1
if ($LASTEXITCODE -ne 0 -or !$version -or ($version -join ' ') -match 'bootstrap seed|Rust-built|Rust seed') {
    throw 'A pure-Simple compiler is required'
}
$version | Set-Content "$dir/version.txt"
$env:SIMPLE_WINDOWS_ABI = 'msvc'
$env:SIMPLE_LINKER_FLAVOR = 'msvc'
$env:SIMPLE_NO_STUB_FALLBACK = '1'
$env:SIMPLE_FILE_WORKERS = '1'
$env:SIMPLE_FILE_WORKER_BATCH = '64'
$env:SIMPLE_LIB = 'src'
& $Compiler native-build --target x86_64-pc-windows-msvc --backend llvm --entry-closure `
    --entry src/os/compositor/hosted_wm_capture_evidence.spl --mode one-binary `
    --threads 2 --cache-dir build/windows-wm/cache --output $exe *> "$dir/build.log"
if ($LASTEXITCODE -ne 0 -or !(Test-Path -LiteralPath $exe -PathType Leaf)) {
    Get-Content "$dir/build.log" -Tail 20
    throw 'Hosted WM native compilation failed'
}
$reader = [IO.BinaryReader]::new([IO.File]::OpenRead($exe))
try {
    if ($reader.ReadUInt16() -ne 0x5a4d) { throw 'Missing MZ header' }
    $reader.BaseStream.Position = 60
    $reader.BaseStream.Position = $reader.ReadUInt32()
    if ($reader.ReadUInt32() -ne 0x4550 -or $reader.ReadUInt16() -ne 0x8664) {
        throw 'Expected an AMD64 PE executable'
    }
} finally { $reader.Dispose() }

$env:SIMPLE_HOSTED_WM_CAPTURE_PPM = $ppm
$proc = Start-Process -FilePath $exe -NoNewWindow -PassThru `
    -RedirectStandardOutput "$dir/capture.log" -RedirectStandardError "$dir/stderr.log"
if (!$proc.WaitForExit(90000)) {
    $proc.Kill($true)
    throw 'Native WM capture timed out'
}
$proc.WaitForExit()
if ($proc.ExitCode -ne 0) { throw "WM exited $($proc.ExitCode)" }
$log = Get-Content "$dir/capture.log"
foreach ($marker in @('hosted_wm_capture_status=pass', 'hosted_wm_capture_pixels=40500',
    'hosted_wm_backend_selected=shared_mdi_framebuffer_scene_local_raster', 'hosted_wm_backend_status=pass')) {
    if ($log -cnotcontains $marker) { throw "Missing marker $marker" }
}
$counts = Test-HostedFrame $ppm
@("source=$env:GITHUB_SHA", "compiler_sha256=$((Get-FileHash $Compiler).Hash)",
  "exe_sha256=$((Get-FileHash $exe).Hash)", "ppm_sha256=$((Get-FileHash $ppm).Hash)",
  $counts, 'windows_x64_native_wm_offscreen=pass') | Tee-Object "$dir/result.txt"
