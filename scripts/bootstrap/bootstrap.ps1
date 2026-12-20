# Thin PowerShell launcher for scripts/bootstrap/bootstrap.shs.
param(
    [Parameter(ValueFromRemainingArguments = $true)]
    [string[]]$ForwardArgs
)

$ErrorActionPreference = 'Stop'
$ScriptDir = Split-Path -Parent $MyInvocation.MyCommand.Path
$Target = Join-Path $ScriptDir 'bootstrap.shs'

function Find-PosixShell {
    $gitCmd = Get-Command git.exe -ErrorAction SilentlyContinue
    if ($gitCmd) {
        $gitDir = Split-Path -Parent $gitCmd.Source
        foreach ($rel in @('..\bin\sh.exe', '..\bin\bash.exe')) {
            $cand = [IO.Path]::GetFullPath((Join-Path $gitDir $rel))
            if (Test-Path -LiteralPath $cand -PathType Leaf) { return $cand }
        }
    }
    foreach ($cand in @(
        'C:\Program Files\Git\bin\sh.exe',
        'C:\msys64\usr\bin\sh.exe',
        'C:\Program Files\Git\bin\bash.exe',
        'C:\msys64\usr\bin\bash.exe'
    )) {
        if (Test-Path -LiteralPath $cand -PathType Leaf) { return $cand }
    }
    foreach ($name in @('sh.exe', 'bash.exe', 'sh')) {
        $cmd = Get-Command $name -ErrorAction SilentlyContinue
        if ($cmd) {
            $p = $cmd.Source
            if ($p -notmatch '(?i)\\System32\\bash\.exe$' -and $p -notmatch '(?i)\\WindowsApps\\bash\.exe$') {
                return $p
            }
        }
    }
    return $null
}

$ShellBin = Find-PosixShell
if (-not $ShellBin) {
    [Console]::Error.WriteLine('error: bootstrap.ps1 requires Git Bash or MSYS2 sh.exe/bash.exe (or POSIX sh)')
    exit 1
}

$prevExcl = $env:MSYS2_ARG_CONV_EXCL
$addExcl = '/msvc;/mingw;--win-config=;CL=;--bootstrap-target='
if ([string]::IsNullOrEmpty($prevExcl)) {
    $env:MSYS2_ARG_CONV_EXCL = $addExcl
} else {
    $env:MSYS2_ARG_CONV_EXCL = "$prevExcl;$addExcl"
}

try {
    & $ShellBin $Target @ForwardArgs
    exit $LASTEXITCODE
} finally {
    if ($null -eq $prevExcl) {
        Remove-Item Env:MSYS2_ARG_CONV_EXCL -ErrorAction SilentlyContinue
    } else {
        $env:MSYS2_ARG_CONV_EXCL = $prevExcl
    }
}
