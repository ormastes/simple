[CmdletBinding()]
param(
    [Parameter(Mandatory)][switch]$DisposableHost,
    [Parameter(Mandatory)][string]$EvidenceDir,
    [string]$Wix = 'wix'
)

Set-StrictMode -Version Latest
$ErrorActionPreference = 'Stop'
$admin = [Security.Principal.WindowsPrincipal]::new([Security.Principal.WindowsIdentity]::GetCurrent())
if (-not $DisposableHost -or -not [Environment]::Is64BitProcess -or
    -not $admin.IsInRole([Security.Principal.WindowsBuiltInRole]::Administrator)) {
    throw 'Run in elevated x64 Windows PowerShell on a disposable Windows host.'
}

$producer = Join-Path $PSScriptRoot 'build-windows-simple-msi.ps1'
$source = Join-Path $env:SystemRoot 'System32/whoami.exe'
$productRoot = Join-Path $env:ProgramFiles 'Simple'
$sdkRoot = Join-Path $productRoot 'SDK-msvc'
$spmRoot = Join-Path $productRoot 'SPM'
$machinePath = [Environment]::GetEnvironmentVariable('PATH', 'Machine')

function Get-PathEntries([string]$PathValue) {
    $PathValue.Split(';') | ForEach-Object { $_.Trim().TrimEnd('\') } | Where-Object { $_ -ne '' }
}

foreach ($product in 'SDK-msvc', 'SDK-gnu', 'SPM') {
    $install = Join-Path $productRoot $product
    if ((Test-Path -LiteralPath $install) -or (Test-Path -LiteralPath "HKLM:\Software\Simple\$product") -or
        ((Get-PathEntries $machinePath) -contains (Join-Path $install 'bin'))) {
        throw "A clean fixture is required. Found existing installation state for $product."
    }
}
if (Test-Path -LiteralPath $EvidenceDir) {
    throw 'EvidenceDir must name a new directory.'
}
$evidence = New-Item -ItemType Directory -Path ([IO.Path]::GetFullPath($EvidenceDir))
$work = New-Item -ItemType Directory -Path (Join-Path ([IO.Path]::GetTempPath()) ('simple-msi-lifecycle-' + [guid]::NewGuid()))
$packages = [Collections.Generic.List[string]]::new()

function Invoke-Msi([string]$Operation, [string]$Package, [string]$Step, [int[]]$Accept = @(0)) {
    $log = Join-Path $evidence.FullName "$Step.log"
    $command = Join-Path $env:SystemRoot 'System32/msiexec.exe'
    $process = Start-Process -FilePath $command -ArgumentList "$Operation ""$Package"" /qn /norestart /L*v ""$log""" -WindowStyle Hidden -Wait -PassThru
    if ($Accept -notcontains $process.ExitCode) {
        throw "Windows Installer $Step returned $($process.ExitCode). See $log"
    }
}

function New-FixtureSdk([string]$Version, [string]$Marker) {
    $payload = New-Item -ItemType Directory -Path (Join-Path $work.FullName "sdk-$Version")
    $bin = New-Item -ItemType Directory -Path (Join-Path $payload.FullName 'bin')
    foreach ($tool in 'simple', 'spm', 'simple_build_runner', 'simple_test_runner') {
        Copy-Item -LiteralPath $source -Destination (Join-Path $bin.FullName "$tool.exe")
    }
    @'
profile: sdk
platform: windows-x86_64-msvc
variant: release
cap_compiler: bin/simple.exe
cap_spm: bin/spm.exe
'@ | Set-Content -LiteralPath (Join-Path $payload.FullName 'SDK_INVENTORY.sdn')
    $Version | Set-Content -LiteralPath (Join-Path $payload.FullName $Marker)
    $msi = Join-Path $work.FullName "sdk-$Version.msi"
    & $producer -Product sdk-msvc -Version $Version -Payload $payload.FullName -Output $msi -Wix $Wix | Out-Host
    $packages.Add($msi)
    $msi
}

function Assert-Command([string]$Name, [string]$ExpectedPath) {
    $envPath = $env:Path
    try {
        $machine = [Environment]::GetEnvironmentVariable('PATH', 'Machine')
        $user = [Environment]::GetEnvironmentVariable('PATH', 'User')
        $env:Path = "$machine;$user"
        # The command names and script text here are test constants. The child
        # receives a fresh PATH composed from the persisted environment.
        $shell = Join-Path $PSHOME 'powershell.exe'
        $found = & $shell -NoProfile -Command "(Get-Command $Name -CommandType Application -ErrorAction Stop).Source"
        if ($LASTEXITCODE -ne 0 -or $found -ne $ExpectedPath) {
            throw "A fresh shell resolved $Name to '$found', expected '$ExpectedPath'."
        }
        $identity = & $shell -NoProfile -Command "& $Name"
        if ($LASTEXITCODE -ne 0 -or $identity -ne (& $source)) {
            throw "A fresh shell could not execute the installed $Name fixture."
        }
    } finally {
        $env:Path = $envPath
    }
}

try {
    $sdkFirst = New-FixtureSdk '90.1.1' 'old-only.txt'
    $sdkNext = New-FixtureSdk '90.1.2' 'new-only.txt'
    $spmMsi = Join-Path $work.FullName 'spm.msi'
    & $producer -Product spm -Version 90.1.1 -Payload $source -Output $spmMsi -Wix $Wix
    $packages.Add($spmMsi)

    Invoke-Msi '/i' $sdkFirst 'install-sdk'
    Assert-Command 'simple.exe' (Join-Path $sdkRoot 'bin/simple.exe')
    Assert-Command 'spm.exe' (Join-Path $sdkRoot 'bin/spm.exe')
    $bundled = Join-Path $sdkRoot 'bin/spm.exe'
    Remove-Item -LiteralPath $bundled
    Invoke-Msi '/fomus' $sdkFirst 'repair-sdk'
    if ((Get-FileHash -LiteralPath $bundled).Hash -ne (Get-FileHash -LiteralPath $source).Hash) {
        throw 'SDK repair did not restore the original bundled SPM bytes.'
    }

    Invoke-Msi '/i' $sdkNext 'upgrade-sdk'
    if ((Test-Path -LiteralPath (Join-Path $sdkRoot 'old-only.txt')) -or
        (Get-Content -LiteralPath (Join-Path $sdkRoot 'new-only.txt')) -ne '90.1.2') {
        throw 'SDK upgrade did not retire the old payload and activate the new payload.'
    }
    $sdkPath = Join-Path $sdkRoot 'bin'
    $current = @(Get-PathEntries ([Environment]::GetEnvironmentVariable('PATH', 'Machine')) | Where-Object { $_ -eq $sdkPath })
    if ($current.Count -ne 1) { throw 'The SDK upgrade must leave one SDK PATH entry.' }
    Invoke-Msi '/i' $sdkFirst 'reject-downgrade' @(1603)
    if (-not (Select-String -LiteralPath (Join-Path $evidence.FullName 'reject-downgrade.log') -SimpleMatch 'A newer version of' -Quiet)) {
        throw 'The old SDK did not reach the Windows Installer downgrade gate.'
    }
    Assert-Command 'simple.exe' (Join-Path $sdkRoot 'bin/simple.exe')

    Invoke-Msi '/i' $spmMsi 'install-standalone-spm'
    Invoke-Msi '/x' $sdkNext 'uninstall-sdk'
    if ((Test-Path -LiteralPath $sdkRoot) -or (Test-Path -LiteralPath 'HKLM:\Software\Simple\SDK-msvc')) {
        throw 'SDK uninstall left its owned files or registration.'
    }
    Assert-Command 'spm.exe' (Join-Path $spmRoot 'bin/spm.exe')
    Invoke-Msi '/x' $spmMsi 'uninstall-standalone-spm'
    if ((Test-Path -LiteralPath $spmRoot) -or (Test-Path -LiteralPath 'HKLM:\Software\Simple\SPM') -or
        (Compare-Object @(Get-PathEntries $machinePath) @(Get-PathEntries ([Environment]::GetEnvironmentVariable('PATH', 'Machine'))) -SyncWindow 0)) {
        throw 'Uninstall left owned state or changed the original machine PATH.'
    }
    $result = 'PASS: Windows MSI install, repair, upgrade, downgrade refusal, coexistence and uninstall'
    $result | Set-Content -LiteralPath (Join-Path $evidence.FullName 'result.txt')
    Write-Output $result
} finally {
    for ($index = $packages.Count - 1; $index -ge 0; $index--) {
        try {
            Invoke-Msi '/x' $packages[$index] "cleanup-$index" @(0, 1605, 1614)
        } catch {
            Write-Warning $_.Exception.Message
        }
    }
    $resolved = (Resolve-Path -LiteralPath $work.FullName).Path
    $prefix = [IO.Path]::GetTempPath().TrimEnd('\') + '\simple-msi-lifecycle-'
    if (-not $resolved.StartsWith($prefix, [StringComparison]::OrdinalIgnoreCase)) {
        throw 'Refusing recursive cleanup outside the fixture directory.'
    }
    Remove-Item -LiteralPath $resolved -Recurse -Force
}
