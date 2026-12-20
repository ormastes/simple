[CmdletBinding()]
param([string]$Wix = 'wix')

Set-StrictMode -Version Latest
$ErrorActionPreference = 'Stop'
$producer = Join-Path $PSScriptRoot 'build-windows-simple-msi.ps1'
$source = Join-Path $env:SystemRoot 'System32/whoami.exe'
$root = New-Item -ItemType Directory -Path (Join-Path ([IO.Path]::GetTempPath()) ('simple-msi-test-' + [guid]::NewGuid()))
try {
    $payload = Join-Path $root.FullName 'SDK input'
    [IO.Directory]::CreateDirectory((Join-Path $payload 'bin')) | Out-Null
    [IO.Directory]::CreateDirectory((Join-Path $payload 'src/lib/fixture')) | Out-Null
    'release fixture' | Set-Content -LiteralPath (Join-Path $payload 'src/lib/fixture/resource.txt')
    foreach ($name in 'spm', 'simple', 'simple_build_runner', 'simple_test_runner') {
        Copy-Item -LiteralPath $source -Destination (Join-Path $payload "bin/$name.exe")
    }
    $inventoryPath = Join-Path $payload 'SDK_INVENTORY.sdn'
    $formats = [ordered]@{ spm = ''; 'sdk-msvc' = 'windows-x86_64-msvc'; 'sdk-gnu' = 'windows-x86_64' }
    foreach ($product in $formats.Keys) {
        $inputPath = $source
        if ($product -ne 'spm') {
            @"
profile: sdk
platform: $($formats[$product])
variant: release
cap_compiler: bin/simple.exe
cap_spm: bin/spm.exe
"@ | Set-Content -LiteralPath $inventoryPath
            $inputPath = $payload
        }

        $output = Join-Path $root.FullName "$product.msi"
        & $producer -Product $product -Version 34.12.8 -Payload $inputPath -Output $output -Wix $Wix
        $stage = Join-Path $root.FullName "$product admin image"
        $log = Join-Path $root.FullName "$product.log"
        $extract = Start-Process -FilePath msiexec.exe -ArgumentList "/a ""$output"" /qn TARGETDIR=""$stage"" /L*v ""$log""" -WindowStyle Hidden -PassThru -Wait
        if ($extract.ExitCode -ne 0) {
            throw "Windows Installer administrative extraction of $product failed: $($extract.ExitCode)"
        }
        $installed = @(Get-ChildItem -LiteralPath $stage -Recurse -File)
        $spm = @($installed | Where-Object { $_.Name -eq 'spm.exe' })
        if ($spm.Count -ne 1 -or (Get-FileHash -LiteralPath $spm[0].FullName).Hash -ne (Get-FileHash -LiteralPath $source).Hash) {
            throw "Windows Installer did not extract the matching $product spm.exe payload."
        }
        if ($product -ne 'spm') {
            $compiler = @($installed | Where-Object { $_.Name -eq 'simple.exe' })
            $resource = @($installed | Where-Object { $_.Name -eq 'resource.txt' })
            if ($compiler.Count -ne 1 -or $resource.Count -ne 1 -or
                (Get-Content -LiteralPath $resource[0].FullName) -ne 'release fixture') {
                throw "Windows Installer did not preserve the $product compiler and resource."
            }
        }
        Write-Output "PASS: Windows Installer extracted $product fixture bytes"
    }
    $unexpected = Join-Path $root.FullName 'unexpected.msi'
    try {
        & $producer -Product sdk-msvc -Version 34.12.8 -Payload $payload -Output $unexpected -Wix $Wix
        throw 'The producer did not reject mismatched SDK ABI.'
    } catch {
        if ($_.Exception.Message -notlike 'Expected a windows-x86_64-msvc release SDK*') { throw }
    }
    if (Test-Path -LiteralPath $unexpected) { throw 'SDK ABI refusal left an MSI.' }
    Write-Output 'PASS: mismatched SDK ABI was rejected before producing an MSI'
} finally {
    $resolvedRoot = (Resolve-Path -LiteralPath $root.FullName).Path
    $tempPrefix = [IO.Path]::GetTempPath().TrimEnd('\') + '\simple-msi-test-'
    if (-not $resolvedRoot.StartsWith($tempPrefix, [StringComparison]::OrdinalIgnoreCase)) {
        throw "Refusing cleanup outside the installer fixture directory: $resolvedRoot"
    }
    Remove-Item -LiteralPath $resolvedRoot -Recurse -Force
}
