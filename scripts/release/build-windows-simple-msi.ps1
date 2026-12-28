# Builds an unsigned x64 Windows Installer candidate from a staged release payload.
[CmdletBinding()]
param(
    [Parameter(Mandatory)][ValidateSet('sdk-msvc', 'sdk-gnu', 'spm')][string]$Product,
    [Parameter(Mandatory)][ValidatePattern('^[0-9]{1,3}\.[0-9]{1,3}\.[0-9]{1,5}$')][string]$Version,
    [Parameter(Mandatory)][string]$Payload,
    [Parameter(Mandatory)][string]$Output,
    [string]$Wix = 'wix',
    [ValidateSet('', 'windows-x86_64', 'windows-x86_64-msvc')][string]$Platform = ''
)

Set-StrictMode -Version Latest
$ErrorActionPreference = 'Stop'
$parts = $Version.Split('.')
if ([int]$parts[0] -gt 255 -or [int]$parts[1] -gt 255 -or [int]$parts[2] -gt 65535) {
    throw "Version exceeds Windows Installer ProductVersion limits: $Version"
}
$Version = (($parts | ForEach-Object { [int]$_ }) -join '.')

function ConvertTo-WixAttribute([string]$Value) {
    if ($Value.Contains('$(') -or $Value.Contains('!(')) {
        throw "WiX expressions are not supported in payload names: $Value"
    }
    [Security.SecurityElement]::Escape($Value)
}

function Assert-X64Executable([string]$Path) {
    $item = Get-Item -LiteralPath $Path
    if ($item.PSIsContainer -or ($item.Attributes -band [IO.FileAttributes]::ReparsePoint)) {
        throw "Expected a regular x64 executable: $Path"
    }
    $reader = [IO.BinaryReader]::new([IO.File]::OpenRead($item.FullName))
    try {
        if ($reader.BaseStream.Length -lt 64 -or $reader.ReadUInt16() -ne 0x5A4D) {
            throw "Expected an x64 PE executable: $Path"
        }
        $reader.BaseStream.Position = 60
        $header = $reader.ReadUInt32()
        if ($header -lt 64 -or $header -gt ($reader.BaseStream.Length - 24)) {
            throw "Invalid PE header offset: $Path"
        }
        $reader.BaseStream.Position = $header
        if ($reader.ReadUInt32() -ne 0x4550 -or $reader.ReadUInt16() -ne 0x8664) {
            throw "Expected an x64 PE executable: $Path"
        }
        $reader.BaseStream.Position = $header + 22
        $characteristics = $reader.ReadUInt16()
        if (($characteristics -band 0x2002) -ne 2) {
            throw "Expected a launchable x64 PE executable: $Path"
        }
    } finally {
        $reader.Dispose()
    }
}

if ($Platform -ne '') {
    if ($Product -eq 'sdk-msvc' -and $Platform -ne 'windows-x86_64-msvc') {
        throw "Product sdk-msvc does not match Platform '$Platform'."
    }
    if ($Product -eq 'sdk-gnu' -and $Platform -ne 'windows-x86_64') {
        throw "Product sdk-gnu does not match Platform '$Platform'."
    }
}

$productName, $installName, $upgradeCode, $pathGuid = switch ($Product) {
    'sdk-msvc' { 'Simple SDK (x64 MSVC)', 'SDK-msvc', '40BA7449-8927-4A31-ADA4-9A5344772395', '51BF669F-ED77-4A59-8059-B43B96BB09FB' }
    'sdk-gnu' { 'Simple SDK (x64 GNU)', 'SDK-gnu', 'F93B28E1-7A34-497E-AD26-D5FF579AFA78', '22F677CA-EAA1-48B7-96CA-8A69E309582C' }
    'spm' {
        if ($Platform -eq 'windows-x86_64-msvc') {
            'Simple Package Manager (x64 MSVC)', 'SPM-MSVC', '7B8E4E2A-9D5F-4C61-B3A0-6E2F9A4D81C5', '9E4C7A1F-3B2D-4F86-A510-D8C3E6B29471'
        } else {
            'Simple Package Manager (x64)', 'SPM', '33E15105-4279-42DC-A483-852809355727', 'C602C0BD-1219-48E7-ACD4-20DE6A2B0F04'
        }
    }
}

# Rebuilding the same release retains its Windows Installer product identity.
$idHasher = [Security.Cryptography.SHA256]::Create()
try {
    $idBytes = $idHasher.ComputeHash([Text.Encoding]::UTF8.GetBytes("$upgradeCode/$Version"))
} finally {
    $idHasher.Dispose()
}
$idBytes[7] = ($idBytes[7] -band 15) -bor 128
$idBytes[8] = ($idBytes[8] -band 63) -bor 128
$productCode = [guid]::new([byte[]]$idBytes[0..15])

$outputPath = [IO.Path]::GetFullPath($Output)
if ([IO.Path]::GetExtension($outputPath) -ne '.msi' -or (Test-Path -LiteralPath $outputPath)) {
    throw 'Output must name a new .msi file.'
}
$payloadItem = Get-Item -LiteralPath $Payload
if ($payloadItem.Attributes -band [IO.FileAttributes]::ReparsePoint) {
    throw 'The payload root cannot be a reparse point.'
}
$lines = [Collections.Generic.List[string]]::new()
$componentRefs = [Collections.Generic.List[string]]::new()
$counts = @{ File = 0; Directory = 0 }

function Add-PayloadFile([IO.FileInfo]$File, [string]$Name) {
    $counts.File++
    $id = 'Payload' + $counts.File
    $source = ConvertTo-WixAttribute $File.FullName
    $target = ConvertTo-WixAttribute $Name
    $lines.Add(('<Component Id="{0}" Guid="*"><File Source="{1}" Name="{2}" KeyPath="yes" /></Component>' -f $id, $source, $target))
    $componentRefs.Add(('<ComponentRef Id="{0}" />' -f $id))
}

function Add-PayloadTree([IO.DirectoryInfo]$Directory, [bool]$Root) {
    foreach ($item in (Get-ChildItem -LiteralPath $Directory.FullName -Force | Sort-Object Name)) {
        if ($item.Attributes -band [IO.FileAttributes]::ReparsePoint) {
            throw "The payload cannot contain a reparse point: $($item.FullName)"
        }
        if ($item.PSIsContainer) {
            $counts.Directory++
            $id = if ($Root -and $item.Name -ieq 'bin') { 'INSTALLBIN' } else { 'PayloadDir' + $counts.Directory }
            $lines.Add(('<Directory Id="{0}" Name="{1}">' -f $id, (ConvertTo-WixAttribute $item.Name)))
            Add-PayloadTree $item $false
            $lines.Add('</Directory>')
        } else {
            Add-PayloadFile $item $item.Name
        }
    }
}

if ($Product -eq 'spm') {
    Assert-X64Executable $payloadItem.FullName
    $lines.Add('<Directory Id="INSTALLBIN" Name="bin">')
    Add-PayloadFile $payloadItem 'spm.exe'
    $siblingLibunwind = Join-Path $payloadItem.DirectoryName 'libunwind.dll'
    if (Test-Path -LiteralPath $siblingLibunwind -PathType Leaf) {
        $libunwindItem = Get-Item -LiteralPath $siblingLibunwind
        if ($libunwindItem.Attributes -band [IO.FileAttributes]::ReparsePoint) {
            throw "The payload cannot contain a reparse point: $($libunwindItem.FullName)"
        }
        Add-PayloadFile $libunwindItem 'libunwind.dll'
    } elseif ($Platform -ne 'windows-x86_64-msvc') {
        $spmText = [Text.Encoding]::ASCII.GetString([IO.File]::ReadAllBytes($payloadItem.FullName))
        if ($spmText.Contains('libunwind.dll')) {
            throw "SPM binary imports libunwind.dll, but sibling libunwind.dll is missing: $siblingLibunwind"
        }
    }
    $lines.Add('</Directory>')
} else {
    if (-not $payloadItem.PSIsContainer) {
        throw 'The SDK payload must be an extracted Simple SDK directory.'
    }
    if ($outputPath.StartsWith($payloadItem.FullName.TrimEnd('\') + '\', [StringComparison]::OrdinalIgnoreCase)) {
        throw 'Write the MSI outside the SDK payload directory.'
    }
    $inventory = Get-Content -LiteralPath (Join-Path $payloadItem.FullName 'SDK_INVENTORY.sdn') -Raw
    $resolvedPlatform = if ($Product -eq 'sdk-msvc') { 'windows-x86_64-msvc' } else { 'windows-x86_64' }
    if ($inventory -cnotmatch '(?m)^profile:[ \t]+sdk[ \t]*\r?$' -or
        $inventory -cnotmatch ('(?m)^platform:[ \t]+' + [regex]::Escape($resolvedPlatform) + '[ \t]*\r?$') -or
        $inventory -cnotmatch '(?m)^variant:[ \t]+release[ \t]*\r?$' -or
        $inventory -cnotmatch '(?m)^cap_compiler:[ \t]+bin/simple\.exe[ \t]*\r?$' -or
        $inventory -cnotmatch '(?m)^cap_spm:[ \t]+bin/spm\.exe[ \t]*\r?$') {
        throw "Expected a $resolvedPlatform release SDK with bin/simple.exe and standalone bin/spm.exe."
    }
    Assert-X64Executable (Join-Path $payloadItem.FullName 'bin/spm.exe')
    foreach ($tool in 'simple.exe', 'simple_build_runner.exe', 'simple_test_runner.exe') {
        Assert-X64Executable (Join-Path $payloadItem.FullName "bin/$tool")
    }
    Add-PayloadTree $payloadItem $true
}

$payloadXml = $lines -join [Environment]::NewLine
$featureXml = $componentRefs -join [Environment]::NewLine
$temp = New-Item -ItemType Directory -Path (Join-Path ([IO.Path]::GetTempPath()) ('simple-windows-msi-' + [guid]::NewGuid()))
try {
    $sourcePath = Join-Path $temp.FullName 'Package.wxs'
    $candidate = Join-Path $temp.FullName 'candidate.msi'
    @"
<Wix xmlns="http://wixtoolset.org/schemas/v4/wxs">
  <Package Name="$productName" Manufacturer="Simple" Version="$Version" ProductCode="$productCode" UpgradeCode="$upgradeCode" Language="1033" Scope="perMachine">
    <MajorUpgrade Schedule="afterInstallInitialize" DowngradeErrorMessage="A newer version of [ProductName] is already installed." />
    <MediaTemplate EmbedCab="yes" />
    <StandardDirectory Id="ProgramFiles64Folder">
      <Directory Id="SimpleProducts" Name="Simple">
        <Directory Id="INSTALLROOT" Name="$installName">
          $payloadXml
          <Component Id="CommandPath" Guid="$pathGuid">
            <RegistryValue Root="HKLM" Key="Software\Simple\$installName" Name="InstallRoot" Type="string" Value="[INSTALLROOT]" KeyPath="yes" />
            <Environment Id="AddCommandPath" Name="PATH" Value="[INSTALLBIN]" Action="set" Part="last" System="yes" />
          </Component>
        </Directory>
      </Directory>
    </StandardDirectory>
    <Feature Id="ProductFeature" Title="$productName" Level="1">
      <ComponentRef Id="CommandPath" />
      $featureXml
    </Feature>
  </Package>
</Wix>
"@ | Set-Content -LiteralPath $sourcePath -Encoding UTF8
    & $Wix build -arch x64 -o $candidate $sourcePath
    if ($LASTEXITCODE -ne 0 -or -not (Test-Path -LiteralPath $candidate -PathType Leaf)) {
        throw "WiX did not produce the $Product installer."
    }
    [IO.Directory]::CreateDirectory([IO.Path]::GetDirectoryName($outputPath)) | Out-Null
    [IO.File]::Copy($candidate, $outputPath)
    Write-Output "Built unsigned Windows Installer candidate $outputPath"
} finally {
    foreach ($file in (Get-ChildItem -LiteralPath $temp.FullName -File -Force)) {
        Remove-Item -LiteralPath $file.FullName
    }
    Remove-Item -LiteralPath $temp.FullName
}
