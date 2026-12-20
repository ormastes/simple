# Requires the include directory from the official x86_64 Windows LLVM
# 23.1.2 SDK. Invoke with -SdkInclude or set SIMPLE_LLVM_COFF_SDK_INCLUDE.
param([string]$SdkInclude = $env:SIMPLE_LLVM_COFF_SDK_INCLUDE,
      [string]$Toolchain = "$env:ProgramFiles/LLVM")
$ErrorActionPreference = 'Stop'
if (!$SdkInclude -or !(Test-Path -LiteralPath "$SdkInclude/llvm-c/Core.h")) {
    throw 'Provide the official LLVM 23.1.2 Windows SDK include directory.'
}
$repo = (Resolve-Path "$PSScriptRoot/../..").Path
$SdkInclude = (Resolve-Path -LiteralPath $SdkInclude).Path
$manifest = [Collections.Generic.List[string]]::new()
foreach ($file in Get-ChildItem "$SdkInclude/llvm-c", "$SdkInclude/llvm/Config" -Recurse -File) {
    $relative = [IO.Path]::GetRelativePath($SdkInclude, $file.FullName).Replace('\','/')
    $manifest.Add("$relative $((Get-FileHash -LiteralPath $file.FullName).Hash)")
}
$manifest.Sort([StringComparer]::Ordinal)
$bytes = [Text.Encoding]::UTF8.GetBytes(($manifest -join "`n"))
if ([Convert]::ToHexString([Security.Cryptography.SHA256]::HashData($bytes)) -ne
    'EAC3E07828FAE83D7E41B1CF44E27C450D5990A7ECC800BBBB1CE39ACE0F085B') {
    throw 'Unexpected LLVM C and generated target SDK header tree.'
}
$work = New-TemporaryFile
Remove-Item -LiteralPath $work.FullName
$dir = New-Item -ItemType Directory -Path $work.FullName
Push-Location -LiteralPath $dir.FullName
try {
    Copy-Item -LiteralPath "$Toolchain/bin/LLVM-C.dll" -Destination .
    Copy-Item -LiteralPath "$Toolchain/lib/LLVM-C.lib" -Destination .
    if ((Get-FileHash LLVM-C.dll).Hash -ne '1AD575B3B309BA04D213EEAE1DB79539E9D04E27A62F3D534C565014CD1CBF07' -or
        (Get-FileHash LLVM-C.lib).Hash -ne 'F8B52031F1E5B547BB94C7EF7D6A0B00893BCDE5EA72CC7BC124AB934D2ACAD6') {
        throw 'Unexpected LLVM-C provider identity.'
    }
    & "$Toolchain/bin/clang.exe" -Werror -I $SdkInclude "$repo/src/runtime/providers/llvm/coff_object.c" "$repo/scripts/check/llvm_coff_object_control.c" LLVM-C.lib -o control.exe
    if ($LASTEXITCODE) { throw "C compilation failed ($LASTEXITCODE)" }
    & ./control.exe control.obj
    if ($LASTEXITCODE) { throw "Emitter control failed ($LASTEXITCODE)" }
    & "$Toolchain/bin/lld-link.exe" /entry:main /subsystem:console /nodefaultlib /out:linked.exe control.obj
    if ($LASTEXITCODE) { throw "Link failed ($LASTEXITCODE)" }
    & ./linked.exe
    if ($LASTEXITCODE -ne 42) { throw "Executable returned $LASTEXITCODE" }
    Write-Output 'LLVM typed COFF control passed'
} finally {
    Pop-Location
    foreach ($name in 'LLVM-C.dll','LLVM-C.lib','control.exe','control.obj','linked.exe') {
        $item = Join-Path $dir.FullName $name
        if (Test-Path -LiteralPath $item) { Remove-Item -LiteralPath $item }
    }
    [IO.Directory]::Delete($dir.FullName)
}
exit 0
