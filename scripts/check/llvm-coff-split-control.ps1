# Explicit Windows x64 diagnostic. Use the expanded official LLVM 23.1.2 x64
# Windows SDK and the upstream zlib/zstd source archives pinned by its release.
param([string]$Sdk = $env:SIMPLE_LLVM_SPLIT_SDK,
      [string]$Zlib = $env:SIMPLE_LLVM_SPLIT_ZLIB,
      [string]$Zstd = $env:SIMPLE_LLVM_SPLIT_ZSTD,
      [string]$Tools = "$env:ProgramFiles/LLVM/bin")
$ErrorActionPreference = 'Stop'
$PSNativeCommandUseErrorActionPreference = $true
$root = (Resolve-Path "$PSScriptRoot/../..").Path
$sdk = (Resolve-Path -LiteralPath $Sdk).Path
$zlib = (Resolve-Path -LiteralPath $Zlib).Path
$zstd = (Resolve-Path -LiteralPath $Zstd).Path
function Confirm-Hash($Path, $Digest) {
    if ((Get-FileHash -LiteralPath $Path).Hash -ne $Digest) { throw "Unexpected input: $Path" }
}
$tools = (Resolve-Path -LiteralPath $Tools).Path
$referenceTools = [ordered]@{
    'clang-cl.exe' = 'E7956E325BC32A1A96838A19A14C58A18916E710F202776C62F27C621EC79411'
    'clang.exe' = 'E7956E325BC32A1A96838A19A14C58A18916E710F202776C62F27C621EC79411'
    'lld-link.exe' = 'D29037DC2A9477EF8A28D28E3E087E7E8BC902B1744061B7B9B0915046A96418'
    'llvm-readobj.exe' = '719896E54D51129228AD3FF25935D7FBFB567B0192B3343502878C7F6A8CAF88'
}
foreach ($name in $referenceTools.Keys) {
    $path = Join-Path $tools $name
    Confirm-Hash $path $referenceTools[$name]
    Write-Output "$path SHA256 $($referenceTools[$name])"
}
Confirm-Hash "$sdk/bin/llvm-config.exe" '5979FCB812C5E3265FD3F6E517436C08CB2212811CD08252B88BE205013247E2'
Confirm-Hash "$sdk/bin/opt.exe" 'BEDE83CAABAAD9068BA4DC25F695282DBC7364EF2BBB0FE3B560CB70ECB333C5'
Confirm-Hash $zlib 'BB329A0A2CD0274D05519D61C667C062E06990D72E125EE2DFA8DE64F0119D16'
Confirm-Hash $zstd 'EB33E51F49A15E023950CD7825CA74A4A2B43DB8354825AC24FC1B7EE09E6FA3'
# --libnames avoids tokenizing paths containing spaces.
$libraries = @((& "$sdk/bin/llvm-config.exe" --libnames x86 irreader).Trim().Split(' ') |
    ForEach-Object { Join-Path "$sdk/lib" $_ })
$files = @(Get-ChildItem "$sdk/include/llvm", "$sdk/include/llvm-c" -Recurse -File) +
         @(Get-Item -LiteralPath $libraries)
$manifest = [Collections.Generic.List[string]]::new()
foreach ($file in $files) {
    $relative = [IO.Path]::GetRelativePath($sdk, $file.FullName).Replace('\','/')
    $manifest.Add("$relative $((Get-FileHash -LiteralPath $file.FullName).Hash)")
}
$manifest.Sort([StringComparer]::Ordinal)
$bytes = [Text.Encoding]::UTF8.GetBytes(($manifest -join "`n"))
if ([Convert]::ToHexString([Security.Cryptography.SHA256]::HashData($bytes)) -ne
    '200628A168C9530913F6541BC43D3823669969CE1E690F159FFAE3A8D28A1390') {
    throw 'Unexpected LLVM static SDK headers or libraries'
}
$dir = [IO.Directory]::CreateTempSubdirectory('simple-llvm-split-').FullName
Push-Location -LiteralPath $dir
try {
    & tar -xf $zlib
    & tar -xf $zstd --exclude '*/tests/*'
    $configure = @('-G','Visual Studio 17 2022','-A','x64','-DCMAKE_MSVC_RUNTIME_LIBRARY=MultiThreaded')
    & cmake -S zlib-1.3.2 -B zlib @configure -DZLIB_BUILD_TESTING=OFF -DZLIB_BUILD_SHARED=OFF -DZLIB_BUILD_STATIC=ON
    & cmake --build zlib --config Release --target zlibstatic --parallel 2
    & cmake -S zstd-1.5.7/build/cmake -B zstd @configure -DZSTD_USE_STATIC_RUNTIME=ON -DZSTD_BUILD_TESTS=OFF -DZSTD_BUILD_SHARED=OFF
    & cmake --build zstd --config Release --target libzstd_static --parallel 2
    $owner = Join-Path $root 'src/runtime/providers/llvm'
    & "$tools/clang-cl.exe" /nologo /c /MT "/I$sdk/include" "$owner/coff_object.c" /Foparser.obj
    & "$tools/clang-cl.exe" /nologo /c /MT /std:c++17 /GR- /EHs-c- "/I$sdk/include" "$owner/coff_split_object.cpp" /Foemitter.obj
    $linkInputs = @('parser.obj','emitter.obj') + $libraries + @(
        'zlib/Release/zs.lib','zstd/lib/Release/zstd_static.lib','psapi.lib','shell32.lib',
        'ole32.lib','uuid.lib','advapi32.lib','ws2_32.lib','ntdll.lib')
    & "$tools/lld-link.exe" /dll /out:provider.dll /export:simple_llvm_coff_split_object /export:simple_llvm_coff_free @linkInputs
    & "$tools/clang-cl.exe" /nologo /W4 /WX /MT /c "$owner/coff_static_provider.c" /Foregistration.obj
    & "$tools/clang-cl.exe" /nologo /W4 /WX /MT /c "$PSScriptRoot/llvm_coff_static_host.c" /Fohost.obj
    & "$tools/lld-link.exe" /subsystem:console /out:static-host.exe host.obj registration.obj @linkInputs
    # Exercise the real native packed-array ABI without building the rest of
    # the compiler. Internalization keeps the three runtime functions and all
    # of their reachable helpers and globals.
    & "$tools/clang.exe" -O1 -flto -D_CRT_SECURE_NO_WARNINGS -c "$root/src/runtime/runtime_native.c" -o runtime.bc
    & "$sdk/bin/opt.exe" '-passes=internalize,globaldce' '-internalize-public-api-list=rt_bytes_from_raw,rt_array_data_ptr,rt_array_len_safe' runtime.bc -o packed.bc
    & "$tools/clang.exe" -O1 -c packed.bc -o packed.obj
    $bridge = "$root/src/runtime/runtime_backend_plugin.c"
    & "$tools/clang.exe" -O1 -ffunction-sections -fdata-sections -c $bridge -o absent.obj
    & "$tools/clang.exe" -O1 -ffunction-sections -fdata-sections -DSIMPLE_STATIC_LLVM_COFF_V1=1 -c $bridge -o composed.obj
    & "$tools/clang.exe" -Werror -c "$PSScriptRoot/llvm_coff_boxed_host.c" -o boxed-host.obj
    $boxedLink = @('/subsystem:console','/defaultlib:libcmt','/defaultlib:oldnames','/opt:ref','packed.obj','boxed-host.obj')
    & "$tools/lld-link.exe" /out:absent.exe absent.obj @boxedLink
    & ./absent.exe --unavailable
    & "$tools/lld-link.exe" /out:composed.exe composed.obj registration.obj @boxedLink @linkInputs
    & python "$PSScriptRoot/llvm_coff_section_parity.py" provider.dll $tools --static-host ./static-host.exe --boxed-host ./composed.exe
} finally {
    Pop-Location
    $parent = [IO.Path]::GetDirectoryName($dir)
    if ([IO.Path]::TrimEndingDirectorySeparator($parent) -eq [IO.Path]::TrimEndingDirectorySeparator([IO.Path]::GetTempPath()) -and
        [IO.Path]::GetFileName($dir).StartsWith('simple-llvm-split-')) {
        Remove-Item -LiteralPath $dir -Recurse -Force
    }
}
