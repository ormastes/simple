$ErrorActionPreference = 'Stop'
Set-StrictMode -Version Latest
. (Join-Path $PSScriptRoot 'verify-windows-p4-installed-inputs.ps1')

function Test-Refusal([scriptblock] $Action, [string] $Expected) {
    try {
        & $Action
    } catch {
        if ($_.Exception.Message -notmatch $Expected) { throw }
        return
    }
    throw "Expected refusal: $Expected"
}

$temp = Get-PhysicalPath ([IO.Path]::GetTempPath())
$work = [IO.Directory]::CreateTempSubdirectory('p4-input-replay.').FullName
try {
    $roster = @()
    $ordered = @()
    $actual = [ordered]@{}
    $files = @()
    $index = 0
    foreach ($role in @('INCLUDE','INCLUDE','LIB','CLANG_RESOURCE_INCLUDE')) {
        $index += 1
        $id = 'root-{0:d2}' -f $index
        $directory = Join-Path $work $id
        [void][IO.Directory]::CreateDirectory($directory)
        $file = Join-Path $directory 'input.h'
        [IO.File]::WriteAllText($file, $id)
        $files += $file
        $data = [IO.File]::ReadAllBytes($file)
        $hash = Get-BytesDigest $data
        $attrs = [int][IO.File]::GetAttributes($file)
        $rows = (@($hash,$data.Length,$attrs,'input.h') -join [char]9) + [char]10
        $tsv = "$id.tsv"
        [IO.File]::WriteAllText((Join-Path $work $tsv), $rows)
        $roster += @{ inventory_id=$id; root=$directory; file=$tsv; file_count=1
            bytes=$data.Length; sha256=(Get-BytesDigest ([Text.Encoding]::UTF8.GetBytes($rows))) }
        $rank = if ($actual.Contains($role)) { 2 } else { 1 }
        $ordered += @{ role=$role; position=$rank; present=$true; normalized=$directory
            scope='hashed-native-root'; inventory_id=$id }
        $actual[$role] = if ($rank -eq 1) { $directory } else { $actual[$role] + ';' + $directory }
    }
    $actual.LIBPATH = $actual.LIB
    $ordered += @{ role='LIBPATH'; position=1; present=$true; normalized=$actual.LIB
        scope='alias-of-hashed-root'; inventory_id='root-03' }
    $manifest = @{ captured_roots=$roster; search_order=$ordered }

    Test-OrderedRoots $manifest $work $actual
    $reversed = [ordered]@{}
    foreach ($key in $actual.Keys) { $reversed[$key] = $actual[$key] }
    $reversed.INCLUDE = ($actual.INCLUDE.Split(';')[1,0] -join ';')
    Test-Refusal { Test-OrderedRoots $manifest $work $reversed } 'Ordered INCLUDE root differs'
    [IO.File]::WriteAllText($files[0], 'stale')
    Test-Refusal { Test-OrderedRoots $manifest $work $actual } 'Installed input changed'
    [IO.File]::Delete($files[0])
    Test-Refusal { Test-OrderedRoots $manifest $work $actual } 'Missing installed input'
    [IO.File]::WriteAllText($files[0], 'root-01')
    $extra = Join-Path ([IO.Path]::GetDirectoryName($files[0])) 'undeclared.h'
    [IO.File]::WriteAllText($extra, 'foreign')
    Test-Refusal { Test-OrderedRoots $manifest $work $actual } 'Unexpected installed input'
    [IO.File]::Delete($extra)
    $firstInventory = Join-Path $work 'root-01.tsv'
    [IO.File]::AppendAllText($firstInventory, 'unexpected')
    Test-Refusal { Test-OrderedRoots $manifest $work $actual } 'Pinned evidence changed'

    $sha = 'a' * 64
    $before = Get-ReceiptFields 'before' $sha $actual ''
    $after = Get-ReceiptFields 'after' $sha $actual ('b' * 64)
    Test-ReceiptPair $before $after
    $drift = Get-ReceiptFields 'after' $sha $reversed ('b' * 64)
    Test-Refusal { Test-ReceiptPair $before $drift } 'ordered_environment_sha256'
    if ($after.implicit_clang_runtime -cne 'unverified-missing-per-product-link-reproduce') {
        throw 'Installed-root match cannot identify a selected Clang runtime'
    }
    Write-Output 'PASS installed-input replay with physical byte/order/receipt refusal controls'
} finally {
    $resolved = Get-PhysicalPath $work
    if ([IO.Path]::GetDirectoryName($resolved).TrimEnd('\') -ne $temp.TrimEnd('\') -or
        [IO.Path]::GetFileName($resolved) -notlike 'p4-input-replay.*') { throw 'Unsafe test cleanup root' }
    [IO.Directory]::Delete($resolved, $true)
}
