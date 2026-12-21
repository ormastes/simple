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

function Copy-Ordered($Source, [string[]] $OmitKeys = @()) {
    $copy = [ordered]@{}
    foreach ($key in $Source.Keys) {
        if ($key -notin $OmitKeys) { $copy[$key] = $Source[$key] }
    }
    return $copy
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
    $driveRoot = [IO.Path]::GetPathRoot($temp)
    if ((Get-PhysicalPath $driveRoot) -cne $driveRoot) { throw 'Drive root must remain trailing-slash normalized' }
    $firstDir = [IO.Path]::GetDirectoryName($files[0])
    if ((Get-PhysicalPath ($firstDir + '\')) -cne (Get-PhysicalPath $firstDir)) {
        throw 'Trailing backslash must normalize for non-root paths'
    }
    $managedDir = Join-Path $work 'managed-ref'
    [void][IO.Directory]::CreateDirectory($managedDir)
    $managedActual = Copy-Ordered $actual
    $managedActual.LIBPATH = $actual.LIB + ';' + $managedDir
    $managedEntry = @{ role='LIBPATH'; position=2; present=$true; normalized=$managedDir
        scope='observed-only-managed-reference-root'; inventory_id=$null }
    Test-OrderedRoots @{ captured_roots=$roster; search_order=($ordered + $managedEntry) } $work $managedActual
    $managedEntry.inventory_id = 'root-03'
    Test-Refusal {
        Test-OrderedRoots @{ captured_roots=$roster; search_order=($ordered + $managedEntry) } $work $managedActual
    } 'Managed LIBPATH root claims byte authority'

    $toolFile = Join-Path $work 'clang-cl.exe'
    $otherTool = Join-Path $work 'other.exe'
    $toolBytes = [Text.Encoding]::UTF8.GetBytes('tool-bytes')
    $toolSha = Get-BytesDigest $toolBytes
    [IO.File]::WriteAllBytes($toolFile, $toolBytes)
    [IO.File]::WriteAllBytes($otherTool, $toolBytes)
    $toolRole = @{ role='clang_cl'; path=$toolFile; sha256=$toolSha; bytes=$toolBytes.Length }
    Test-Tool $toolFile $toolRole
    Test-Refusal {
        Test-Tool $toolFile @{ role='clang_cl'; path=$otherTool; sha256=$toolSha; bytes=$toolBytes.Length }
    } 'Installed tool role differs: clang_cl'
    Test-Refusal {
        Test-Tool $toolFile @{ role='clang_cl'; path=$toolFile; sha256=('0' * 64); bytes=$toolBytes.Length }
    } 'Installed tool role differs: clang_cl'
    Test-Refusal {
        Test-Tool $toolFile @{ role='clang_cl'; path=$toolFile; sha256=$toolSha; bytes=($toolBytes.Length + 1) }
    } 'Installed tool role differs: clang_cl'

    $badRootDir = Join-Path $work 'root-05'
    [void][IO.Directory]::CreateDirectory($badRootDir)
    $badRootFile = Join-Path $badRootDir 'input.h'
    [IO.File]::WriteAllText($badRootFile, 'root-05')
    $badRootData = [IO.File]::ReadAllBytes($badRootFile)
    $badRootHash = Get-BytesDigest $badRootData
    $badRootAttrs = [int][IO.File]::GetAttributes($badRootFile)
    $badTsvPath = Join-Path $work 'root-05.tsv'
    Test-Refusal {
        Test-Root @{ inventory_id='../root-05'; root=$badRootDir; file='../root-05.tsv'; file_count=1
            bytes=$badRootData.Length; sha256=('0' * 64) } $work
    } 'Unsafe inventory filename'
    Test-Refusal {
        Test-Root @{ inventory_id='root-05'; root=$badRootDir; file='other.tsv'; file_count=1
            bytes=$badRootData.Length; sha256=('0' * 64) } $work
    } 'Unsafe inventory filename'
    $traversalRows = (@($badRootHash, $badRootData.Length, $badRootAttrs, '../escape.h') -join [char]9) + [char]10
    [IO.File]::WriteAllText($badTsvPath, $traversalRows)
    Test-Refusal {
        Test-Root @{ inventory_id='root-05'; root=$badRootDir; file='root-05.tsv'; file_count=1
            bytes=$badRootData.Length; sha256=(Get-BytesDigest ([Text.Encoding]::UTF8.GetBytes($traversalRows))) } $work
    } 'Invalid file roster in root-05.tsv'
    $collisionRows = ((@($badRootHash, $badRootData.Length, $badRootAttrs, 'input.h') -join [char]9) + [char]10) +
        ((@($badRootHash, $badRootData.Length, $badRootAttrs, 'INPUT.h') -join [char]9) + [char]10)
    [IO.File]::WriteAllText($badTsvPath, $collisionRows)
    Test-Refusal {
        Test-Root @{ inventory_id='root-05'; root=$badRootDir; file='root-05.tsv'; file_count=2
            bytes=($badRootData.Length * 2); sha256=(Get-BytesDigest ([Text.Encoding]::UTF8.GetBytes($collisionRows))) } $work
    } 'Invalid file roster in root-05.tsv'
    $caseMismatchRows = (@($badRootHash, $badRootData.Length, $badRootAttrs, 'INPUT.H') -join [char]9) + [char]10
    [IO.File]::WriteAllText($badTsvPath, $caseMismatchRows)
    Test-Refusal {
        Test-Root @{ inventory_id='root-05'; root=$badRootDir; file='root-05.tsv'; file_count=1
            bytes=$badRootData.Length; sha256=(Get-BytesDigest ([Text.Encoding]::UTF8.GetBytes($caseMismatchRows))) } $work
    } 'Installed input changed'

    $reversed = Copy-Ordered $actual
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
    $receiptPath = Join-Path $work 'installed-inputs.before.sdn'
    $pendingPath = $receiptPath + '.pending'
    Write-FlatReceipt $receiptPath $before
    if (Test-Path -LiteralPath $pendingPath) { throw 'Pending receipt file must be removed after publish' }
    $originalReceiptText = [IO.File]::ReadAllText($receiptPath)
    $roundTripped = Read-FlatRecord $originalReceiptText
    if (-not $roundTripped.Contains('before_receipt_sha256') -or $null -ne $roundTripped.before_receipt_sha256 -or
        $roundTripped.position -cne 'before' -or $roundTripped.observation_manifest_sha256 -cne $sha) {
        throw 'Read-FlatRecord round-trip failed'
    }
    Test-ReceiptPair $roundTripped $after
    Test-Refusal { Write-FlatReceipt $receiptPath $after } 'already exists'
    if (Test-Path -LiteralPath $pendingPath) { throw 'Pending receipt file must be removed after EEXIST refusal' }
    if ([IO.File]::ReadAllText($receiptPath) -cne $originalReceiptText) {
        throw 'EEXIST refusal must preserve existing receipt'
    }
    Test-Refusal {
        Read-FlatRecord ('position: "before"' + [char]10 + 'position: "after"')
    } 'Invalid or duplicate input evidence field'
    Test-Refusal { Read-FlatRecord 'BadKey: "value"' } 'Invalid or duplicate input evidence field'
    Test-Refusal { Read-FlatRecord 'no_colon_here' } 'Invalid or duplicate input evidence field'
    Test-Refusal { Read-FlatRecord 'missing_value: ' } 'Invalid or duplicate input evidence field'

    Test-Refusal { Test-ReceiptPair $after $before } 'Invalid installed-input receipt pair'
    $beforeWithHash = Copy-Ordered $before
    $beforeWithHash.before_receipt_sha256 = 'c' * 64
    Test-Refusal { Test-ReceiptPair $beforeWithHash $after } 'Invalid installed-input receipt pair'
    $afterBadHash = Copy-Ordered $after
    $afterBadHash.before_receipt_sha256 = 'not-a-sha'
    Test-Refusal { Test-ReceiptPair $before $afterBadHash } 'Invalid installed-input receipt pair'
    $beforeMissingKey = Copy-Ordered $before @('before_receipt_sha256')
    Test-Refusal { Test-ReceiptPair $beforeMissingKey $after } 'Invalid installed-input receipt pair'
    $mismatchedManifest = Get-ReceiptFields 'after' ('d' * 64) $actual ('b' * 64)
    Test-Refusal { Test-ReceiptPair $before $mismatchedManifest } 'observation_manifest_sha256'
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
