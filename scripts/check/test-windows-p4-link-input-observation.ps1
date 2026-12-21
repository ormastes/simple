param([string] $RetainedExperiment = '', [switch] $StockReceiptOnly)
$ErrorActionPreference = 'Stop'
Set-StrictMode -Version Latest
. (Join-Path $PSScriptRoot 'observe-windows-p4-link-inputs.ps1')

function Require([bool] $Condition, [string] $Reason) {
    if (!$Condition) { throw $Reason }
}
function Test-Refusal([scriptblock] $Action, [string] $Message) {
    try { & $Action } catch {
        if ($_.Exception.Message -notmatch $Message) { throw }
        return
    }
    throw "Missing refusal: $Message"
}
function Copy-Ordered($Source, [string[]] $OmitKeys = @()) {
    $copy = [ordered]@{}
    foreach ($key in $Source.Keys) {
        if ($key -cnotin $OmitKeys) { $copy[$key] = $Source[$key] }
    }
    return $copy
}
function ConvertTo-ArchiveEntryName([string] $Stem, [string] $WindowsPath) {
    if ($WindowsPath -match '^([A-Za-z]):[\\/](.+)$') {
        $drive = $Matches[1]
        $rel = $Matches[2]
        return $Stem + '/' + $drive + '/' + $rel.Replace('\','/')
    }
    throw "Expected drive-absolute Windows path: $WindowsPath"
}
function New-TestArchive([string] $Path, [object[]] $Entries,
    [System.Formats.Tar.TarEntryFormat] $Format = [System.Formats.Tar.TarEntryFormat]::Pax) {
    $file = [IO.File]::Open($Path, 'Create', 'Write', 'None')
    $writer = $null
    try {
        $writer = [System.Formats.Tar.TarWriter]::new($file, $Format, $true)
        foreach ($spec in $Entries) {
            $kind = if ($spec.Contains('kind')) { $spec.kind } else { 'regular' }
            switch ($kind) {
                'regular' {
                    $entry = [System.Formats.Tar.PaxTarEntry]::new([System.Formats.Tar.TarEntryType]::RegularFile, $spec.name)
                    if ($spec.Contains('bytes') -and $null -ne $spec.bytes) {
                        $ms = [IO.MemoryStream]::new([byte[]]$spec.bytes)
                        try {
                            $entry.DataStream = $ms
                            $writer.WriteEntry($entry)
                        } finally {
                            $ms.Dispose()
                        }
                    } else {
                        $writer.WriteEntry($entry)
                    }
                }
                'v7regular' {
                    $entry = [System.Formats.Tar.V7TarEntry]::new([System.Formats.Tar.TarEntryType]::V7RegularFile, $spec.name)
                    $ms = [IO.MemoryStream]::new([byte[]]$spec.bytes)
                    try {
                        $entry.DataStream = $ms
                        $writer.WriteEntry($entry)
                    } finally {
                        $ms.Dispose()
                    }
                }
                'symlink' {
                    $entry = [System.Formats.Tar.PaxTarEntry]::new([System.Formats.Tar.TarEntryType]::SymbolicLink, $spec.name)
                    $entry.LinkName = $spec.link_name
                    $writer.WriteEntry($entry)
                }
                'hardlink' {
                    $entry = [System.Formats.Tar.PaxTarEntry]::new([System.Formats.Tar.TarEntryType]::HardLink, $spec.name)
                    $entry.LinkName = $spec.link_name
                    $writer.WriteEntry($entry)
                }
                'fifo' {
                    $entry = [System.Formats.Tar.PaxTarEntry]::new([System.Formats.Tar.TarEntryType]::Fifo, $spec.name)
                    $writer.WriteEntry($entry)
                }
                default { throw "Unsupported test archive entry kind: $kind" }
            }
        }
    } finally {
        if ($writer) { $writer.Dispose() }
        $file.Dispose()
    }
    return (Get-FileDigest $Path)
}

if ($StockReceiptOnly -and !$RetainedExperiment) {
    throw 'Use -StockReceiptOnly only with -RetainedExperiment'
}

$temp = Get-PhysicalPath ([IO.Path]::GetTempPath())
$fixture = [IO.Directory]::CreateTempSubdirectory('p4-link-observation.').FullName
try {
    if ($RetainedExperiment) {
        $experiment = Get-PhysicalPath $RetainedExperiment
        $verifiedSha = 'aa45883bfb086002064344a88d5c2046f1ef7af118609f8b9e331ec3d9b481b9'
        $verified = Read-FlatRecord (Read-PinnedText (Join-Path $experiment 'verification/verified.sdn') $verifiedSha)
        Require ($verified.observation.case_receipts.Count -eq 2) 'Expected both reviewed standalone selectors'
        $capsuleCaseSha = 'e75759d3c863292bfbccd22a970b9830d8c1774ef31b34da2f95733a25801cf1'
        $capsuleCase = (Read-FlatRecord (Read-PinnedText (Join-Path $experiment 'verification/left.sdn') $capsuleCaseSha)).observation
        $capsuleRoot = Join-Path $fixture 'capsule'
        [void][IO.Directory]::CreateDirectory($capsuleRoot)
        $retainedRoot = Join-Path $experiment 'observation/left-first'
        foreach ($name in @('probe.tar','probe.dll')) {
            [IO.File]::Copy((Join-Path $retainedRoot $name),(Join-Path $capsuleRoot $name))
        }
        [IO.File]::Copy((Join-Path $retainedRoot 'probe.map'),(Join-Path $capsuleRoot 'probe.tar.map'))
        $archive = Join-Path $capsuleRoot 'probe.tar'
        $product = Join-Path $capsuleRoot 'probe.dll'
        $receiptFile = Join-Path $capsuleRoot 'probe.tar.receipt'
        $linkerSha = $capsuleCase.linker_sha256
        $template = 'simple-native-link-reproduce-v1\narchive_sha256={0}\noutput_sha256={1}\nlinker_sha256={2}\nmap_sha256={3}\n'
        $receipt = $template.Replace('\n',[string][char]10) -f
            $capsuleCase.tar_sha256, $capsuleCase.dll_sha256, $linkerSha, $capsuleCase.map_sha256
        [IO.File]::WriteAllText($receiptFile,$receipt)
        $capsule = @{
            archive='probe.tar'; map='probe.tar.map'; receipt='probe.tar.receipt'
            archive_sha256=$capsuleCase.tar_sha256; map_sha256=$capsuleCase.map_sha256
            output_sha256=$capsuleCase.dll_sha256; linker_sha256=$linkerSha
            receipt_sha256=(Get-FileDigest $receiptFile)
        }
        $capsulePath = Read-StockCapsule $capsule 'probe' $capsuleRoot $product $capsuleCase.dll_sha256 $linkerSha
        Require ($capsulePath -ceq $archive) 'Valid stock receipt failed to identify the immutable retained archive'
        Require ((Get-FileDigest $archive) -ceq $capsuleCase.tar_sha256) 'Fixture changed the retained archive bytes'
        Test-Refusal {
            Read-StockCapsule $capsule 'probe' $capsuleRoot $product $capsuleCase.dll_sha256 ('b' * 64)
        } 'Wrong stock link capsule role'
        [IO.File]::WriteAllText($receiptFile,$receipt.Replace($linkerSha,('b' * 64)))
        $capsule.receipt_sha256 = Get-FileDigest $receiptFile
        Test-Refusal {
            Read-StockCapsule $capsule 'probe' $capsuleRoot $product $capsuleCase.dll_sha256 $linkerSha
        } 'Stock link capsule receipt differs'
        if ($StockReceiptOnly) {
            Write-Output 'PASS stock receipt accepts exact retained capsule and refuses linker provenance and receipt mismatches'
            return
        }
        $selected = @{}
        $roots = @()
        $orders = @()
        $index = 0
        foreach ($record in $verified.observation.case_receipts) {
            $case = (Read-FlatRecord (Read-PinnedText (Join-Path $experiment "verification/$($record.side).sdn") $record.sha256)).observation
            $selected[$record.side] = $case
            $index++
            $id = 'root-{0:d2}' -f $index
            $dir = [IO.Path]::GetDirectoryName($case.selected_path)
            $lib = [IO.FileInfo]::new($case.selected_path)
            $line = (@($case.selected_library_sha256,$lib.Length,32,'same.lib') -join [char]9) + [char]10
            $file = Join-Path $fixture "$id.tsv"
            [IO.File]::WriteAllText($file,$line)
            $roots += @{ inventory_id=$id; root=$dir; file="$id.tsv"; sha256=(Get-FileDigest $file)
                file_count=[long]1; bytes=[long]$lib.Length }
            $orders += @{ role='LIB'; position=[long]$index; present=$true; scope='hashed-native-root'
                inventory_id=$id; normalized=$dir }
        }
        $manifest = @{ schema='local-observed-windows-native-inputs-v1'; fixture='standalone only'
            status='observed-only'; admission='independent-approval-required'; target='x86_64-pc-windows-msvc'
            captured_roots=$roots; search_order=$orders
            tsv_columns=@('sha256','bytes','windows_file_attributes_decimal','root_relative_path') }
        $known = Get-ObservedLibraryRows $manifest $fixture
        foreach ($side in @('left','right')) {
            $case = $selected[$side]
            $archive = Join-Path $experiment "observation/$side-first/probe.tar"
            $found = Observe-ArchiveLibraries $archive $case.tar_sha256 'probe' $known
            Require ($found.Count -eq 1 -and $found[0].entry -ceq $case.tar_entry -and
                $found[0].path -ceq $case.selected_path -and $found[0].sha256 -ceq $case.selected_library_sha256 -and
                $found[0].status -ceq 'matches-observed-installed-library') "Actual retained $side TAR selection differs"
        }
        $leftCase = $selected.left
        $leftArchive = Join-Path $experiment 'observation/left-first/probe.tar'
        $unknown = Observe-ArchiveLibraries $leftArchive $leftCase.tar_sha256 'probe' @{}
        Require ($unknown[0].status -ceq 'unverified-outside-observed-lib-inventory') 'Unobserved library was credited'
        $wrong = Observe-ArchiveLibraries $leftArchive $leftCase.tar_sha256 'unexpected-root' $known
        Require ($wrong[0].status -ceq 'unverified-path-encoding' -and $null -eq $wrong[0].path) 'Unsupported TAR path was inferred'
        $known[$leftCase.selected_path].sha256 = 'a' * 64
        $mismatch = Observe-ArchiveLibraries $leftArchive $leftCase.tar_sha256 'probe' $known
        Require ($mismatch[0].status -ceq 'unverified-observation-byte-mismatch') 'Different same-name bytes passed'
        Test-Refusal { Observe-ArchiveLibraries $leftArchive ('b' * 64) 'probe' $known } 'Pinned linker archive changed'
        [IO.File]::AppendAllText((Join-Path $fixture 'root-01.tsv'),'changed')
        Test-Refusal { Get-ObservedLibraryRows $manifest $fixture } 'Pinned evidence changed'
    }

    # Self-contained synthetic tests (no external retained experiment required).
    $synRoot = Join-Path $fixture 'synthetic'
    $libDirA = Join-Path $synRoot 'lib-a'
    $libDirB = Join-Path $synRoot 'lib-b'
    $obsDir = Join-Path $synRoot 'obs'
    $capDir = Join-Path $synRoot 'capsule'
    foreach ($d in @($libDirA, $libDirB, $obsDir, $capDir)) { [void][IO.Directory]::CreateDirectory($d) }

    $libABytes = [Text.Encoding]::UTF8.GetBytes("!<arch>`nfake-lib-a")
    $libBBytes = [Text.Encoding]::UTF8.GetBytes("!<arch>`nfake-lib-b")
    $libASha = Get-BytesDigest $libABytes
    $libBSha = Get-BytesDigest $libBBytes
    $libAPath = [IO.Path]::GetFullPath((Join-Path $libDirA 'same.lib'))
    $libBPath = [IO.Path]::GetFullPath((Join-Path $libDirB 'other.lib'))
    $libAEntry = ConvertTo-ArchiveEntryName 'probe' $libAPath
    $libBEntry = ConvertTo-ArchiveEntryName 'probe' $libBPath

    $tsvA = (@($libASha, [long]$libABytes.Length, 32, 'same.lib') -join [char]9) + [char]10
    $tsvB = (@($libBSha, [long]$libBBytes.Length, 32, 'other.lib') -join [char]9) + [char]10
    $tsvAPath = Join-Path $obsDir 'root-01.tsv'
    $tsvBPath = Join-Path $obsDir 'root-02.tsv'
    [IO.File]::WriteAllText($tsvAPath, $tsvA)
    [IO.File]::WriteAllText($tsvBPath, $tsvB)

    $validManifest = @{
        schema='local-observed-windows-native-inputs-v1'
        status='observed-only'
        admission='independent-approval-required'
        target='x86_64-pc-windows-msvc'
        tsv_columns=@('sha256','bytes','windows_file_attributes_decimal','root_relative_path')
        captured_roots=@(
            @{ inventory_id='root-01'; root=$libDirA; file='root-01.tsv'; sha256=(Get-FileDigest $tsvAPath); file_count=[long]1; bytes=[long]$libABytes.Length },
            @{ inventory_id='root-02'; root=$libDirB; file='root-02.tsv'; sha256=(Get-FileDigest $tsvBPath); file_count=[long]1; bytes=[long]$libBBytes.Length }
        )
        search_order=@(
            @{ role='LIB'; position=[long]1; present=$true; scope='hashed-native-root'; inventory_id='root-01'; normalized=$libDirA },
            @{ role='LIB'; position=[long]2; present=$true; scope='hashed-native-root'; inventory_id='root-02'; normalized=$libDirB }
        )
    }
    $synKnown = Get-ObservedLibraryRows $validManifest $obsDir
    Require ($synKnown.Count -eq 2 -and $synKnown.ContainsKey($libAPath) -and $synKnown.ContainsKey($libBPath)) 'Synthetic inventory load failed'

    # alias-of-hashed-root sharing the same inventory_id must succeed without ambiguous-path error.
    $aliasManifest = Copy-Ordered $validManifest
    $aliasManifest.search_order = @(
        @{ role='LIB'; position=[long]1; present=$true; scope='hashed-native-root'; inventory_id='root-01'; normalized=$libDirA },
        @{ role='LIB'; position=[long]2; present=$true; scope='alias-of-hashed-root'; inventory_id='root-01'; normalized=$libDirA },
        @{ role='LIB'; position=[long]3; present=$true; scope='hashed-native-root'; inventory_id='root-02'; normalized=$libDirB }
    )
    $aliasKnown = Get-ObservedLibraryRows $aliasManifest $obsDir
    Require ($aliasKnown.Count -eq 2) 'Alias LIB root should reuse loaded inventory'

    # Get-ObservedLibraryRows refusals: schema, order, scope, traversal, count/bytes, duplicate path, empty .lib.
    $badSchema = Copy-Ordered $validManifest; $badSchema.schema = 'wrong-schema'
    Test-Refusal { Get-ObservedLibraryRows $badSchema $obsDir } 'Wrong installed input observation'
    $badOrder = Copy-Ordered $validManifest
    $badOrder.search_order = @(
        @{ role='LIB'; position=[long]2; present=$true; scope='hashed-native-root'; inventory_id='root-01'; normalized=$libDirA },
        @{ role='LIB'; position=[long]1; present=$true; scope='hashed-native-root'; inventory_id='root-02'; normalized=$libDirB }
    )
    Test-Refusal { Get-ObservedLibraryRows $badOrder $obsDir } 'Inconsistent installed LIB inventory binding'
    $badScope = Copy-Ordered $validManifest
    $badScope.search_order = @(
        @{ role='LIB'; position=[long]1; present=$true; scope='observed-only-managed-reference-root'; inventory_id='root-01'; normalized=$libDirA }
    )
    Test-Refusal { Get-ObservedLibraryRows $badScope $obsDir } 'Inconsistent installed LIB inventory binding'
    $badNorm = Copy-Ordered $validManifest
    $badNorm.search_order = @(
        @{ role='LIB'; position=[long]1; present=$true; scope='hashed-native-root'; inventory_id='root-01'; normalized=($libDirA + '\..\lib-a') }
    )
    Test-Refusal { Get-ObservedLibraryRows $badNorm $obsDir } 'Inconsistent installed LIB inventory binding'
    $badCount = Copy-Ordered $validManifest
    $badCount.captured_roots = @(
        @{ inventory_id='root-01'; root=$libDirA; file='root-01.tsv'; sha256=(Get-FileDigest $tsvAPath); file_count=[long]2; bytes=[long]$libABytes.Length },
        $validManifest.captured_roots[1]
    )
    Test-Refusal { Get-ObservedLibraryRows $badCount $obsDir } 'Installed library roster count or byte total differs'
    $badBytes = Copy-Ordered $validManifest
    $badBytes.captured_roots = @(
        @{ inventory_id='root-01'; root=$libDirA; file='root-01.tsv'; sha256=(Get-FileDigest $tsvAPath); file_count=[long]1; bytes=[long]($libABytes.Length + 1) },
        $validManifest.captured_roots[1]
    )
    Test-Refusal { Get-ObservedLibraryRows $badBytes $obsDir } 'Installed library roster count or byte total differs'
    $stringCount = Copy-Ordered $validManifest
    $stringCount.captured_roots = @(
        @{ inventory_id='root-01'; root=$libDirA; file='root-01.tsv'; sha256=(Get-FileDigest $tsvAPath); file_count='1'; bytes=[long]$libABytes.Length },
        $validManifest.captured_roots[1]
    )
    Test-Refusal { Get-ObservedLibraryRows $stringCount $obsDir } 'Installed library roster count or byte total differs'
    $dupTsvPath = Join-Path $obsDir 'root-03.tsv'
    [IO.File]::WriteAllText($dupTsvPath, $tsvA)
    $dupManifest = Copy-Ordered $validManifest
    $dupManifest.captured_roots = @(
        $validManifest.captured_roots[0],
        @{ inventory_id='root-03'; root=$libDirA; file='root-03.tsv'; sha256=(Get-FileDigest $dupTsvPath); file_count=[long]1; bytes=[long]$libABytes.Length }
    )
    $dupManifest.search_order = @(
        @{ role='LIB'; position=[long]1; present=$true; scope='hashed-native-root'; inventory_id='root-01'; normalized=$libDirA },
        @{ role='LIB'; position=[long]2; present=$true; scope='hashed-native-root'; inventory_id='root-03'; normalized=$libDirA }
    )
    Test-Refusal { Get-ObservedLibraryRows $dupManifest $obsDir } 'Ambiguous installed library path'
    $headerOnlyTsv = (@($libASha, [long]$libABytes.Length, 32, 'only.h') -join [char]9) + [char]10
    $headerOnlyPath = Join-Path $obsDir 'root-04.tsv'
    [IO.File]::WriteAllText($headerOnlyPath, $headerOnlyTsv)
    $noLibManifest = Copy-Ordered $validManifest
    $noLibManifest.captured_roots = @(
        @{ inventory_id='root-04'; root=$libDirA; file='root-04.tsv'; sha256=(Get-FileDigest $headerOnlyPath); file_count=[long]1; bytes=[long]$libABytes.Length }
    )
    $noLibManifest.search_order = @(
        @{ role='LIB'; position=[long]1; present=$true; scope='hashed-native-root'; inventory_id='root-04'; normalized=$libDirA }
    )
    Test-Refusal { Get-ObservedLibraryRows $noLibManifest $obsDir } 'Empty installed \.lib observation'

    # Observe-ArchiveLibraries positive (PAX + V7), mismatch, outside-inventory, and encoding checks.
    $goodTar = Join-Path $synRoot 'good.tar'
    $goodTarSha = New-TestArchive $goodTar @(
        @{ name='probe/obj/main.obj'; bytes=[byte[]](1,2,3) },
        @{ name=$libAEntry; bytes=$libABytes },
        @{ name=$libBEntry; bytes=$libBBytes }
    )
    $observed = Observe-ArchiveLibraries $goodTar $goodTarSha 'probe' $synKnown
    Require ($observed.Count -eq 2 -and
        $observed[0].status -ceq 'matches-observed-installed-library' -and
        $observed[0].inventory_id -ceq 'root-01' -and
        $observed[0].path -ceq $libAPath -and
        $observed[1].status -ceq 'matches-observed-installed-library' -and
        $observed[1].inventory_id -ceq 'root-02') 'Synthetic PAX archive match failed'
    $outside = Observe-ArchiveLibraries $goodTar $goodTarSha 'probe' @{}
    Require ($outside[0].status -ceq 'unverified-outside-observed-lib-inventory' -and $null -eq $outside[0].inventory_id) 'Outside inventory status mismatch'
    $mismatchKnown = @{}
    $mismatchKnown[$libAPath] = [ordered]@{ sha256=('a' * 64); bytes=[long]$libABytes.Length; inventory_id='root-01' }
    $mismatchObs = Observe-ArchiveLibraries $goodTar $goodTarSha 'probe' $mismatchKnown
    Require ($mismatchObs[0].status -ceq 'unverified-observation-byte-mismatch' -and $mismatchObs[0].inventory_id -ceq 'root-01') 'Byte mismatch status failed'

    $v7Tar = Join-Path $synRoot 'v7.tar'
    $v7Known = [Collections.Generic.Dictionary[string,object]]::new([StringComparer]::OrdinalIgnoreCase)
    [void]$v7Known.TryAdd('C:\a.lib', [ordered]@{ sha256=$libASha; bytes=[long]$libABytes.Length; inventory_id='root-01' })
    $v7TarSha = New-TestArchive $v7Tar @(
        @{ kind='v7regular'; name='probe/C/a.lib'; bytes=$libABytes }
    ) -Format ([System.Formats.Tar.TarEntryFormat]::V7)
    $v7Observed = Observe-ArchiveLibraries $v7Tar $v7TarSha 'probe' $v7Known
    Require ($v7Observed.Count -eq 1 -and $v7Observed[0].path -ceq 'C:\a.lib' -and
        $v7Observed[0].status -ceq 'matches-observed-installed-library') 'V7 regular archive match failed'

    # Path traversal, backslash, and control char in readable PAX entries.
    $badPathTar = Join-Path $synRoot 'bad-path.tar'
    $badPathTarSha = New-TestArchive $badPathTar @(
        @{ name='probe/C/libs/../escape.lib'; bytes=$libABytes },
        @{ name='probe/C/libs/sub\bad.lib'; bytes=$libABytes },
        @{ name=('probe/C/libs/' + [char]1 + 'ctrl.lib'); bytes=$libABytes }
    )
    $badPaths = Observe-ArchiveLibraries $badPathTar $badPathTarSha 'probe' $synKnown
    Require ($badPaths.Count -eq 3) 'Expected three unverified-path-encoding rows'
    foreach ($row in $badPaths) {
        Require ($row.status -ceq 'unverified-path-encoding' -and $null -eq $row.path -and $null -eq $row.inventory_id) "Unsupported TAR path was accepted: $($row.entry)"
    }

    # V7 can carry the literal newline in its name field. A PAX reader refuses
    # the same name when the writer emits it in the extended header.
    $newlineName = 'probe/C/libs/' + [char]10 + 'nl.lib'
    $newlineV7Tar = Join-Path $synRoot 'newline-v7.tar'
    $newlineV7Sha = New-TestArchive $newlineV7Tar @(
        @{ kind='v7regular'; name=$newlineName; bytes=$libABytes }
    ) -Format ([System.Formats.Tar.TarEntryFormat]::V7)
    $newlineRows = Observe-ArchiveLibraries $newlineV7Tar $newlineV7Sha 'probe' $synKnown
    Require ($newlineRows.Count -eq 1 -and $newlineRows[0].entry -ceq $newlineName -and
        $newlineRows[0].status -ceq 'unverified-path-encoding' -and
        $null -eq $newlineRows[0].path -and $null -eq $newlineRows[0].inventory_id) 'V7 newline path was not faithfully reported as unverified'

    $invalidPaxTar = Join-Path $synRoot 'invalid-newline-pax.tar'
    $invalidPaxSha = New-TestArchive $invalidPaxTar @(@{ name=$newlineName; bytes=$libABytes })
    Test-Refusal { Observe-ArchiveLibraries $invalidPaxTar $invalidPaxSha 'probe' $synKnown } 'extended header.*invalid records'

    # Invalid stem / archive sha256.
    Test-Refusal { Observe-ArchiveLibraries $goodTar 'not-a-sha' 'probe' $synKnown } 'Invalid pinned archive identity'
    Test-Refusal { Observe-ArchiveLibraries $goodTar $goodTarSha '../bad' $synKnown } 'Invalid pinned archive identity'

    # Duplicate and case-colliding .lib entries.
    $dupEntryTar = Join-Path $synRoot 'dup-entry.tar'
    $dupEntrySha = New-TestArchive $dupEntryTar @(
        @{ name=$libAEntry; bytes=$libABytes },
        @{ name=$libAEntry; bytes=$libABytes }
    )
    Test-Refusal { Observe-ArchiveLibraries $dupEntryTar $dupEntrySha 'probe' $synKnown } 'Ambiguous archived library entry'
    $caseEntryTar = Join-Path $synRoot 'case-entry.tar'
    $caseEntrySha = New-TestArchive $caseEntryTar @(
        @{ name='probe/C/libs/Case.lib'; bytes=$libABytes },
        @{ name='probe/C/libs/case.lib'; bytes=$libABytes }
    )
    Test-Refusal { Observe-ArchiveLibraries $caseEntryTar $caseEntrySha 'probe' $synKnown } 'Ambiguous archived library entry'

    # Non-regular .lib entries (symlink, hardlink, fifo).
    $symTar = Join-Path $synRoot 'sym.tar'
    $symSha = New-TestArchive $symTar @(@{ kind='symlink'; name='probe/C/libs/sym.lib'; link_name='real.lib' })
    Test-Refusal { Observe-ArchiveLibraries $symTar $symSha 'probe' $synKnown } 'Archived library is not a regular file'
    $hardTar = Join-Path $synRoot 'hard.tar'
    $hardSha = New-TestArchive $hardTar @(@{ kind='hardlink'; name='probe/C/libs/hard.lib'; link_name='probe/C/libs/real.lib' })
    Test-Refusal { Observe-ArchiveLibraries $hardTar $hardSha 'probe' $synKnown } 'Archived library is not a regular file'
    $fifoTar = Join-Path $synRoot 'fifo.tar'
    $fifoSha = New-TestArchive $fifoTar @(@{ kind='fifo'; name='probe/C/libs/fifo.lib' })
    Test-Refusal { Observe-ArchiveLibraries $fifoTar $fifoSha 'probe' $synKnown } 'Archived library is not a regular file'

    # Zero-byte regular .lib.
    $zeroTar = Join-Path $synRoot 'zero.tar'
    $zeroSha = New-TestArchive $zeroTar @(@{ name='probe/C/libs/zero.lib'; bytes=$null })
    Test-Refusal { Observe-ArchiveLibraries $zeroTar $zeroSha 'probe' $synKnown } 'Archived library is empty \(zero bytes\)'

    # 0-.lib archive.
    $noLibTar = Join-Path $synRoot 'no-lib.tar'
    $noLibSha = New-TestArchive $noLibTar @(@{ name='probe/obj/main.obj'; bytes=[byte[]](1,2,3) })
    Test-Refusal { Observe-ArchiveLibraries $noLibTar $noLibSha 'probe' $synKnown } 'Archive contains no \.lib entries'

    # Truncated / corrupt TAR (pinned to its truncated digest so TarReader runs).
    $truncTar = Join-Path $synRoot 'trunc.tar'
    $goodBytes = [IO.File]::ReadAllBytes($goodTar)
    $truncBytes = $goodBytes[0..255]
    [IO.File]::WriteAllBytes($truncTar, $truncBytes)
    $truncSha = Get-BytesDigest $truncBytes
    Test-Refusal { Observe-ArchiveLibraries $truncTar $truncSha 'probe' $synKnown } '.'

    # Read-StockCapsule synthetic positive + tampering / invalid identity refusals.
    $synProd = Join-Path $capDir 'probe.exe'
    $synMap = Join-Path $capDir 'probe.tar.map'
    $synTarCap = Join-Path $capDir 'probe.tar'
    $synReceipt = Join-Path $capDir 'probe.tar.receipt'
    [IO.File]::Copy($goodTar, $synTarCap)
    [IO.File]::WriteAllBytes($synProd, [Text.Encoding]::UTF8.GetBytes('MZ-synthetic'))
    [IO.File]::WriteAllBytes($synMap, [Text.Encoding]::UTF8.GetBytes('map-synthetic'))
    $prodSha = Get-FileDigest $synProd
    $mapSha = Get-FileDigest $synMap
    $capLinkerSha = $reviewedLldSha
    $receiptText = @(
        'simple-native-link-reproduce-v1'
        ('archive_sha256=' + $goodTarSha)
        ('output_sha256=' + $prodSha)
        ('linker_sha256=' + $capLinkerSha)
        ('map_sha256=' + $mapSha)
        ''
    ) -join [char]10
    [IO.File]::WriteAllText($synReceipt, $receiptText)
    $synCapsule = @{
        archive='probe.tar'; map='probe.tar.map'; receipt='probe.tar.receipt'
        archive_sha256=$goodTarSha; map_sha256=$mapSha; output_sha256=$prodSha
        linker_sha256=$capLinkerSha; receipt_sha256=(Get-FileDigest $synReceipt)
    }
    Require ((Read-StockCapsule $synCapsule 'probe' $capDir $synProd $prodSha $capLinkerSha) -ceq $synTarCap) 'Synthetic capsule failed'
    Test-Refusal { Read-StockCapsule $synCapsule '../bad' $capDir $synProd $prodSha $capLinkerSha } 'Invalid stock link capsule identity'
    $badArchiveShaCap = Copy-Ordered $synCapsule; $badArchiveShaCap.archive_sha256 = 'not-a-sha'
    Test-Refusal { Read-StockCapsule $badArchiveShaCap 'probe' $capDir $synProd $prodSha $capLinkerSha } 'Invalid stock link capsule identity'
    [IO.File]::WriteAllBytes($synMap, [Text.Encoding]::UTF8.GetBytes('map-tampered'))
    Test-Refusal { Read-StockCapsule $synCapsule 'probe' $capDir $synProd $prodSha $capLinkerSha } 'Stock link map or product changed'
    [IO.File]::WriteAllBytes($synMap, [Text.Encoding]::UTF8.GetBytes('map-synthetic'))
    [IO.File]::WriteAllBytes($synProd, [Text.Encoding]::UTF8.GetBytes('MZ-tampered'))
    Test-Refusal { Read-StockCapsule $synCapsule 'probe' $capDir $synProd $prodSha $capLinkerSha } 'Stock link map or product changed'
    [IO.File]::WriteAllBytes($synProd, [Text.Encoding]::UTF8.GetBytes('MZ-synthetic'))
    [IO.File]::WriteAllText($synReceipt, $receiptText.Replace($mapSha, ('c' * 64)))
    $synCapsule.receipt_sha256 = Get-FileDigest $synReceipt
    Test-Refusal { Read-StockCapsule $synCapsule 'probe' $capDir $synProd $prodSha $capLinkerSha } 'Stock link capsule receipt differs'

    # Write-ObservationReport publish, EEXIST + .pending cleanup, and trailing slash refusal.
    $reportPath = Join-Path $synRoot 'report.sdn'
    $pendingPath = $reportPath + '.pending'
    $sampleObs = [ordered]@{ schema='simple-windows-p4-link-library-observation-v1'; cases=@($observed) }
    Write-ObservationReport $reportPath $sampleObs
    Require (-not (Test-Path -LiteralPath $pendingPath)) 'Pending report file must be removed after publish'
    $origReportText = [IO.File]::ReadAllText($reportPath)
    Test-Refusal { Write-ObservationReport $reportPath $sampleObs } 'already exists'
    Require (-not (Test-Path -LiteralPath $pendingPath)) 'Pending report file must be removed after EEXIST refusal'
    Require ([IO.File]::ReadAllText($reportPath) -ceq $origReportText) 'EEXIST refusal must preserve existing report'
    Test-Refusal { Write-ObservationReport ($synRoot + '\') $sampleObs } 'trailing slash'
    Test-Refusal { Write-ObservationReport ($synRoot + '/') $sampleObs } 'trailing slash'

    # Receipt-pair and terminal witness authority refusal tests.
    $obsSha = '1' * 64
    $beforeSha = '2' * 64
    $envSha = '3' * 64
    $validBefore = [ordered]@{
        schema='simple-windows-p4-installed-input-replay-v1'
        status='matched-installed-input-observation'
        position='before'
        target='x86_64-pc-windows-msvc'
        observation_manifest_sha256=$obsSha
        ordered_environment_sha256=$envSha
        before_receipt_sha256=$null
        implicit_clang_runtime='unverified-missing-per-product-link-reproduce'
        admission='independent-approval-required'
    }
    $validAfter = Copy-Ordered $validBefore
    $validAfter.position = 'after'
    $validAfter.before_receipt_sha256 = $beforeSha
    Test-InstalledReplayPair $validBefore $validAfter $obsSha $beforeSha
    foreach ($mutation in @(
        @{ key='target'; value='aarch64-pc-windows-msvc' },
        @{ key='admission'; value='admitted' },
        @{ key='implicit_clang_runtime'; value='verified' },
        @{ key='ordered_environment_sha256'; value='not-a-sha' }
    )) {
        $b = Copy-Ordered $validBefore; $b[$mutation.key] = $mutation.value
        $a = Copy-Ordered $validAfter; $a[$mutation.key] = $mutation.value
        Test-Refusal { Test-InstalledReplayPair $b $a $obsSha $beforeSha } 'Installed replay pair does not bind this pinned witness'
    }
    Test-Refusal { Test-InstalledReplayPair $validBefore $validAfter ('9' * 64) $beforeSha } 'Installed replay pair does not bind this pinned witness'
    Test-Refusal { Test-InstalledReplayPair $validBefore $validAfter $obsSha ('8' * 64) } 'Installed replay pair does not bind this pinned witness'

    $sha1 = '4' * 64; $sha2 = '5' * 64; $sha3 = '6' * 64
    $validTerminal = [ordered]@{
        schema='simple-windows-local-p4-producer-witness-v1'
        status='observed-terminal-success'
        admission='pending-independent-admission'
        target='x86_64-pc-windows-msvc'
        backend='llvm'
        compile_mode='file'
        build_exit=[long]0
        vc_sdk_authority='matched-installed-input-observation-not-admitted'
        implicit_clang_runtime='unverified-capsules-pending-review'
        implicit_runtime_input_authority='not-admitted-captured-link-capsules'
        installed_observation_sha256=$obsSha
        linker_sha256=$reviewedLldSha
        source_commit=('a' * 40)
        product_paths=[ordered]@{ cli='bin/simple.exe'; test_runner='essentials/simple_test_runner.exe'; portable_build_runner='essentials/simple_build_runner.exe' }
        product_sha256=[ordered]@{ cli=$sha1; test_runner=$sha2; portable_build_runner=$sha3 }
        link_evidence=[ordered]@{
            cli=@{ output_sha256=$sha1 }
            test_runner=@{ output_sha256=$sha2 }
            portable_build_runner=@{ output_sha256=$sha3 }
        }
    }
    Test-TerminalWitnessAuthority $validTerminal $obsSha $reviewedLldSha
    $badExitStr = Copy-Ordered $validTerminal; $badExitStr.build_exit = '0'
    Test-Refusal { Test-TerminalWitnessAuthority $badExitStr $obsSha $reviewedLldSha } 'Wrong pinned stock Windows link-evidence witness'
    $badExitOne = Copy-Ordered $validTerminal; $badExitOne.build_exit = [long]1
    Test-Refusal { Test-TerminalWitnessAuthority $badExitOne $obsSha $reviewedLldSha } 'Wrong pinned stock Windows link-evidence witness'
    $badVcAuth = Copy-Ordered $validTerminal; $badVcAuth.vc_sdk_authority = 'admitted'
    Test-Refusal { Test-TerminalWitnessAuthority $badVcAuth $obsSha $reviewedLldSha } 'Wrong pinned stock Windows link-evidence witness'
    $badProductCount = Copy-Ordered $validTerminal; $badProductCount.product_paths = [ordered]@{ cli='bin/simple.exe' }
    Test-Refusal { Test-TerminalWitnessAuthority $badProductCount $obsSha $reviewedLldSha } 'Expected three independent link capsules'
    $badShaCount = Copy-Ordered $validTerminal; $badShaCount.product_sha256 = [ordered]@{ cli=$sha1; test_runner=$sha2 }
    Test-Refusal { Test-TerminalWitnessAuthority $badShaCount $obsSha $reviewedLldSha } 'Expected three independent link capsules'
    $dupOut = Copy-Ordered $validTerminal
    $dupOut.link_evidence = [ordered]@{
        cli=@{ output_sha256=$sha1 }
        test_runner=@{ output_sha256=$sha1 }
        portable_build_runner=@{ output_sha256=$sha3 }
    }
    Test-Refusal { Test-TerminalWitnessAuthority $dupOut $obsSha $reviewedLldSha } 'Duplicate or invalid product output_sha256 across roles'

    Write-Output 'PASS self-contained Windows P4 link-input observation and refusal controls'
} finally {
    $resolved = Get-PhysicalPath $fixture
    if ([IO.Path]::GetDirectoryName($resolved).TrimEnd('\') -ne $temp.TrimEnd('\') -or
        [IO.Path]::GetFileName($resolved) -notlike 'p4-link-observation.*') { throw 'Unsafe test cleanup root' }
    [IO.Directory]::Delete($resolved,$true)
}
