param([Parameter(Mandatory)][string] $RetainedExperiment, [switch] $StockReceiptOnly)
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

$experiment = Get-PhysicalPath $RetainedExperiment
$verifiedSha = 'aa45883bfb086002064344a88d5c2046f1ef7af118609f8b9e331ec3d9b481b9'
$verified = Read-FlatRecord (Read-PinnedText (Join-Path $experiment 'verification/verified.sdn') $verifiedSha)
Require ($verified.observation.case_receipts.Count -eq 2) 'Expected both reviewed standalone selectors'
$temp = Get-PhysicalPath ([IO.Path]::GetTempPath())
$fixture = [IO.Directory]::CreateTempSubdirectory('p4-link-observation.').FullName
try {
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
            file_count=1; bytes=$lib.Length }
        $orders += @{ role='LIB'; position=$index; present=$true; scope='hashed-native-root'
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
    Write-Output 'PASS retained left/right COFF archive paths and bytes, unmatched/encoding/drift refusals'
} finally {
    $resolved = Get-PhysicalPath $fixture
    if ([IO.Path]::GetDirectoryName($resolved).TrimEnd('\') -ne $temp.TrimEnd('\') -or
        [IO.Path]::GetFileName($resolved) -notlike 'p4-link-observation.*') { throw 'Unsafe test cleanup root' }
    [IO.Directory]::Delete($resolved,$true)
}
