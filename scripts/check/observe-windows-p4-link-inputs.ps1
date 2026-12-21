param(
    [string] $TerminalWitness,
    [string] $TerminalWitnessSha256,
    [string] $InstalledObservation,
    [string] $InstalledObservationSha256,
    [string] $Report
)

. (Join-Path $PSScriptRoot 'verify-windows-p4-installed-inputs.ps1')

# The retained lld COFF controls establish only this loader format and identity.
$reviewedLldSha = 'd29037dc2a9477ef8a28d28e3e087e7e8bc902b1744061b7b9b0915046a96418'

function Get-FileDigest([string] $File) {
    $stream = [IO.File]::Open((Get-PhysicalPath $File), 'Open', 'Read', 'Read')
    try {
        return [Convert]::ToHexString([Security.Cryptography.SHA256]::HashData($stream)).ToLowerInvariant()
    } finally { $stream.Dispose() }
}

function Get-ObservedLibraryRows($Observation, [string] $Directory) {
    if ($Observation.schema -cne 'local-observed-windows-native-inputs-v1' -or
        $Observation.status -cne 'observed-only' -or $Observation.admission -cne 'independent-approval-required' -or
        $Observation.target -cne 'x86_64-pc-windows-msvc' -or
        ($Observation.tsv_columns -join ',') -cne 'sha256,bytes,windows_file_attributes_decimal,root_relative_path') {
        throw 'Wrong installed input observation'
    }
    $libRoots = @($Observation.search_order | Where-Object { $_.role -ceq 'LIB' })
    if (!$libRoots.Count) { throw 'Missing installed LIB root inventory' }
    $known = [Collections.Generic.Dictionary[string,object]]::new([StringComparer]::OrdinalIgnoreCase)
    for ($index = 0; $index -lt $libRoots.Count; $index++) {
        $entry = $libRoots[$index]
        $root = @($Observation.captured_roots | Where-Object { $_.inventory_id -ceq $entry.inventory_id })
        if ($entry.position -ne ($index + 1) -or !$entry.present -or $entry.scope -cne 'hashed-native-root' -or
            $root.Count -ne 1 -or $root[0].root -ne $entry.normalized -or $entry.normalized -notmatch '^[A-Za-z]:[\\/]' -or
            $entry.inventory_id -cnotmatch '^root-[0-9]{2}$' -or $root[0].file -cne ($entry.inventory_id + '.tsv')) {
            throw 'Inconsistent installed LIB inventory binding'
        }
        $text = Read-PinnedText (Join-Path $Directory $root[0].file) $root[0].sha256
        $rows = 0
        $bytes = [long]0
        foreach ($line in ($text -split '\r?\n')) {
            if (!$line) { continue }
            $fields = $line.Split([char]9)
            if ($fields.Count -ne 4 -or $fields[0] -cnotmatch '^[0-9a-f]{64}$' -or
                $fields[1] -notmatch '^[0-9]+$' -or $fields[2] -notmatch '^[0-9]+$' -or
                !$fields[3] -or $fields[3] -match '(^|/)\.{1,2}($|/)|(^|/)/|/$|[\\:<>"|?*\x00-\x1f]') {
                throw 'Invalid installed library inventory row'
            }
            $rows++
            $bytes += [long]$fields[1]
            if (!$fields[3].EndsWith('.lib',[StringComparison]::OrdinalIgnoreCase)) { continue }
            $path = [IO.Path]::GetFullPath([IO.Path]::Combine($entry.normalized, $fields[3]))
            if (!$known.TryAdd($path, [ordered]@{
                sha256=$fields[0]; bytes=[long]$fields[1]; inventory_id=$entry.inventory_id
            })) { throw "Ambiguous installed library path: $path" }
        }
        if (!$rows -or $rows -ne $root[0].file_count -or $bytes -ne $root[0].bytes) {
            throw 'Installed library roster count or byte total differs'
        }
    }
    if (!$known.Count) { throw 'Empty installed .lib observation' }
    return ,$known
}

function Observe-ArchiveLibraries([string] $Archive, [string] $ArchiveSha, [string] $Stem, $Known) {
    if ($ArchiveSha -cnotmatch '^[0-9a-f]{64}$' -or $Stem -cnotmatch '^[a-zA-Z0-9_-]+$') {
        throw 'Invalid pinned archive identity'
    }
    $physical = Get-PhysicalPath $Archive
    $file = [IO.File]::Open($physical, 'Open', 'Read', 'Read')
    $reader = $null
    $seen = [Collections.Generic.HashSet[string]]::new([StringComparer]::OrdinalIgnoreCase)
    $rows = [Collections.Generic.List[object]]::new()
    try {
        $observedSha = [Convert]::ToHexString([Security.Cryptography.SHA256]::HashData($file)).ToLowerInvariant()
        if ($observedSha -cne $ArchiveSha) { throw "Pinned linker archive changed: $physical" }
        $file.Position = 0
        $reader = [System.Formats.Tar.TarReader]::new($file, $true)
        while ($entry = $reader.GetNextEntry($false)) {
            if (!$entry.Name.EndsWith('.lib',[StringComparison]::OrdinalIgnoreCase)) { continue }
            if ($rows.Count -ge 4096) { throw 'Too many archived libraries to report' }
            if (!$seen.Add($entry.Name)) { throw "Ambiguous archived library entry: $($entry.Name)" }
            if ($entry.EntryType -notin @('V7RegularFile','RegularFile') -or $null -eq $entry.DataStream) {
                throw "Archived library is not a regular file: $($entry.Name)"
            }
            $sha = [Convert]::ToHexString([Security.Cryptography.SHA256]::HashData($entry.DataStream)).ToLowerInvariant()
            $result = [ordered]@{ entry=$entry.Name; path=$null; sha256=$sha; bytes=$entry.Length
                status='unverified-path-encoding'; inventory_id=$null }
            $prefix = '^' + [regex]::Escape($Stem) + '/([A-Za-z])/(.+)$'
            if ($entry.Name -cmatch $prefix -and $Matches[2] -notmatch
                '(^|/)\.{1,2}($|/)|(^|/)/|/$|[\\:<>"|?*\x00-\x1f]') {
                $path = $Matches[1] + ':\' + $Matches[2].Replace('/','\')
                $normalized = [IO.Path]::GetFullPath($path)
                if ($normalized -ceq $path) {
                    $result.path = $path
                    $result.status = 'unverified-outside-observed-lib-inventory'
                    if ($Known.ContainsKey($path)) {
                        $observed = $Known[$path]
                        $result.inventory_id = $observed.inventory_id
                        $result.status = if ($entry.Length -eq $observed.bytes -and $sha -ceq $observed.sha256) {
                            'matches-observed-installed-library'
                        } else { 'unverified-observation-byte-mismatch' }
                    }
                }
            }
            $rows.Add($result)
        }
    } finally {
        if ($reader) { $reader.Dispose() }
        $file.Dispose()
    }
    return ,$rows.ToArray()
}

function Read-StockCapsule($Capsule, [string] $Stem, [string] $LinkRoot, [string] $Product,
    [string] $ProductSha, [string] $LinkerSha) {
    if ($Capsule.archive -cne "$Stem.tar" -or $Capsule.map -cne "$Stem.tar.map" -or
        $Capsule.receipt -cne "$Stem.tar.receipt" -or $Capsule.output_sha256 -cne $ProductSha -or
        $Capsule.linker_sha256 -cne $LinkerSha) { throw "Wrong stock link capsule role: $Stem" }
    $archive = Join-Path $LinkRoot $Capsule.archive
    $map = Join-Path $LinkRoot $Capsule.map
    if ((Get-FileDigest $map) -cne $Capsule.map_sha256 -or (Get-FileDigest $Product) -cne $ProductSha) {
        throw "Stock link map or product changed: $Stem"
    }
    $receipt = Read-PinnedText (Join-Path $LinkRoot $Capsule.receipt) $Capsule.receipt_sha256
    $expected = @(
        'simple-native-link-reproduce-v1'
        ('archive_sha256=' + $Capsule.archive_sha256)
        ('output_sha256=' + $ProductSha)
        ('linker_sha256=' + $LinkerSha)
        ('map_sha256=' + $Capsule.map_sha256)
        ''
    ) -join [char]10
    if (($receipt -replace '\r\n', [string][char]10) -cne $expected) {
        throw "Stock link capsule receipt differs: $Stem"
    }
    return $archive
}

if ($MyInvocation.InvocationName -ne '.') {
    Set-StrictMode -Version Latest
    $ErrorActionPreference = 'Stop'
    if (!$IsWindows -or $Report -notmatch '^[A-Za-z]:[\\/]') {
        throw 'Use native Windows PowerShell and an absolute fresh report path'
    }
    $terminalFile = Get-PhysicalPath $TerminalWitness
    $installedFile = Get-PhysicalPath $InstalledObservation
    $terminal = Read-FlatRecord (Read-PinnedText $terminalFile $TerminalWitnessSha256)
    $installed = Read-FlatRecord (Read-PinnedText $installedFile $InstalledObservationSha256)
    if ($terminal.schema -cne 'simple-windows-local-p4-producer-witness-v1' -or
        $terminal.status -cne 'observed-terminal-success' -or $terminal.admission -cne 'pending-independent-admission' -or
        $terminal.target -cne 'x86_64-pc-windows-msvc' -or $terminal.backend -cne 'llvm' -or
        $terminal.compile_mode -cne 'file' -or $terminal.build_exit -ne 0 -or
        $terminal.implicit_clang_runtime -cne 'unverified-capsules-pending-review' -or
        $terminal.implicit_runtime_input_authority -cne 'not-admitted-captured-link-capsules' -or
        $terminal.installed_observation_sha256 -cne $InstalledObservationSha256 -or
        $terminal.linker_sha256 -cne $reviewedLldSha -or $terminal.source_commit -cnotmatch '^[0-9a-f]{40}$') {
        throw 'Wrong pinned stock Windows link-evidence witness or unsupported lld identity'
    }
    $installedLinker = @($installed.tool_roles | Where-Object { $_.role -ceq 'lld_link' })
    if ($installedLinker.Count -ne 1 -or $installedLinker[0].sha256 -cne $reviewedLldSha) {
        throw 'Observed installed linker does not match the reviewed lld format'
    }
    $directory = [IO.Path]::GetDirectoryName($terminalFile)
    $linkRoot = Get-PhysicalPath (Join-Path $directory 'link-evidence')
    $productRoot = Get-PhysicalPath (Join-Path $directory 'build/p4-from-p3b')
    if ($linkRoot -ne (Get-PhysicalPath $terminal.link_evidence_root) -or
        $productRoot -ne (Get-PhysicalPath $terminal.product_root)) { throw 'Witness roots are not the stock owned roots' }
    $before = Read-FlatRecord (Read-PinnedText (Join-Path $directory 'installed-inputs.before.sdn') $terminal.installed_inputs_before_sha256)
    $after = Read-FlatRecord (Read-PinnedText (Join-Path $directory 'installed-inputs.after.sdn') $terminal.installed_inputs_after_sha256)
    Test-ReceiptPair $before $after
    if ($before.schema -cne 'simple-windows-p4-installed-input-replay-v1' -or
        $before.status -cne 'matched-installed-input-observation' -or
        $before.observation_manifest_sha256 -cne $InstalledObservationSha256 -or
        $after.before_receipt_sha256 -cne $terminal.installed_inputs_before_sha256) {
        throw 'Installed replay pair does not bind this pinned witness'
    }

    $known = Get-ObservedLibraryRows $installed ([IO.Path]::GetDirectoryName($installedFile))
    $roles = [ordered]@{
        cli=@('simple','bin/simple.exe')
        test_runner=@('simple_test_runner','essentials/simple_test_runner.exe')
        portable_build_runner=@('simple_build_runner','essentials/simple_build_runner.exe')
    }
    if ($terminal.link_evidence.Count -ne $roles.Count) { throw 'Expected three independent link capsules' }
    $cases = foreach ($role in $roles.Keys) {
        $stem,$relative = $roles[$role]
        if ($terminal.product_paths[$role] -cne $relative) { throw "Unexpected product path: $role" }
        $capsule = $terminal.link_evidence[$role]
        $product = Join-Path $productRoot $relative
        $archive = Read-StockCapsule $capsule $stem $linkRoot $product $terminal.product_sha256[$role] $reviewedLldSha
        $libraries = Observe-ArchiveLibraries $archive $capsule.archive_sha256 $stem $known
        [ordered]@{
            role=$role; output_sha256=$capsule.output_sha256; archive_sha256=$capsule.archive_sha256
            receipt_sha256=$capsule.receipt_sha256; map_sha256=$capsule.map_sha256; libraries=@($libraries)
        }
    }
    $observation = [ordered]@{
        schema='simple-windows-p4-link-library-observation-v1'
        scope='archived-library-path-and-bytes-for-review'
        admission='none'
        implicit_runtime_input_authority='unverified'
        map_scope='opaque-product-bound-evidence-without-library-member-use-claim'
        terminal_witness_sha256=$TerminalWitnessSha256
        installed_observation_sha256=$InstalledObservationSha256
        source_commit=$terminal.source_commit
        linker_sha256=$reviewedLldSha
        cases=@($cases)
    }
    $out = [IO.Path]::GetFullPath($Report)
    [void](Get-PhysicalPath ([IO.Path]::GetDirectoryName($out)))
    $temp = $out + '.pending'
    $output = [IO.File]::Open($temp,'CreateNew','Write','Read')
    try {
        $line = 'observation: ' + (ConvertTo-Json -InputObject $observation -Compress -Depth 12) + [char]10
        $output.Write([Text.Encoding]::UTF8.GetBytes($line))
        $output.Flush($true)
    } finally { $output.Dispose() }
    [IO.File]::Move($temp,$out)
}
