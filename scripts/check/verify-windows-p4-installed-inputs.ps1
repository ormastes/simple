param(
    [string] $ExpectedObservation,
    [string] $ExpectedObservationSha256,
    [string] $Clang,
    [string] $Linker,
    [ValidateSet('before', 'after')] [string] $Position,
    [string] $Receipt,
    [string] $BeforeReceipt,
    [string] $BeforeReceiptSha256
)

function Get-PhysicalPath([string] $InputPath) {
    if ($InputPath -notmatch '^[A-Za-z]:[\\/]') { throw "Drive-absolute path required: $InputPath" }
    $full = [IO.Path]::GetFullPath($InputPath)
    if ($full.Length -gt 3) {
        $full = $full.TrimEnd('\', '/')
        if ($full.Length -eq 2 -and $full[1] -eq ':') {
            $full += '\'
        }
    }
    $cursor = $full
    while ($cursor) {
        if ([IO.File]::GetAttributes($cursor) -band [IO.FileAttributes]::ReparsePoint) {
            throw "Unexpected reparse point: $cursor"
        }
        $parent = [IO.Directory]::GetParent($cursor)
        $cursor = if ($parent) { $parent.FullName } else { '' }
    }
    return $full
}

function Get-BytesDigest([byte[]] $Bytes) {
    return [Convert]::ToHexString([Security.Cryptography.SHA256]::HashData($Bytes)).ToLowerInvariant()
}

function Read-PinnedText([string] $File, [string] $Sha) {
    if ($Sha -cnotmatch '^[0-9a-f]{64}$') { throw "Expected independent SHA-256: $File" }
    $physical = Get-PhysicalPath $File
    if (([IO.FileInfo]::new($physical)).Length -gt 16777216) { throw "Oversized inventory input: $File" }
    $bytes = [IO.File]::ReadAllBytes($physical)
    if ((Get-BytesDigest $bytes) -cne $Sha) { throw "Pinned evidence changed: $File" }
    return [Text.UTF8Encoding]::new($false, $true).GetString($bytes)
}

function Read-FlatRecord([string] $Text) {
    $fields = [ordered]@{}
    foreach ($row in ($Text -split '\r?\n')) {
        if ($row -eq '') { continue }
        if ($row -cnotmatch '^([a-z][a-z0-9_]*): (.+)$' -or $fields.Contains($Matches[1])) {
            throw 'Invalid or duplicate input evidence field'
        }
        $fields[$Matches[1]] = ConvertFrom-Json -InputObject $Matches[2] -AsHashtable -NoEnumerate
    }
    return $fields
}

function Test-Tool([string] $Path, $ExpectedRole) {
    $actual = Get-PhysicalPath $Path
    $expected = Get-PhysicalPath $ExpectedRole.path
    $stream = [IO.File]::Open($actual, 'Open', 'Read', 'Read')
    try {
        $sha = [Convert]::ToHexString([Security.Cryptography.SHA256]::HashData($stream)).ToLowerInvariant()
        if ($actual -ne $expected -or $sha -cne $ExpectedRole.sha256 -or $stream.Length -ne $ExpectedRole.bytes) {
            throw "Installed tool role differs: $($ExpectedRole.role)"
        }
    } finally {
        $stream.Dispose()
    }
}

function Test-Root($Root, [string] $EvidenceDirectory) {
    $id = $Root.inventory_id
    if ($id -cnotmatch '^root-[0-9]{2}$' -or $Root.file -cne "$id.tsv") { throw 'Unsafe inventory filename' }
    $expected = [Collections.Generic.Dictionary[string,object]]::new([StringComparer]::OrdinalIgnoreCase)
    $total = [long]0
    $rows = Read-PinnedText (Join-Path $EvidenceDirectory $Root.file) $Root.sha256
    foreach ($row in ($rows -split '\r?\n')) {
        if (!$row) { continue }
        $fields = $row.Split([char]9)
        if ($fields.Count -ne 4 -or $fields[0] -cnotmatch '^[0-9a-f]{64}$' -or
            $fields[1] -notmatch '^[0-9]+$' -or $fields[2] -notmatch '^[0-9]+$' -or
            $fields[3] -match '(^|/)\.{1,2}($|/)|(^|/)/|/$|[\\:<>"|?*\x00-\x1f]' -or
            !$fields[3] -or $expected.ContainsKey($fields[3])) {
            throw "Invalid file roster in $($Root.file)"
        }
        $expected.Add($fields[3], $fields)
        $total += [long]$fields[1]
    }
    if (!$expected.Count -or $expected.Count -ne $Root.file_count -or $total -ne $Root.bytes) {
        throw "Missing or inconsistent file roster in $($Root.file)"
    }
    $actualRoot = Get-PhysicalPath $Root.root
    $pending = [Collections.Generic.Stack[string]]::new()
    $pending.Push($actualRoot)
    while ($pending.Count) {
        $dir = $pending.Pop()
        if ([IO.File]::GetAttributes($dir) -band [IO.FileAttributes]::ReparsePoint) {
            throw "Unexpected installed directory reparse point: $dir"
        }
        foreach ($file in [IO.Directory]::EnumerateFileSystemEntries($dir)) {
            $attributes = [IO.File]::GetAttributes($file)
            if ($attributes -band [IO.FileAttributes]::ReparsePoint) { throw "Unexpected installed reparse point: $file" }
            if ($attributes -band [IO.FileAttributes]::Directory) {
                $pending.Push($file)
                continue
            }
            $relative = [IO.Path]::GetRelativePath($actualRoot, $file).Replace('\','/')
            if (!$expected.ContainsKey($relative)) { throw "Unexpected installed input: $file" }
            $fields = $expected[$relative]
            $package = [IO.File]::Open($file, 'Open', 'Read', 'Read')
            try {
                $sha = [Convert]::ToHexString([Security.Cryptography.SHA256]::HashData($package)).ToLowerInvariant()
                if ($relative -cne $fields[3] -or $package.Length -ne [long]$fields[1] -or
                    [int]$attributes -ne [int]$fields[2] -or $sha -cne $fields[0]) {
                    throw "Installed input changed: $file"
                }
            } finally {
                $package.Dispose()
            }
            [void]$expected.Remove($relative)
        }
    }
    if ($expected.Count) { throw "Missing installed input: $($expected.Keys | Select-Object -First 1)" }
}

function Test-OrderedRoots($Manifest, [string] $Directory, $Actual) {
    $checked = [Collections.Generic.HashSet[string]]::new([StringComparer]::OrdinalIgnoreCase)
    $roster = @{}
    foreach ($root in $Manifest.captured_roots) {
        if ($roster.ContainsKey($root.inventory_id)) { throw 'Duplicate captured native root' }
        $roster[$root.inventory_id] = $root
    }
    foreach ($group in @('INCLUDE','LIB','CLANG_RESOURCE_INCLUDE','LIBPATH')) {
        $wanted = @($Manifest.search_order | Where-Object { $_.role -ceq $group })
        $received = @($Actual[$group].Split(';', [StringSplitOptions]::RemoveEmptyEntries))
        if (!$wanted.Count -or $wanted.Count -ne $received.Count) { throw "Ordered $group roots differ" }
        for ($i = 0; $i -lt $received.Count; $i++) {
            $entry = $wanted[$i]
            $physical = Get-PhysicalPath $received[$i]
            if ($entry.position -ne ($i + 1) -or !$entry.present -or $physical -ne (Get-PhysicalPath $entry.normalized)) {
                throw "Ordered $group root differs at position $($i + 1)"
            }
            if ($group -eq 'LIBPATH' -and $entry.scope -ceq 'observed-only-managed-reference-root') {
                if ($null -ne $entry.inventory_id) { throw 'Managed LIBPATH root claims byte authority' }
                continue
            }
            if ($entry.scope -cnotin @('hashed-native-root','alias-of-hashed-root') -or
                !$roster.ContainsKey($entry.inventory_id)) { throw "Missing $group input inventory" }
            $root = $roster[$entry.inventory_id]
            if ($physical -ne (Get-PhysicalPath $root.root)) { throw "Inventory root differs for $group" }
            if ($checked.Add($entry.inventory_id)) { Test-Root $root $Directory }
        }
    }
    if ($checked.Count -ne $roster.Count) { throw 'Extra unbound installed root inventory' }
}

function Get-ReceiptFields([string] $Stage, [string] $ObservationSha, $Actual, [string] $BeforeSha) {
    return [ordered]@{
        schema = 'simple-windows-p4-installed-input-replay-v1'
        status = 'matched-installed-input-observation'
        position = $Stage
        target = 'x86_64-pc-windows-msvc'
        observation_manifest_sha256 = $ObservationSha
        ordered_environment_sha256 = Get-BytesDigest ([Text.Encoding]::UTF8.GetBytes(
            (ConvertTo-Json -InputObject $Actual -Compress -Depth 5)))
        before_receipt_sha256 = if ($Stage -ceq 'after') { $BeforeSha } else { $null }
        implicit_clang_runtime = 'unverified-missing-per-product-link-reproduce'
        admission = 'independent-approval-required'
    }
}

function Test-ReceiptPair($Before, $After) {
    if (-not $Before.Contains('before_receipt_sha256') -or -not $After.Contains('before_receipt_sha256') -or
        $Before.position -cne 'before' -or $After.position -cne 'after' -or
        $null -ne $Before.before_receipt_sha256 -or
        $After.before_receipt_sha256 -cnotmatch '^[0-9a-f]{64}$') { throw 'Invalid installed-input receipt pair' }
    foreach ($key in @('schema','status','target','observation_manifest_sha256','ordered_environment_sha256',
        'implicit_clang_runtime','admission')) {
        if ($Before[$key] -cne $After[$key]) { throw "Installed-input receipts disagree on $key" }
    }
}

function Write-FlatReceipt([string] $Destination, $Fields) {
    $out = [IO.Path]::GetFullPath($Destination)
    [void](Get-PhysicalPath ([IO.Path]::GetDirectoryName($out)))
    $temporary = $out + '.pending'
    $lines = foreach ($key in $Fields.Keys) { $key + ': ' + (ConvertTo-Json -InputObject $Fields[$key] -Compress) }
    $bytes = [Text.Encoding]::UTF8.GetBytes(($lines -join [char]10) + [char]10)
    $moved = $false
    $writer = [IO.File]::Open($temporary, 'CreateNew', 'Write', 'Read')
    try {
        try {
            $writer.Write($bytes, 0, $bytes.Length)
            $writer.Flush($true)
        } finally {
            $writer.Dispose()
        }
        [IO.File]::Move($temporary, $out)
        $moved = $true
    } finally {
        if (-not $moved) {
            try {
                if (Test-Path -LiteralPath $temporary) {
                    [IO.File]::Delete($temporary)
                }
            } catch [IO.FileNotFoundException], [IO.DirectoryNotFoundException] {
                # Missing pending file is already cleaned up; never mask the original exception.
            } catch {
                # Do not mask the original exception when best-effort pending cleanup fails.
            }
        }
    }
}

if ($MyInvocation.InvocationName -ne '.') {
    $ErrorActionPreference = 'Stop'
    Set-StrictMode -Version Latest
    if (!$IsWindows -or !$Position -or $Receipt -notmatch '^[A-Za-z]:[\\/]') {
        throw 'Use native Windows PowerShell and an absolute fresh receipt path'
    }
    $expectedFile = Get-PhysicalPath $ExpectedObservation
    $manifest = Read-FlatRecord (Read-PinnedText $expectedFile $ExpectedObservationSha256)
    if ($manifest.schema -cne 'local-observed-windows-native-inputs-v1' -or
        $manifest.status -cne 'observed-only' -or $manifest.admission -cne 'independent-approval-required' -or
        $manifest.target -cne 'x86_64-pc-windows-msvc' -or
        ($manifest.tsv_columns -join ',') -cne 'sha256,bytes,windows_file_attributes_decimal,root_relative_path') {
        throw 'Wrong independently supplied Windows input observation'
    }
    $roles = @{}
    foreach ($tool in $manifest.tool_roles) {
        if ($roles.ContainsKey($tool.role)) { throw 'Duplicate observed installed tool role' }
        $roles[$tool.role] = $tool
    }
    Test-Tool $Clang $roles.clang_cl
    Test-Tool $Linker $roles.lld_link
    Test-Tool ([Environment]::ProcessPath) $roles.capture_powershell
    $resource = @(& $Clang -print-resource-dir)
    if ($LASTEXITCODE -or $resource.Count -ne 1 -or
        (Get-PhysicalPath $resource[0]) -ne (Get-PhysicalPath $manifest.observed_compiler_resource_directory)) {
        throw 'Clang resource directory differs'
    }
    $actual = [ordered]@{
        INCLUDE = $env:INCLUDE; LIB = $env:LIB; LIBPATH = $env:LIBPATH
        CLANG_RESOURCE_INCLUDE = Join-Path $resource[0] 'include'
        VCToolsVersion = $env:VCToolsVersion; WindowsSDKVersion = $env:WindowsSDKVersion
        VSCMD_ARG_TGT_ARCH = $env:VSCMD_ARG_TGT_ARCH
    }
    if ($actual.VSCMD_ARG_TGT_ARCH -cne $manifest.vcvars_args[0] -or
        $actual.WindowsSDKVersion.TrimEnd('\') -cne $manifest.vcvars_args[1] -or
        ('-vcvars_ver=' + $actual.VCToolsVersion) -cne $manifest.vcvars_args[2]) {
        throw 'Selected VC/SDK versions differ'
    }
    Test-OrderedRoots $manifest ([IO.Path]::GetDirectoryName($expectedFile)) $actual
    Test-Tool $Clang $roles.clang_cl
    Test-Tool $Linker $roles.lld_link
    Test-Tool ([Environment]::ProcessPath) $roles.capture_powershell
    [void](Read-PinnedText $expectedFile $ExpectedObservationSha256)

    $result = Get-ReceiptFields $Position $ExpectedObservationSha256 $actual $BeforeReceiptSha256
    if ($Position -ceq 'after') {
        Test-ReceiptPair (Read-FlatRecord (Read-PinnedText $BeforeReceipt $BeforeReceiptSha256)) $result
    }
    Write-FlatReceipt $Receipt $result
}
