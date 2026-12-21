param(
    [Parameter(Mandatory = $true)] [string] $Before,
    [Parameter(Mandatory = $true)] [ValidatePattern('(?-i)\A[0-9a-f]{64}\z')] [string] $BeforeReceiptSha256,
    [Parameter(Mandatory = $true)] [ValidatePattern('(?-i)\A[0-9a-f]{64}\z')] [string] $BeforeCliSha256,
    [Parameter(Mandatory = $true)] [string] $BeforeHost,
    [Parameter(Mandatory = $true)] [string] $After,
    [Parameter(Mandatory = $true)] [ValidatePattern('(?-i)\A[0-9a-f]{64}\z')] [string] $AfterReceiptSha256,
    [Parameter(Mandatory = $true)] [ValidatePattern('(?-i)\A[0-9a-f]{64}\z')] [string] $AfterCliSha256,
    [Parameter(Mandatory = $true)] [string] $AfterHost
)

$ErrorActionPreference = 'Stop'
$literalTree = '9b3736a0048870a096f33669c34d19844bbc3198'
$runtimeCountTree = '33734e708cfc7ccab9b9cd7e8fcfa6920fe198bb'
$cases = @('typed_placeholder', 'typed_explicit', 'typed_named',
    'untyped_placeholder', 'untyped_explicit', 'untyped_named')
$workloads = @(0, 128)

function Read-Measurement([string] $Path, [string] $ReceiptDigest, [string] $CliDigest) {
    $resolved = (Resolve-Path -LiteralPath $Path).Path
    $reader = [IO.BinaryReader]::new([IO.File]::OpenRead($resolved))
    try { $bytes = $reader.ReadBytes(65537) }
    finally { $reader.Dispose() }
    if ($bytes.Length -gt 65536) { throw "${Path}: receipt exceeds the size limit" }

    $hasher = [Security.Cryptography.SHA256]::Create()
    try { $actual = [BitConverter]::ToString($hasher.ComputeHash($bytes)).Replace('-', '').ToLowerInvariant() }
    finally { $hasher.Dispose() }
    if ($actual -cne $ReceiptDigest) { throw "${Path}: receipt SHA-256 mismatch" }

    $ascii = [Text.Encoding]::GetEncoding('us-ascii', [Text.EncoderFallback]::ExceptionFallback,
        [Text.DecoderFallback]::ExceptionFallback)
    $lines = $ascii.GetString($bytes) -split '\r?\n'
    $version = switch -CaseSensitive ($lines[0]) {
        'schema: simple-compact-callback-measurement-v2' { 'v2' }
        'schema: simple-compact-callback-measurement-v3' { 'v3' }
        default { throw "${Path}: unknown compact callback measurement schema" }
    }
    $sourceTree = if ($version -ceq 'v3') { $runtimeCountTree } else { $literalTree }
    $header = @(
        "schema: simple-compact-callback-measurement-$version"
        "source_tree: $sourceTree"
        "cli_sha256: $CliDigest"
        'host_os: windows'
        'host_arch: X64'
        'mode: interpreter'
        'peak_scope: cli_process_lifetime'
        'peak_counter: K32GetProcessMemoryInfo.PeakWorkingSetSize'
        if ($version -ceq 'v3') {
            'pair_input: SIMPLE_COMPACT_CALLBACK_CALLS'
            'pair_source: "src/<case>.spl"'
            'pair_stdout: "0=0,128=8256"'
        }
        'samples |case, iteration, calls, wall_ms, peak_working_set_bytes, status|'
    )
    if ($lines.Length -le $header.Length -or $lines[-1] -cne '') {
        throw "${Path}: incomplete $version receipt"
    }
    for ($line = 0; $line -lt $header.Length; $line++) {
        if ($lines[$line] -cne $header[$line]) {
            throw "${Path}: incompatible $version schema, fixture, CLI digest, or measurement scope"
        }
    }

    $rows = @{}
    $samples = 0
    $rowEnd = $lines.Length - 1
    if ($version -ceq 'v3') {
        if ($lines[-2] -cne 'complete: true') { throw "${Path}: runtime-count measurement is incomplete" }
        $rowEnd--
    }
    $pattern = '\A    ([a-z_]+), ([1-9][0-9]?), (0|128), (0|[1-9][0-9]{0,17}), ([1-9][0-9]{0,17}), pass\z'
    for ($line = $header.Length; $line -lt $rowEnd; $line++) {
        if ($lines[$line] -cnotmatch $pattern -or $Matches[1] -cnotin $cases) {
            throw "${Path}:$($line + 1): invalid or nonpassing measurement row"
        }
        $iteration = [int] $Matches[2]
        $key = "$($Matches[1])/$iteration/$($Matches[3])"
        if ($rows.ContainsKey($key)) { throw "${Path}:$($line + 1): duplicate measurement key $key" }
        $rows[$key] = @{ Wall = [long] $Matches[4]; Peak = [long] $Matches[5] }
        $samples = [Math]::Max($samples, $iteration)
    }

    if ($samples -lt 3 -or $samples -gt 30 -or $rows.Count -ne ($samples * $cases.Count * $workloads.Count)) {
        throw "${Path}: expected 3-30 contiguous iterations with every passing workload pair"
    }
    return @{ Rows = $rows; Samples = $samples; Version = $version; SourceTree = $sourceTree }
}

function Get-Median([long[]] $Values) {
    $sorted = @($Values | Sort-Object)
    $middle = [int] [Math]::Floor($sorted.Length / 2)
    if ($sorted.Length % 2) { return $sorted[$middle] }
    $median = ([decimal] $sorted[$middle - 1] + [decimal] $sorted[$middle]) / 2
    return $median.ToString([Globalization.CultureInfo]::InvariantCulture)
}

try {
    if (!$BeforeHost.Trim() -or $BeforeHost -cne $AfterHost -or $BeforeHost -cnotmatch '\A[ -~]+\z') {
        throw 'The recorded host and toolchain labels must match and be nonempty printable ASCII'
    }
    if ($BeforeCliSha256 -ceq $AfterCliSha256) {
        throw 'A before-and-after comparison requires distinct CLI digests'
    }
    $first = Read-Measurement $Before $BeforeReceiptSha256 $BeforeCliSha256
    $second = Read-Measurement $After $AfterReceiptSha256 $AfterCliSha256
    if ($first.Version -cne $second.Version) { throw 'The measurement methods differ' }
    if ($first.Samples -ne $second.Samples) { throw 'The sample counts differ' }
} catch {
    [Console]::Error.WriteLine("compact callback comparison: $($_.Exception.Message)")
    exit 2
}

$iterations = 1..$first.Samples
if ($first.Version -ceq 'v3') {
    'schema: simple-compact-callback-comparison-v2'
    'measurement_schema: simple-compact-callback-measurement-v3'
} else {
    'schema: simple-compact-callback-comparison-v1'
}
@"
host_label: $(ConvertTo-Json -Compress -InputObject $BeforeHost)
source_tree: $($first.SourceTree)
host_os: windows
host_arch: X64
mode: interpreter
peak_scope: cli_process_lifetime
peak_counter: K32GetProcessMemoryInfo.PeakWorkingSetSize
before_cli_sha256: $BeforeCliSha256
after_cli_sha256: $AfterCliSha256
before_receipt_sha256: $BeforeReceiptSha256
after_receipt_sha256: $AfterReceiptSha256
iterations: $($first.Samples)
raw |revision, case, iteration, calls, wall_ms, peak_working_set_bytes|
"@
$runs = [ordered] @{ before = $first.Rows; after = $second.Rows }
foreach ($revision in $runs.Keys) {
    foreach ($case in $cases) {
        foreach ($iteration in $iterations) {
            foreach ($calls in $workloads) {
                $row = $runs[$revision]["$case/$iteration/$calls"]
                "    $revision, $case, $iteration, $calls, $($row.Wall), $($row.Peak)"
            }
        }
    }
}

'medians |case, calls, before_wall_ms, after_wall_ms, before_peak_bytes, after_peak_bytes|'
foreach ($case in $cases) {
    foreach ($calls in $workloads) {
        $beforeRows = @($iterations | ForEach-Object { $first.Rows["$case/$_/$calls"] })
        $afterRows = @($iterations | ForEach-Object { $second.Rows["$case/$_/$calls"] })
        "    $case, $calls, $(Get-Median $beforeRows.Wall), $(Get-Median $afterRows.Wall), $(Get-Median $beforeRows.Peak), $(Get-Median $afterRows.Peak)"
    }
}

'paired_wall |case, iteration, before_128_minus_0_ms, after_128_minus_0_ms, change_ms|'
foreach ($case in $cases) {
    foreach ($iteration in $iterations) {
        $beforeDelta = $first.Rows["$case/$iteration/128"].Wall - $first.Rows["$case/$iteration/0"].Wall
        $afterDelta = $second.Rows["$case/$iteration/128"].Wall - $second.Rows["$case/$iteration/0"].Wall
        "    $case, $iteration, $beforeDelta, $afterDelta, $($afterDelta - $beforeDelta)"
    }
}
