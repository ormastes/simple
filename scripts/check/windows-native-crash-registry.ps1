# Single per-executable WER owner. Imported without side effects for mocked
# checker regressions; no global WER settings or unrelated keys are modified.
$WerManagedNames = @('DumpFolder','DumpType','DumpCount')
function Get-WerManagedState([string]$Key) {
    $exists = Test-Path -LiteralPath $Key -ErrorAction Stop
    $state = [ordered]@{ key_exists = [bool]$exists; values = [ordered]@{} }
    $item = if ($exists) { Get-Item -LiteralPath $Key -ErrorAction Stop } else { $null }
    foreach ($name in $WerManagedNames) {
        if ($exists -and $item.GetValueNames() -contains $name) {
            $state.values[$name] = [ordered]@{ present = $true; kind = $item.GetValueKind($name).ToString();
                value = $item.GetValue($name, $null, [Microsoft.Win32.RegistryValueOptions]::DoNotExpandEnvironmentNames) }
        } else { $state.values[$name] = [ordered]@{ present = $false } }
    }
    $state
}
function Get-WerStateFingerprint($State) {
    # Native PowerShell's typed serialization is a hash preimage only; private
    # state and public diagnostic records remain SDN. Kinds, absent values,
    # arrays, unexpanded strings, and key existence all participate.
    $bytes = [Text.Encoding]::UTF8.GetBytes([Management.Automation.PSSerializer]::Serialize($State, 8))
    $hasher = [Security.Cryptography.SHA256]::Create()
    try { ([BitConverter]::ToString($hasher.ComputeHash($bytes))).Replace('-','').ToLowerInvariant() }
    finally { $hasher.Dispose() }
}
function Save-WerManagedState([string]$Key, [string]$Private) {
    $fingerprint = Get-WerStateFingerprint (Get-WerManagedState $Key)
    @('schema: phase4-private-wer-managed-state/1', ('sha256: ' + $fingerprint)) |
        Set-Content -LiteralPath (Join-Path $Private 'registry-before.sdn') -Encoding utf8
}
function Remove-WerManagedValues([string]$Key) {
    if (!(Test-Path -LiteralPath $Key -ErrorAction Stop)) { return }
    foreach ($name in $WerManagedNames) {
        $item = Get-Item -LiteralPath $Key -ErrorAction Stop
        if ($item.GetValueNames() -contains $name) {
            # Ignore absence only. Permission/provider failures must stop the
            # restore; reg import merges and cannot remove an added value.
            Remove-ItemProperty -LiteralPath $Key -Name $name -ErrorAction Stop
            if ((Get-Item -LiteralPath $Key -ErrorAction Stop).GetValueNames() -contains $name) {
                throw "Managed WER value remained after deletion: $name"
            }
        }
    }
}
function Import-WerBackup([string]$Backup, [string]$Private) {
    & reg.exe import $Backup *> (Join-Path $Private 'registry-restore.log')
    if ($LASTEXITCODE -ne 0) { throw 'Could not restore original per-executable WER registry' }
}
function Remove-WerNewEmptyKey([string]$Key) {
    if (Test-Path -LiteralPath $Key -ErrorAction Stop) {
        $item = Get-Item -LiteralPath $Key -ErrorAction Stop
        if ($item.ValueCount -ne 0 -or $item.SubKeyCount -ne 0) { throw 'Unowned registry change prevents exact restoration' }
        Remove-Item -LiteralPath $Key -ErrorAction Stop
    }
}
function Restore-Wer([string]$Private) {
    $key = (Get-Content -LiteralPath (Join-Path $Private 'registry-key.txt') -Raw).Trim()
    if ($key -notmatch '^HKLM:\\SOFTWARE\\Microsoft\\Windows\\Windows Error Reporting\\LocalDumps\\[^\\]+\.exe$') {
        throw 'Invalid owned per-executable registry key'
    }
    $snapshot = Get-Content -LiteralPath (Join-Path $Private 'registry-before.sdn')
    $matches = @($snapshot | Select-String '^sha256: ([0-9a-f]{64})$')
    if ($matches.Count -ne 1) { throw 'Invalid private WER restoration fingerprint' }
    $expected = $matches[0].Matches[0].Groups[1].Value
    Remove-WerManagedValues $key
    $backup = Join-Path $Private 'previous.reg'
    if (Test-Path -LiteralPath $backup -PathType Leaf) { Import-WerBackup $backup $Private }
    else { Remove-WerNewEmptyKey $key }
    $actual = Get-WerStateFingerprint (Get-WerManagedState $key)
    if ($actual -ne $expected) { throw 'WER managed value/kind/key-existence verification failed after restoration' }
}
