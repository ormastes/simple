# Mocked owner regressions only. No real registry operation or native product
# execution occurs; no Pester installation is required.
$ErrorActionPreference = 'Stop'
. (Join-Path $PSScriptRoot 'windows-native-crash-registry.ps1')
$checks = 0
function Check-Throws([scriptblock]$Call, [string]$Pattern) {
    $threw = $false
    try { & $Call } catch { if ($_.Exception.Message -notmatch $Pattern) { throw }; $threw = $true }
    if (!$threw) { throw "Expected failure matching $Pattern" }
    $script:checks++
}
$nativeDelete = ${function:Remove-WerManagedValues}
function Test-Path { param($LiteralPath,$ErrorAction) $true }
function Get-Item {
    param($LiteralPath,$ErrorAction)
    $item = [pscustomobject]@{}
    Add-Member -InputObject $item -MemberType ScriptMethod -Name GetValueNames -Value { @('DumpType') }
    $item
}
function Remove-ItemProperty { param($LiteralPath,$Name,$ErrorAction) throw 'mock delete denied' }
Check-Throws { & $nativeDelete 'HKLM:\mock' } 'mock delete denied'
Remove-Item Function:\Test-Path
Remove-Item Function:\Get-Item
Remove-Item Function:\Remove-ItemProperty

function New-MockedState([bool]$Exists = $true) {
    $state = [ordered]@{ key_exists = $Exists; values = [ordered]@{} }
    foreach ($name in $WerManagedNames) { $state.values[$name] = [ordered]@{ present = $false } }
    if ($Exists) { $state.values.DumpType = [ordered]@{ present = $true; kind = 'DWord'; value = [int]1 } }
    $state
}
function Get-WerManagedState([string]$Key) { $script:registry }
function Remove-WerManagedValues([string]$Key) {
    foreach ($name in $WerManagedNames) { $script:registry.values[$name] = [ordered]@{ present = $false } }
}
function Import-WerBackup([string]$Backup, [string]$Private) {
    if ($script:importMode -eq 'denied') { throw 'mock import denied' }
    $script:registry = New-MockedState
    if ($script:importMode -eq 'added') {
        $script:registry.values.DumpCount = [ordered]@{ present = $true; kind = 'DWord'; value = [int]2 }
    } elseif ($script:importMode -eq 'kind') {
        $script:registry.values.DumpType = [ordered]@{ present = $true; kind = 'String'; value = '1' }
    }
}
function Remove-WerNewEmptyKey([string]$Key) {
    if (!$script:keepExtraKey) { $script:registry = New-MockedState $false }
}
$private = Join-Path ([IO.Path]::GetTempPath()) ('wer-registry-checker-' + [guid]::NewGuid().ToString('N'))
New-Item -ItemType Directory -Path $private | Out-Null
try {
    $key = 'HKLM:\SOFTWARE\Microsoft\Windows\Windows Error Reporting\LocalDumps\simple.exe'
    $key | Set-Content -LiteralPath (Join-Path $private 'registry-key.txt')
    Set-Content -LiteralPath (Join-Path $private 'previous.reg') -Value 'mock native registry import marker'
    $script:registry = New-MockedState
    Save-WerManagedState $key $private
    foreach ($mode in @('denied','added','kind')) {
        $script:importMode = $mode
        Check-Throws { Restore-Wer $private } $(if ($mode -eq 'denied') { 'mock import denied' } else { 'verification failed' })
    }
    $script:importMode = 'exact'
    Restore-Wer $private
    $checks++
    Remove-Item -LiteralPath (Join-Path $private 'previous.reg')
    $script:registry = New-MockedState $false
    Save-WerManagedState $key $private
    $script:registry = New-MockedState
    $script:keepExtraKey = $true
    Check-Throws { Restore-Wer $private } 'verification failed'
    $script:keepExtraKey = $false
    Restore-Wer $private
    $checks++
    Write-Output "PASS $checks mocked WER restoration checks; no actual registry writes"
} finally {
    Get-ChildItem -LiteralPath $private -File | ForEach-Object { Remove-Item -LiteralPath $_.FullName }
    Remove-Item -LiteralPath $private
}
