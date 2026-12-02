param([string]$FixtureRoot = $env:TEMP)
$ErrorActionPreference = 'Stop'
$producer = Join-Path $PSScriptRoot '../setup/materialize-symlinks-windows.shs'
$source = [IO.File]::ReadAllText((Resolve-Path $producer))
$match = [regex]::Match($source, '(?s)Add-Type -TypeDefinition @"\r?\n(.*?)\r?\n"@')
if (!$match.Success) { throw 'cannot extract materializer native API' }
Add-Type -TypeDefinition $match.Groups[1].Value
# Native observation mirrors path_identity.spl: follow the existing entry,
# request attributes, and identify the target on a volume GUID path.
Add-Type -TypeDefinition @'
using System;
using System.Runtime.InteropServices;
using System.Text;
using Microsoft.Win32.SafeHandles;
public static class MaterializerAliasProbe {
    [DllImport("kernel32.dll", CharSet=CharSet.Unicode, SetLastError=true)]
    public static extern byte CreateSymbolicLinkW(string link, string target, uint flags);
    [DllImport("kernel32.dll", CharSet=CharSet.Unicode, SetLastError=true)]
    public static extern uint GetFileAttributesW(string path);
    [DllImport("kernel32.dll", CharSet=CharSet.Unicode, SetLastError=true)]
    static extern SafeFileHandle CreateFileW(string path, uint access, uint share,
        IntPtr security, uint disposition, uint flags, IntPtr template);
    [DllImport("kernel32.dll", CharSet=CharSet.Unicode, SetLastError=true)]
    static extern uint GetFinalPathNameByHandleW(SafeFileHandle handle, StringBuilder buffer,
        uint capacity, uint flags);
    public static string FinalIdentity(string path) {
        using (var h = CreateFileW(path, 128, 7, IntPtr.Zero, 3, 33554432, IntPtr.Zero)) {
            if (h.IsInvalid) return null;
            var buffer = new StringBuilder(32768);
            uint length = GetFinalPathNameByHandleW(h, buffer, 32768, 1);
            if (length == 0 || length >= 32768) throw new System.ComponentModel.Win32Exception();
            return buffer.ToString();
        }
    }
}
'@
$root = [IO.Path]::GetFullPath((Resolve-Path $FixtureRoot).Path).TrimEnd('\') + '\'
$fixture = Join-Path $root ('materializer-junction-test-' + [guid]::NewGuid().ToString('N'))
$link = Join-Path $fixture 'link'
$fileTypedLink = Join-Path $fixture 'file-typed-link'
$oldBlob = $env:MATERIALIZER_BLOB
$oldJournal = $env:MATERIALIZER_JOURNAL
$held = [Collections.Generic.List[Microsoft.Win32.SafeHandles.SafeFileHandle]]::new()
try {
    [IO.Directory]::CreateDirectory($fixture) | Out-Null
    $target = Join-Path $fixture 'target'
    $other = Join-Path $fixture 'other'
    [IO.Directory]::CreateDirectory($target) | Out-Null
    [IO.Directory]::CreateDirectory($other) | Out-Null
    $env:MATERIALIZER_BLOB = Join-Path $fixture 'blob'
    $env:MATERIALIZER_JOURNAL = Join-Path $fixture 'journal'
    [IO.File]::WriteAllText($env:MATERIALIZER_BLOB, 'target')
    [IO.File]::WriteAllText($link, 'target')
    [MaterializerApi]::Create($link, $target, $true)
    [MaterializerApi]::Validate($link, $target, $true)
    $rejected = $false
    try { [MaterializerApi]::Validate($link, $other, $true) }
    catch { if ($_ -notmatch 'identity.volume-file-id.mismatch') { throw }; $rejected = $true }
    if (!$rejected) { throw 'wrong junction target accepted' }
    $rejected = $false
    try { [MaterializerApi]::ProbeTarget($link) }
    catch { if ($_ -notmatch 'target.reparse') { throw }; $rejected = $true }
    if (!$rejected) { throw 'reparse target accepted' }
    $tampered = Join-Path $fixture 'tampered'
    [IO.File]::WriteAllText($tampered, 'altered')
    $rejected = $false
    try { [MaterializerApi]::Create($tampered, $target, $true) }
    catch { if ($_ -notmatch 'tampered placeholder bytes') { throw }; $rejected = $true }
    if (!$rejected -or [IO.File]::ReadAllText($tampered) -ne 'altered') { throw 'tampered placeholder not preserved' }
    # Exercise actual parent creation and rename under the retained handles.
    $destination = Join-Path $fixture 'new\nested\receipt'
    $parents = [MaterializerApi].GetMethod('Parents', [Reflection.BindingFlags]'NonPublic,Static')
    $arguments = [object[]]::new(4)
    $arguments[0] = $destination.PSObject.BaseObject
    $arguments[1] = $true
    $arguments[2] = $held
    $arguments[3] = $false
    $parents.Invoke($null, $arguments) | Out-Null
    $pending = Join-Path $fixture 'pending'
    [IO.File]::WriteAllText($pending, 'receipt')
    [IO.File]::Move($pending, $destination)
    if ([IO.File]::ReadAllText($destination) -ne 'receipt') { throw 'receipt rename failed' }
    # A checkout may encounter the link before its target directory and create
    # a file-typed symlink. Opening the resolved directory fails on Windows
    # until the canonical materializer normalizes it into a directory junction.
    $created = [MaterializerAliasProbe]::CreateSymbolicLinkW($fileTypedLink, 'target', 2)
    if (!$created) {
        $linkError = [Runtime.InteropServices.Marshal]::GetLastWin32Error()
        if ($linkError -eq 1314 -or $linkError -eq 87) {
            Write-Output "BLOCKED: file-typed symlink creation unavailable (Win32 $linkError)"
            exit 77
        }
        throw "cannot create file-typed symlink (Win32 $linkError)"
    }
    $before = [MaterializerAliasProbe]::GetFileAttributesW($fileTypedLink)
    if (($before -band 0x410) -ne 0x400) { throw 'fixture is not a file-typed reparse point' }
    $targetIdentity = [MaterializerAliasProbe]::FinalIdentity($target)
    if (!$targetIdentity -or !$targetIdentity.StartsWith('\\?\Volume{')) { throw 'target volume identity unavailable' }
    if ([MaterializerAliasProbe]::FinalIdentity($fileTypedLink)) { throw 'file-typed directory alias unexpectedly opens' }
    [MaterializerApi]::NormalizeSymlink($fileTypedLink)
    if ([IO.File]::ReadAllText($fileTypedLink) -ne 'target') { throw 'normalized placeholder differs from tracked target' }
    [MaterializerApi]::Create($fileTypedLink, $target, $true)
    [MaterializerApi]::Validate($fileTypedLink, $target, $true)
    $after = [MaterializerAliasProbe]::GetFileAttributesW($fileTypedLink)
    if (($after -band 0x410) -ne 0x410) { throw 'materialized alias is not a directory reparse point' }
    if ([MaterializerAliasProbe]::FinalIdentity($fileTypedLink) -cne $targetIdentity) { throw 'canonical volume identity differs after materialization' }
    Write-Output 'materializer file-typed directory alias final identity: PASS'
    Write-Output "materializer junction access and receipt parent rename: PASS ($root)"
} finally {
    foreach ($handle in $held) { $handle.Dispose() }
    $env:MATERIALIZER_BLOB = $oldBlob
    $env:MATERIALIZER_JOURNAL = $oldJournal
    if (![IO.Path]::GetFullPath($fixture).StartsWith($root, [StringComparison]::OrdinalIgnoreCase)) { throw 'unsafe fixture cleanup path' }
    # Remove only the junction itself before recursive fixture cleanup.
    if ([IO.Directory]::Exists($link)) { [IO.Directory]::Delete($link, $false) }
    $attributes = [MaterializerAliasProbe]::GetFileAttributesW($fileTypedLink)
    if ($attributes -ne 4294967295) {
        if (($attributes -band 0x10) -ne 0) { [IO.Directory]::Delete($fileTypedLink, $false) }
        else { [IO.File]::Delete($fileTypedLink) }
    }
    if (Test-Path -LiteralPath $fixture) { Remove-Item -LiteralPath $fixture -Recurse -Force }
}
