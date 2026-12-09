param(
    [string]$Organization = "",
    [string]$Project = "",
    [switch]$Yes
)
$ErrorActionPreference = "Stop"
$Root = (& git -C (Join-Path $PSScriptRoot "..") rev-parse --show-toplevel).Trim()
function Expand-HomePrefix([string]$Value) {
    if ($Value -eq '{home}') { return $HOME }
    if ($Value.StartsWith('{home}/') -or $Value.StartsWith('{home}\')) {
        return Join-Path $HOME $Value.Substring(7)
    }
    return $Value
}
function Test-SpipeIdentity([string]$Path) {
    $Package = Join-Path $Path "package.json"
    if (-not (Test-Path -LiteralPath $Package -PathType Leaf)) { return $false }
    try {
        $Raw = (Get-Content -Raw -LiteralPath $Package).Trim()
        if (-not $Raw.StartsWith("{") -or -not $Raw.EndsWith("}")) { return $false }
        $Parsed = ConvertFrom-Json -InputObject $Raw -ErrorAction Stop
        $Names = @($Parsed.PSObject.Properties | Where-Object { $_.Name -ceq 'name' })
        return ($Names.Count -eq 1) -and ($Names[0].Value -is [string]) -and ($Names[0].Value -ceq "@simple-lang/spipe")
    } catch { return $false }
}
function Test-SpipeCore([string]$Path) {
    return (Test-SpipeIdentity $Path) -and (Test-Path -LiteralPath (Join-Path $Path "scripts/setup-local-knowledge.ps1") -PathType Leaf)
}
function Get-PhysicalPath([string]$Path, [int]$Depth = 0) {
    if ($Depth -ge 128) { throw "Physical path exceeds resolution bound" }
    if (-not (Test-Path -LiteralPath $Path)) {
        if (Get-Item -Force -LiteralPath $Path -ErrorAction SilentlyContinue) { throw "Unresolved physical path" }
        $Full = [IO.Path]::GetFullPath($Path)
        return Join-Path (Get-PhysicalPath (Split-Path $Full -Parent) ($Depth + 1)) (Split-Path $Full -Leaf)
    }
    $Item = Get-Item -Force -LiteralPath $Path
    if ($Item.LinkType) {
        $Target = @($Item.Target)[0]
        if (-not [IO.Path]::IsPathRooted($Target)) { $Target = Join-Path $Item.Parent.FullName $Target }
        return Get-PhysicalPath $Target ($Depth + 1)
    }
    if (-not $Item.PSIsContainer) { throw "Physical path is not a directory" }
    if ($Item.Parent) { return Join-Path (Get-PhysicalPath $Item.Parent.FullName ($Depth + 1)) $Item.Name }
    return $Item.FullName
}
function Assert-DistinctRoots([string]$Core, [string]$Private) {
    $CorePhysical = (Get-PhysicalPath $Core).TrimEnd([IO.Path]::DirectorySeparatorChar) + [IO.Path]::DirectorySeparatorChar
    $PrivatePhysical = (Get-PhysicalPath $Private).TrimEnd([IO.Path]::DirectorySeparatorChar) + [IO.Path]::DirectorySeparatorChar
    if ($CorePhysical.StartsWith($PrivatePhysical, [StringComparison]::OrdinalIgnoreCase) -or $PrivatePhysical.StartsWith($CorePhysical, [StringComparison]::OrdinalIgnoreCase)) { throw "Core and private workspace must be separate physical roots" }
    if (Test-SpipeIdentity $Private) { throw "Private workspace contains legacy core; migrate existing data explicitly" }
}
$PinnedRoute = ""
$PinnedOid = ""
foreach ($Relative in @(".spipe/common", ".spipe/spipe", ".spipe/spipe_project", ".spipe")) {
    $Escaped = [regex]::Escape($Relative)
    $AllRows = @(& git -C $Root ls-files --stage -- $Relative)
    if ($LASTEXITCODE -ne 0) { throw "Cannot inspect project common gitlink" }
    $Rows = @($AllRows | Where-Object { $_ -match "^160000 [0-9a-f]+ [0-3]`t$Escaped$" })
    if ($Rows.Count -eq 0) { continue }
    if ($Rows.Count -ne 1 -or $PinnedRoute -ne "" -or $Rows[0] -notmatch "^160000 ([0-9a-f]+) 0`t$Escaped$") {
        throw "Ambiguous or unresolved project common gitlink; preserve recorded pins"
    }
    $PinnedRoute = $Relative
    $PinnedOid = $Matches[1]
}
if ($PinnedRoute -ne "") {
    $Pinned = Join-Path $Root $PinnedRoute
    $PinnedItem = Get-Item -Force -LiteralPath $Pinned -ErrorAction SilentlyContinue
    $ParentItem = Get-Item -Force -LiteralPath (Join-Path $Root ".spipe") -ErrorAction SilentlyContinue
    $GitItem = Get-Item -Force -LiteralPath (Join-Path $Pinned ".git") -ErrorAction SilentlyContinue
    if (($PinnedItem -and $PinnedItem.LinkType) -or ($ParentItem -and $ParentItem.LinkType) -or ($GitItem -and $GitItem.LinkType)) { throw "Recorded common gitlink is a link; preserve and repair explicitly" }
    $PinnedPrivate = if ($env:SPIPE_WORKSPACE) { $env:SPIPE_WORKSPACE } else { Join-Path $HOME ".spipe" }
    $PinnedPrivate = Expand-HomePrefix $PinnedPrivate
    if (-not $env:SPIPE_HOME -and -not $env:SPIPE_WORKSPACE -and (Test-SpipeCore (Join-Path $HOME ".spipe")) -and -not (Test-SpipeCore (Join-Path $HOME "spipe"))) {
        $PinnedPrivate = Join-Path $HOME "spipe"
    }
    Assert-DistinctRoots $Pinned $PinnedPrivate
    $NeedsCheckout = $true
    if (Test-Path -LiteralPath (Join-Path $Pinned ".git")) {
        $Dirty = @(& git -C $Pinned status --porcelain=v1 --untracked-files=all)
        if ($LASTEXITCODE -ne 0 -or $Dirty.Count -ne 0) { throw "Recorded common checkout is dirty; preserve it before setup" }
        $Current = (& git -C $Pinned rev-parse HEAD)
        if ($LASTEXITCODE -ne 0) { throw "Cannot inspect recorded common checkout" }
        if ($Current -eq $PinnedOid) { $NeedsCheckout = $false }
        else {
            $IncludingIgnored = @(& git -C $Pinned status --porcelain=v1 --untracked-files=all --ignored=matching)
            if ($LASTEXITCODE -ne 0 -or $IncludingIgnored.Count -ne 0) { throw "Changing recorded common pin could overwrite ignored local content; preserve it" }
        }
    }
    if ($NeedsCheckout) {
        & git -C $Root submodule update --init --checkout -- $PinnedRoute
        if ($LASTEXITCODE -ne 0) { throw "Cannot initialize recorded common pin" }
    }
    $Actual = (& git -C $Pinned rev-parse HEAD)
    if ($LASTEXITCODE -ne 0 -or $Actual -ne $PinnedOid -or -not (Test-SpipeCore $Pinned)) {
        throw "Recorded common pin or package identity is invalid"
    }
    $PreviousCore = $env:SPIPE_HOME
    $PreviousWorkspace = $env:SPIPE_WORKSPACE
    try {
        $env:SPIPE_HOME = $Pinned
        $env:SPIPE_WORKSPACE = $PinnedPrivate
        & (Join-Path $Pinned "scripts/setup-local-knowledge.ps1") -Mode project -Destination $Root -Organization $Organization -Project $Project -Yes:$Yes
    } finally {
        $env:SPIPE_HOME = $PreviousCore
        $env:SPIPE_WORKSPACE = $PreviousWorkspace
    }
    return
}
$CommonHome = if ($env:SPIPE_HOME) { $env:SPIPE_HOME } else { Join-Path $HOME "spipe" }
$PrivateHome = if ($env:SPIPE_WORKSPACE) { $env:SPIPE_WORKSPACE } else { Join-Path $HOME ".spipe" }
$CommonHome = Expand-HomePrefix $CommonHome
$PrivateHome = Expand-HomePrefix $PrivateHome
if (-not $env:SPIPE_HOME -and -not $env:SPIPE_WORKSPACE -and
        -not (Test-SpipeCore $CommonHome) -and (Test-SpipeCore (Join-Path $HOME ".spipe"))) {
    $CommonHome = Join-Path $HOME ".spipe"
    $PrivateHome = Join-Path $HOME "spipe"
    Write-Warning "Using existing reversed home layout; migrate explicitly"
}
$PrivateRoute = Join-Path $PrivateHome "common"
$CommonRoute = Join-Path $Root ".spipe/common"
if (Test-SpipeCore $CommonHome) {
    Assert-DistinctRoots $CommonHome $PrivateHome
    foreach ($Route in @($PrivateRoute, $CommonRoute)) {
        $Target = if ($Route -eq $PrivateRoute) { $CommonHome } else { $PrivateRoute }
        New-Item -ItemType Directory -Force -Path (Split-Path $Route -Parent) | Out-Null
        if (-not (Get-Item -Force -LiteralPath $Route -ErrorAction SilentlyContinue)) {
            $LinkType = if ($env:OS -eq "Windows_NT") { "Junction" } else { "SymbolicLink" }
            New-Item -ItemType $LinkType -Path $Route -Target $Target | Out-Null
        }
        if ((Get-PhysicalPath $Route) -ne (Get-PhysicalPath $CommonHome)) { throw "$Route does not resolve to $CommonHome; preserve and migrate existing data explicitly" }
    }
    $PreviousCore = $env:SPIPE_HOME
    $PreviousWorkspace = $env:SPIPE_WORKSPACE
    try {
        $env:SPIPE_HOME = $CommonHome
        $env:SPIPE_WORKSPACE = $PrivateHome
        & (Join-Path $CommonHome "scripts/setup-local-knowledge.ps1") -Mode project -Destination $Root -Organization $Organization -Project $Project -Yes:$Yes
    } finally {
        $env:SPIPE_HOME = $PreviousCore
        $env:SPIPE_WORKSPACE = $PreviousWorkspace
    }
} else { throw "Install canonical common at $CommonHome; no usable project common gitlink is recorded" }
