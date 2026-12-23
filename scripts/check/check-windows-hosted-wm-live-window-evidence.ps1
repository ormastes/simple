# Live-window evidence for the production hosted WM on Windows.
#
# Opens the real 1024x720 winit window, drives it through the evidence input
# protocol, and asserts on the pixels it presented. Input never touches the OS
# mouse or keyboard: every event goes through the protocol file, and the only
# window messages sent are to the window this script started.
#
# Two pixel sources are kept apart in the report:
#   framebuffer = the pixel buffer the WM reports as presented (.ppm)
#   window      = PrintWindow of this script's own HWND (.png)
# The scene (four internal windows) and the theme are data: the scene is a file
# that the WM reads, and each theme runs in its own working folder with a copy
# of config/themes whose default theme is changed.
#
# Known limit: theme transitions are not painted in local windows yet, so hover,
# press and focus jump (hover_transition=jump in the result; it does not fail).
# See doc/05_design/ui/hosted_wm_session_owned_page_frame.md.
#
# A vulkan-window run passes only if the swapchain was adopted and never fell
# back; the entry's own `fallback=false` text is a constant and is not used.
[CmdletBinding()]
param(
    [string]$Exe,
    [ValidateSet('software', 'cpu', 'cpu_simd', 'vulkan-window')][string[]]$Backend = @('software', 'vulkan-window'),
    [string[]]$Theme = @('liquid_light', 'liquid_dark', 'glass_light', 'glass_dark'),
    [string]$Scene = 'test/fixtures/hosted_wm_live_scene.txt',
    [string]$WinitDll = $env:SIMPLE_SPL_WINIT_PATH,
    [string]$VulkanProvider = $env:SIMPLE_VULKAN_PROVIDER_PATH,
    [string]$VulkanIcd = $env:VK_DRIVER_FILES,
    [string]$OutDir = 'build/windows-hosted-wm-live-window-evidence',
    [int]$FirstFrameTimeoutSec = 180,
    [int]$StepTimeoutSec = 60,
    [int]$LatencyEvents = 24,
    [double]$MemoryCapGB = 8,
    # Negative run: page content is given this theme instead of the requested
    # one, and the run passes only if the theme-content check then fails.
    [string]$WrongContentTheme = '',
    # Only the first frame, its page theme and the backend; no input, no times.
    [switch]$FirstFrameOnly,
    # Written into the result, for example 'under load'.
    [string]$TimingNote = '',
    [string]$AssetsDir = '',
    # Tests the theme-content check on made-up frames; opens no window.
    [switch]$SelfTest
)
$ErrorActionPreference = 'Stop'
Set-StrictMode -Version Latest
if (-not $IsWindows) { throw 'Windows is required' }
Set-Location (Join-Path $PSScriptRoot '../..')
$Root = (Get-Location).Path
if (!$AssetsDir) { $AssetsDir = "$Root/assets" }
if (!$SelfTest) {
    if (!(Test-Path "$AssetsDir/fonts")) { throw "no fonts folder in $AssetsDir; set -AssetsDir" }
    $AssetsDir = (Resolve-Path -LiteralPath $AssetsDir).Path
    if (!$Exe) { throw 'Set -Exe to the hosted WM executable' }
    $Scene = (Resolve-Path -LiteralPath $Scene).Path
    $Exe = (Resolve-Path -LiteralPath $Exe).Path
    if (!$WinitDll -or !(Test-Path -LiteralPath $WinitDll)) { throw 'Set -WinitDll or SIMPLE_SPL_WINIT_PATH to libspl_winit.dll' }
    $OutDir = (New-Item -ItemType Directory -Force -Path $OutDir).FullName
}

Add-Type -AssemblyName System.Drawing
# Newer PowerShell builds split System.Drawing.Common's interfaces into these.
$drawingRefs = @('System.Drawing.Common', 'System.Drawing.Primitives', 'System.Collections', 'System.Runtime', 'System.Threading', 'System.Diagnostics.Process', 'System.ComponentModel.Primitives') +
    @(Get-ChildItem -Path $PSHOME -Filter 'System.Private.Windows.*.dll' | ForEach-Object FullName)
Add-Type -ReferencedAssemblies $drawingRefs -TypeDefinition @'
using System; using System.Collections.Generic; using System.Drawing; using System.Drawing.Imaging;
using System.IO; using System.Runtime.InteropServices; using System.Text;
public class WmFrame {
    public int W, H; public byte[] Rgb;
    public static WmFrame Load(string path) {
        byte[] d = File.ReadAllBytes(path); int p = 0; string[] t = new string[4];
        for (int i = 0; i < 4; i++) { int s = p; while (p < d.Length && d[p] > 32) p++; t[i] = Encoding.ASCII.GetString(d, s, p - s); p++; }
        if (t[0] != "P6" || t[3] != "255") return null;
        var f = new WmFrame { W = int.Parse(t[1]), H = int.Parse(t[2]) };
        if (d.Length - p != f.W * f.H * 3) return null;
        f.Rgb = new byte[d.Length - p]; Buffer.BlockCopy(d, p, f.Rgb, 0, f.Rgb.Length); return f;
    }
    // changed pixels inside [x,y,w,h] and everywhere else
    public static int[] Diff(WmFrame a, WmFrame b, int x, int y, int w, int h) {
        if (a.W != b.W || a.H != b.H) return new[] { -1, -1 };
        int inside = 0, outside = 0;
        for (int r = 0; r < a.H; r++) for (int c = 0; c < a.W; c++) {
            int i = (r * a.W + c) * 3;
            if (a.Rgb[i] == b.Rgb[i] && a.Rgb[i+1] == b.Rgb[i+1] && a.Rgb[i+2] == b.Rgb[i+2]) continue;
            if (c >= x && c < x + w && r >= y && r < y + h) inside++; else outside++;
        }
        return new[] { inside, outside };
    }
    // largest difference of one colour channel inside [x,y,w,h]
    public static int MaxStep(WmFrame a, WmFrame b, int x, int y, int w, int h) {
        int most = 0;
        for (int r = Math.Max(0, y); r < Math.Min(a.H, y + h); r++) for (int c = Math.Max(0, x); c < Math.Min(a.W, x + w); c++)
            for (int k = 0; k < 3; k++) most = Math.Max(most, Math.Abs(a.Rgb[(r * a.W + c) * 3 + k] - b.Rgb[(r * a.W + c) * 3 + k]));
        return most;
    }
    public int Count(int x, int y, int w, int h, int rgb) {
        int n = 0;
        for (int r = Math.Max(0, y); r < Math.Min(H, y + h); r++) for (int c = Math.Max(0, x); c < Math.Min(W, x + w); c++) {
            int i = (r * W + c) * 3;
            if (((Rgb[i] << 16) | (Rgb[i+1] << 8) | Rgb[i+2]) == rgb) n++;
        }
        return n;
    }
    // width from the first to the last column that holds dark pixels
    public int InkWidth(int x, int y, int w, int h) {
        int first = -1, last = -1;
        for (int c = Math.Max(0, x); c < Math.Min(W, x + w); c++) for (int r = Math.Max(0, y); r < Math.Min(H, y + h); r++) {
            int i = (r * W + c) * 3;
            if (Math.Max(Rgb[i], Math.Max(Rgb[i+1], Rgb[i+2])) < 160) { if (first < 0) first = c; last = c; break; }
        }
        return first < 0 ? 0 : last - first + 1;
    }
    public int Colors() { var s = new HashSet<int>(); for (int i = 0; i < Rgb.Length; i += 3) s.Add((Rgb[i] << 16) | (Rgb[i+1] << 8) | Rgb[i+2]); return s.Count; }
    public void SavePng(string path) {
        using (var bmp = new Bitmap(W, H, PixelFormat.Format24bppRgb)) {
            var bd = bmp.LockBits(new Rectangle(0, 0, W, H), ImageLockMode.WriteOnly, bmp.PixelFormat);
            var row = new byte[W * 3];
            for (int r = 0; r < H; r++) {
                for (int c = 0; c < W; c++) { int i = (r * W + c) * 3; row[c*3] = Rgb[i+2]; row[c*3+1] = Rgb[i+1]; row[c*3+2] = Rgb[i]; }
                Marshal.Copy(row, 0, bd.Scan0 + r * bd.Stride, row.Length);
            }
            bmp.UnlockBits(bd); bmp.Save(path, ImageFormat.Png);
        }
    }
}
// Read-only queries of the desktop state, and a keep-awake request that ends
// with the calling thread. No power setting is changed.
public static class WmDesk {
    [DllImport("kernel32.dll")] public static extern uint SetThreadExecutionState(uint flags);
    [DllImport("wtsapi32.dll")] static extern bool WTSQuerySessionInformationW(IntPtr server, int session, int cls, out IntPtr buf, out int bytes);
    [DllImport("wtsapi32.dll")] static extern void WTSFreeMemory(IntPtr p);
    delegate uint PowerProc(IntPtr ctx, uint type, IntPtr setting);
    [StructLayout(LayoutKind.Sequential)] struct Subscribe { public PowerProc Callback; public IntPtr Context; }
    [DllImport("powrprof.dll")] static extern uint PowerSettingRegisterNotification(ref Guid g, uint flags, ref Subscribe s, out IntPtr h);
    [DllImport("powrprof.dll")] static extern uint PowerSettingUnregisterNotification(IntPtr h);
    // "on", "off", "dimmed" or "unknown"; Windows reports the current value on registration.
    public static string Display() {
        int state = -1; var got = new System.Threading.ManualResetEventSlim();
        PowerProc cb = (c, t, p) => { state = Marshal.ReadInt32(p, 20); got.Set(); return 0; };
        var g = new Guid("6fe69556-704a-47a0-8f24-c28d936fda47"); var s = new Subscribe { Callback = cb }; IntPtr h;
        if (PowerSettingRegisterNotification(ref g, 2, ref s, out h) != 0) return "unknown";
        got.Wait(2000); PowerSettingUnregisterNotification(h); GC.KeepAlive(cb);
        return state == 0 ? "off" : state == 1 ? "on" : state == 2 ? "dimmed" : "unknown";
    }
    // "yes", "no" or "unknown", for the session of this process.
    public static string Locked() {
        IntPtr p; int n; int id = System.Diagnostics.Process.GetCurrentProcess().SessionId;
        if (!WTSQuerySessionInformationW(IntPtr.Zero, id, 25, out p, out n)) return "unknown";
        try { if (n < 20 || Marshal.ReadInt32(p, 0) != 1) return "unknown"; int f = Marshal.ReadInt32(p, 16); return f == 0 ? "yes" : f == 1 ? "no" : "unknown"; }
        finally { WTSFreeMemory(p); }
    }
}
public static class WmWin {
    [StructLayout(LayoutKind.Sequential)] public struct RECT { public int L, T, R, B; }
    delegate bool EnumProc(IntPtr h, IntPtr l);
    [DllImport("user32.dll")] static extern bool EnumWindows(EnumProc p, IntPtr l);
    [DllImport("user32.dll")] static extern uint GetWindowThreadProcessId(IntPtr h, out uint pid);
    [DllImport("user32.dll", CharSet = CharSet.Unicode)] static extern int GetWindowText(IntPtr h, StringBuilder s, int n);
    [DllImport("user32.dll")] public static extern bool GetWindowRect(IntPtr h, out RECT r);
    [DllImport("user32.dll")] public static extern bool GetClientRect(IntPtr h, out RECT r);
    [DllImport("user32.dll")] public static extern bool IsIconic(IntPtr h);
    [DllImport("user32.dll")] public static extern bool ShowWindowAsync(IntPtr h, int cmd);
    [DllImport("user32.dll")] public static extern bool PostMessage(IntPtr h, uint m, IntPtr w, IntPtr l);
    [DllImport("user32.dll")] public static extern bool SetWindowPos(IntPtr h, IntPtr after, int x, int y, int w, int t, uint flags);
    [DllImport("user32.dll")] static extern bool PrintWindow(IntPtr h, IntPtr dc, uint flags);
    public static IntPtr Find(int pid, string title) {
        IntPtr hit = IntPtr.Zero;
        EnumWindows((h, l) => { uint p; GetWindowThreadProcessId(h, out p); if (p != (uint)pid) return true;
            var s = new StringBuilder(256); GetWindowText(h, s, 256); if (s.ToString() == title) { hit = h; return false; } return true; }, IntPtr.Zero);
        return hit;
    }
    // PW_CLIENTONLY | PW_RENDERFULLCONTENT; returns the number of distinct colors.
    public static int Capture(IntPtr h, string path) {
        RECT r; if (!GetClientRect(h, out r) || r.R <= 0 || r.B <= 0) return 0;
        using (var bmp = new Bitmap(r.R, r.B, PixelFormat.Format24bppRgb)) {
            bool ok; using (var g = Graphics.FromImage(bmp)) { IntPtr dc = g.GetHdc(); ok = PrintWindow(h, dc, 3); g.ReleaseHdc(dc); }
            if (!ok) return 0;
            bmp.Save(path, ImageFormat.Png);
            var s = new HashSet<int>(); for (int y = 0; y < r.B; y += 2) for (int x = 0; x < r.R; x += 2) s.Add(bmp.GetPixel(x, y).ToArgb());
            return s.Count;
        }
    }
}
'@

function Percentile([long[]]$Values, [double]$P) {
    # Same rank rule as check-wm-retained-web2d-perf-evidence.shs.
    $sorted = @($Values | Sort-Object); $n = $sorted.Count
    if ($n -eq 0) { return $null }
    $rank = if ($P -eq 0.5) { [Math]::Floor(($n + 1) / 2) } else { [Math]::Max(1, [Math]::Floor($n * $P)) }
    $sorted[[int]$rank - 1]
}

# The scene's form page paints two 40x36 swatches with var(--ui-accent) and
# var(--ui-fg). Their pixels show which theme the page content really got; the
# start-up line only names the theme of the window frames.
function Get-ThemeColors([string]$ThemeId) {
    $css = [IO.File]::ReadAllText("$Root/config/themes/$ThemeId/base.css"); $out = @{}
    foreach ($name in 'accent', 'fg') {
        if ($css -notmatch "(?m)^\s*--ui-${name}:\s*#([0-9a-fA-F]{6})\s*;") { throw "theme $ThemeId has no opaque --ui-$name" }
        $out[$name] = [Convert]::ToInt32($Matches[1], 16)
    }
    $out
}
# The renderer's order trace names every compute flush and the first operation that fell back to the CPU.
# Its cpu_fallback flag is never cleared again. Newer builds trace each later fallback as cpu-fallback-again;
# in older ones the flag cannot show whether another one followed (Unclear).
function Read-VulkanWork([string[]]$Lines) {
    $done = 0; $bad = @(); $unclear = 0
    foreach ($line in $Lines) {
        if ($line -match '\[vk-order\] (cpu-fallback-first|cpu-fallback-again|flush-fail) ') { $bad += $line; continue }
        if ($line -notmatch '\[vk-order\] flush site=\S* rc=(-?\d+) pending_n=(\d+) font_n=(\d+) ') { continue }
        $rc = [int]$Matches[1]; $work = [int]$Matches[2] + [int]$Matches[3]
        if ($line -match 'cpu_fallback=true') { $unclear++ }
        if ($rc -le 0) { $bad += $line } elseif ($work -gt 0) { $done++ }
    }
    return @{ Done = $done; Bad = $bad; Unclear = $unclear }
}

function Test-ThemeContent($Frame, [int]$PageX, [int]$PageY, [string]$ThemeId) {
    $c = Get-ThemeColors $ThemeId
    $accent = $Frame.Count($PageX + 344, $PageY + 96, 40, 36, $c.accent); $fg = $Frame.Count($PageX + 344, $PageY + 144, 40, 36, $c.fg)
    @{ ok = ($accent -ge 1300 -and $fg -ge 1300); detail = ('accent=#{0:x6} pixels={1} fg=#{2:x6} pixels={3} of 1440' -f $c.accent, $accent, $c.fg, $fg) }
}
# "Quilt Mom" at 28 px and weight 500: 130 px of ink in Nunito by the advances in
# the font file, 126 or less and 136 or more in every other bundled font.
function Test-ThemeFont($Frame, [int]$PageX, [int]$PageY) {
    $ink = $Frame.InkWidth($PageX + 200, $PageY + 168, 190, 44)
    @{ ok = ($ink -ge 128 -and $ink -le 132); detail = "ink_width=$ink wanted=128..132" }
}
# Why a look at the real window is not possible now; empty when it is.
function Get-NoScreenReason([string]$Locked, [string]$Display) {
    if ($Locked -eq 'yes') { 'session locked' } elseif ($Display -eq 'off') { 'display off' } else { '' }
}
# A check that needs the real window: a miss counts against the window manager
# only when the window could be seen.
function Get-ScreenVerdict([bool]$Ok, [string]$NoScreen) {
    if ($Ok) { 'pass' } elseif ($NoScreen) { "not run: $NoScreen" } else { 'FAIL' }
}
if ($SelfTest) {
    $good = '[vk-order] flush site=present rc=1 pending_n=12 font_n=0 dirty=true cpu_fallback=false completion_unknown=false'
    $vkCases = @(
        @{ Lines = @($good); Done = 1; Bad = 0 }, @{ Lines = @('no trace'); Done = 0; Bad = 0 }
        @{ Lines = @(($good -replace 'pending_n=12', 'pending_n=0')); Done = 0; Bad = 0 }, @{ Lines = @(($good -replace 'rc=1', 'rc=-1')); Done = 0; Bad = 1 }
        @{ Lines = @('[vk-order] cpu-fallback-again frame=9 reason=text', $good); Done = 1; Bad = 1 }
        @{ Lines = @($good, '[vk-order] cpu-fallback-first reason=gradient'); Done = 1; Bad = 1 }, @{ Lines = @(($good -replace 'cpu_fallback=false', 'cpu_fallback=true')); Done = 1; Bad = 0; Unclear = 1 }
    )
    foreach ($c in $vkCases) {
        $w = Read-VulkanWork $c.Lines
        if ($w.Done -ne $c.Done -or $w.Bad.Count -ne $c.Bad -or $w.Unclear -ne $(if ($c.Contains('Unclear')) { $c.Unclear } else { 0 })) { "self-test FAIL vulkan work: $($c.Lines -join ' / ') gave done=$($w.Done) bad=$($w.Bad.Count) unclear=$($w.Unclear)"; exit 1 }
    }
    "vulkan work reader: $($vkCases.Count) cases right"
    $cases = @(($true, 'no', 'on', 'pass'), ($false, 'no', 'on', 'FAIL'), ($false, 'unknown', 'unknown', 'FAIL'), ($false, 'yes', 'on', 'not run: session locked'),
        ($false, 'no', 'off', 'not run: display off'), ($false, 'yes', 'off', 'not run: session locked'), ($true, 'yes', 'off', 'pass'))
    foreach ($c in $cases) {
        $got = Get-ScreenVerdict $c[0] (Get-NoScreenReason $c[1] $c[2])
        if ($got -ne $c[3]) { "self-test FAIL seen=$($c[0]) locked=$($c[1]) display=$($c[2]) gave '$got'"; exit 1 }
    }
    "windows_hosted_wm_live_window desktop now: locked=$([WmDesk]::Locked()) display=$([WmDesk]::Display())"
    $all = @(Get-ChildItem "$Root/config/themes" -Directory | Where-Object { Test-Path "$($_.FullName)/theme.sdn" } | ForEach-Object Name)
    $wrong = 0; $right = 0; $rejected = 0
    foreach ($painted in $all) {
        $c = Get-ThemeColors $painted
        $f = [WmFrame]::new(); $f.W = 440; $f.H = 260; $f.Rgb = [byte[]]::new(440 * 260 * 3)
        foreach ($part in @(96, $c.accent), @(144, $c.fg)) {
            for ($y = 0; $y -lt 36; $y++) { for ($x = 0; $x -lt 40; $x++) {
                $i = (($part[0] + $y + 10) * 440 + 344 + $x + 10) * 3
                $f.Rgb[$i] = $part[1] -shr 16; $f.Rgb[$i + 1] = ($part[1] -shr 8) -band 255; $f.Rgb[$i + 2] = $part[1] -band 255
            } }
        }
        foreach ($id in $Theme) {
            $got = (Test-ThemeContent $f 10 10 $id).ok
            if ($got -ne ($id -eq $painted)) { $wrong++; "self-test FAIL requested=$id painted=$painted accepted=$got" } elseif ($got) { $right++ } else { $rejected++ }
        }
    }
    "windows_hosted_wm_live_window self-test accepted=$right rejected=$rejected wrong=$wrong themes=$($all -join ',')"
    exit [int]($wrong -gt 0 -or $right -ne $Theme.Count)
}

# The WM reads themes and fonts relative to its working folder.
function New-ThemeFolder([string]$ThemeId) {
    $work = Join-Path $OutDir "work-$ThemeId"
    $null = New-Item -ItemType Directory -Force -Path "$work/config"
    if (Test-Path "$work/config/themes") { Remove-Item -Recurse -Force "$work/config/themes" }
    Copy-Item -Recurse "$Root/config/themes" "$work/config/themes"
    if (!(Test-Path "$work/assets")) { $null = New-Item -ItemType Junction -Path "$work/assets" -Target $AssetsDir }
    $registry = "$work/config/themes/theme.sdn"; $body = [IO.File]::ReadAllText($registry)
    if ($body -notmatch "(?m)^    ${ThemeId}: ") { throw "theme $ThemeId is not in config/themes/theme.sdn" }
    $body = $body -replace '(?m)^default_theme: \S+', "default_theme: $ThemeId"
    if ($WrongContentTheme) { $body = $body -replace '(?m)^aliases:', "aliases:`n    ${ThemeId}: $WrongContentTheme" }
    [IO.File]::WriteAllText($registry, $body)
    $work
}

function Invoke-BackendRun([string]$Name, [string]$ThemeId) {
    $work = New-ThemeFolder $ThemeId
    $dir = (New-Item -ItemType Directory -Force -Path (Join-Path $OutDir "$Name-$ThemeId$(if ($WrongContentTheme) { "-as-$WrongContentTheme" })")).FullName
    Get-ChildItem -LiteralPath $dir -File | Remove-Item -Force
    $snap = "$dir/live.json"; $cap = "$dir/live.ppm"; $cmd = "$dir/command"; $samples = "$dir/frame_samples_ns.txt"
    $checks = [ordered]@{}; $latency = [Collections.Generic.List[long]]::new()
    $script:nonce = 0
    $result = [ordered]@{ backend = $Name; theme = $ThemeId; theme_sha256 = ''; status = 'fail'; reason = ''; timing_note = $TimingNote
        locked_at_start = [WmDesk]::Locked(); display_at_start = [WmDesk]::Display() }

    $vars = @{
        SIMPLE_GUI_BACKEND = $Name; SIMPLE_HOSTED_WM_SCENE_PATH = $Scene; SIMPLE_HOSTED_WM_LIVE_SECONDS = '3000'; SIMPLE_SPL_WINIT_PATH = $WinitDll
        SIMPLE_WM_EVIDENCE_SNAPSHOT_PATH = $snap; SIMPLE_WM_EVIDENCE_CAPTURE_PATH = $cap
        SIMPLE_WM_EVIDENCE_INPUT_FIFO = $cmd; SIMPLE_WM_FRAME_SAMPLES_PATH = $samples; SIMPLE_LIB = "$Root/src"
    }
    if ($Name -eq 'vulkan-window') { $vars.VK_DRIVER_FILES = $VulkanIcd; $vars.SIMPLE_VULKAN_PROVIDER_PATH = $VulkanProvider; if ($FirstFrameOnly) { $vars.SIMPLE_VK_ORDER_TRACE = '1' } }  # traced only where no times are taken
    $clock = [Diagnostics.Stopwatch]::StartNew()
    $proc = Start-Process -FilePath $Exe -WorkingDirectory $work -PassThru -Environment $vars -RedirectStandardOutput "$dir/stdout.log" -RedirectStandardError "$dir/stderr.log"
    $null = $proc.Handle; $peak = 0L; $hwnd = [IntPtr]::Zero

    function Alive {
        if ($proc.HasExited) { throw "process exited early with code $($proc.ExitCode)" }
        $proc.Refresh(); if ($proc.PrivateMemorySize64 -gt $script:peakBytes) { $script:peakBytes = $proc.PrivateMemorySize64 }
        if ($proc.PrivateMemorySize64 -gt $MemoryCapGB * 1GB) { throw "memory cap exceeded: $([int]($proc.PrivateMemorySize64 / 1MB)) MB" }
    }
    # The snapshot is replaced by delete-then-write and the capture follows it,
    # so a pair is accepted only when both are whole and the capture is newer.
    function Wait-Ack([long]$Want, [int]$TimeoutSec) {
        $t = [Diagnostics.Stopwatch]::StartNew()
        while ($t.Elapsed.TotalSeconds -lt $TimeoutSec) {
            Alive
            try {
                $json = [IO.File]::ReadAllText($snap) | ConvertFrom-Json
                if ([long]$json.input.nonce -eq $Want -and
                    [IO.File]::GetLastWriteTimeUtc($cap) -ge [IO.File]::GetLastWriteTimeUtc($snap)) {
                    $frame = [WmFrame]::Load($cap)
                    if ($frame) { return @{ json = $json; frame = $frame } }
                }
            } catch [IO.IOException], [ArgumentException], [FormatException], [Management.Automation.RuntimeException] {
                if ($_.Exception.Message -like 'process exited*' -or $_.Exception.Message -like 'memory cap*') { throw }
            }
            Start-Sleep -Milliseconds 15
        }
        throw "no acknowledged frame for nonce $Want within ${TimeoutSec}s"
    }
    function Send([string]$Command) {
        $script:nonce++
        [IO.File]::WriteAllText("$cmd.tmp", "$script:nonce $Command`n")
        for ($i = 0; ; $i++) {
            try { [IO.File]::Move("$cmd.tmp", $cmd, $true); break } catch [IO.IOException], [UnauthorizedAccessException] { if ($i -ge 200) { throw }; Start-Sleep -Milliseconds 5 }
        }
        $ack = Wait-Ack $script:nonce $StepTimeoutSec
        $ack
    }
    function Shot([string]$Label) {
        # Content sessions may publish on the frame after the event.
        $null = Send 'snapshot'; Start-Sleep -Milliseconds 100
        $shot = Send 'snapshot'
        Copy-Item -LiteralPath $cap "$dir/$Label.ppm"; Copy-Item -LiteralPath $snap "$dir/$Label.json"
        $shot.frame.SavePng("$dir/$Label.framebuffer.png")
        $shot.windowColors = [WmWin]::Capture($hwnd, "$dir/$Label.window.png")
        $shot
    }
    function Win($Shot, [string]$App) { $Shot.json.compositor.windows | Where-Object app_id -eq $App }
    function Record([string]$Label, [bool]$Ok, [string]$Detail) {
        $checks[$Label] = if ($script:noPixels -and $Label -in $pixelChecks) { 'not run: this build has no Vulkan read-back' } else { "$(if ($Ok) { 'pass' } else { 'FAIL' }) $Detail" }
        Write-Host "[$Name $ThemeId] $Label $($checks[$Label])"
    }
    # For checks on the real window (PrintWindow, minimize): see Get-ScreenVerdict.
    function Record-Screen([string]$Label, [bool]$Ok, [string]$Detail) {
        $why = Get-NoScreenReason ([WmDesk]::Locked()) ([WmDesk]::Display())
        $checks[$Label] = "$(Get-ScreenVerdict $Ok $why) $Detail"
        Write-Host "[$Name $ThemeId] $Label $($checks[$Label])"
    }
    # A page is painted again only when its content or its window size changes, so
    # each window is maximized and restored through the window manager's own commands.
    function Repaint-Windows([string]$Label) {
        $start = Send 'snapshot'; $seen = @()
        foreach ($n in 1..@($start.json.compositor.windows).Count) {
            $null = Send 'tab'; $null = Send 'maximize'; $null = Send 'snapshot'; Start-Sleep -Milliseconds 100
            $big = Send 'snapshot'; $on = $big.json.compositor.windows | Where-Object focused | Select-Object -First 1
            $was = Win $start $on.app_id
            if ($on.width -eq $was.width -and $on.height -eq $was.height) { throw "repaint: $($on.app_id) did not change its size" }
            $seen += $on.app_id; $null = Send 'restore'
        }
        $shot = Shot $Label
        foreach ($was in $start.json.compositor.windows) {
            $is = Win $shot $was.app_id
            if ($was.app_id -notin $seen) { throw "repaint: $($was.app_id) was not reached" }
            if ("$($is.x),$($is.y),$($is.width),$($is.height),$($is.focused)" -ne "$($was.x),$($was.y),$($was.width),$($was.height),$($was.focused)") { throw "repaint: $($was.app_id) did not return to its place" }
        }
        $shot
    }
    # Per window: how many pixels differ and by how much. The taskbar clock is outside.
    function Compare-Windows($A, $B) {
        foreach ($win in $B.json.compositor.windows) {
            $d = [WmFrame]::Diff($A.frame, $B.frame, $win.x, $win.y, $win.width, $win.height)
            [pscustomobject]@{ window = $win.app_id; changed = $d[0]; max_level = [WmFrame]::MaxStep($A.frame, $B.frame, $win.x, $win.y, $win.width, $win.height) }
        }
    }
    function Read-LogSoFar {
        $in = [IO.File]::Open("$dir/stdout.log", 'Open', 'Read', 'ReadWrite'); $reader = [IO.StreamReader]::new($in)
        try { , @($reader.ReadToEnd() -split "`n") } finally { $reader.Dispose() }
    }
    function Click([int]$X, [int]$Y) {
        $null = Send "move $X $Y"; $null = Send 'button left down'; Send 'button left up'
    }
    function Rect($W, [int]$X, [int]$Y, [int]$Width, [int]$Height) {
        # A page rectangle on the desktop, widened because themes add padding.
        , @(($W.content_x + $X - 12), ($W.content_y + $Y - 12), ($Width + 24), ($Height + 24))
    }
    # Samples a region until it is still; returns how often it changed.
    function Watch-Region([int[]]$Rect, $Before, [int]$TimeoutSec) {
        $t = [Diagnostics.Stopwatch]::StartNew(); $last = $Before.frame; $changes = 0; $still = 0
        while ($t.Elapsed.TotalSeconds -lt $TimeoutSec -and ($changes -eq 0 -or $still -lt 8)) {
            $now = (Send 'snapshot').frame
            $d = [WmFrame]::Diff($last, $now, $Rect[0], $Rect[1], $Rect[2], $Rect[3])
            if ($d[0] -gt 0) { $changes++; $still = 0; if ($changes -le 6) { $now.SavePng("$dir/$($script:watchLabel)-$changes.framebuffer.png") } } else { $still++ }
            $last = $now
        }
        @{ changes = $changes; settled = ($still -ge 8) }
    }
    # Every check that looks at the captured frame. An older build captures an unused buffer for a Vulkan window.
    $pixelChecks = @('first-frame', 'theme-content', 'theme-font', 'theme-switch', 'theme-switch-back', 'wrong-theme-detected', 'repaint-stable', 'control-no-input', 'button-hover', 'button-press', 'button-click-text',
        'button-hover-end', 'textbox-focus', 'textbox-typing', 'backspace', 'caret-move', 'keyboard-focus', 'list-click', 'scroll', 'click-after-scroll', 'scroll-end',
        'css-animation', 'css-animation-end', 'js-animation', 'js-animation-end', 'page-pointermove', 'window-move', 'focus-titlebar', 'minimize', 'restore')
    function Record-Region([string]$Label, $Before, $After, [int[]]$Rect, [int]$Min) {
        $d = [WmFrame]::Diff($Before.frame, $After.frame, $Rect[0], $Rect[1], $Rect[2], $Rect[3])
        Record $Label ($d[0] -ge $Min) "changed_inside=$($d[0]) changed_outside=$($d[1]) rect=$($Rect -join ',') min=$Min"
    }

    $script:peakBytes = 0L; $script:noPixels = $false
    try {
        $first = Wait-Ack 0 $FirstFrameTimeoutSec
        $result.first_frame_ms = $clock.ElapsedMilliseconds
        $seen = Send 'snapshot'  # the first snapshot is written before any frame
        $script:noPixels = $Name -eq 'vulkan-window' -and $seen.json.render.readback -notlike 'device-frame:*'
        $hwnd = [WmWin]::Find($proc.Id, 'SimpleOS Shared Hosted WM')
        Record 'window' ($hwnd -ne [IntPtr]::Zero) "hwnd=$hwnd size=$($first.frame.W)x$($first.frame.H)"
        if ($hwnd -eq [IntPtr]::Zero) { throw 'no visible top-level window for the started process' }

        if ($Name -eq 'vulkan-window') {
            $result.pixel_source = "$($seen.json.render.readback)"
            $checks['picture-from-device'] = if ($script:noPixels) { 'not run: this build has no Vulkan read-back' } elseif ($result.pixel_source -eq 'device-frame:device_readback') { 'pass the pictures are copies of the device framebuffer' }
                elseif ($result.pixel_source -eq 'device-frame:cpu_fallback') { 'not run: the renderer marks its frames as partly drawn by the CPU since the first fallback' } else { "FAIL source=$($result.pixel_source)" }
        }
        # The first text of each font face may take a bitmap fallback. Judge later
        # paints, and report what the first one left on the screen.
        $asOpened = Shot '00-as-opened'
        $firstLines = (Read-LogSoFar).Count - 1
        $second = Repaint-Windows '00-second-paint'
        $idle = Repaint-Windows '00-initial'
        $samplesBefore = if (Test-Path $samples) { @(Get-Content $samples).Count } else { 0 }
        $again = @(Compare-Windows $second $idle)
        Record 'repaint-stable' (@($again | Where-Object changed -ne 0).Count -eq 0) (($again | ForEach-Object { "$($_.window)=$($_.changed)" }) -join ' ')
        $result.first_paint_left_on_screen = @(Compare-Windows $asOpened $idle)
        $kept = @($result.first_paint_left_on_screen | Where-Object changed -ne 0)
        Write-Host "[$Name $ThemeId] VISIBLE EFFECT first paint kept until a repaint: $(if ($script:noPixels) { 'unknown, frames are not read back' } elseif ($kept.Count) { ($kept | ForEach-Object { "$($_.window) pixels=$($_.changed) max_level=$($_.max_level)" }) -join ', ' } else { 'none' })"
        Record 'first-frame' ($idle.frame.Colors() -gt 8) "framebuffer_colors=$($idle.frame.Colors())"
        Record-Screen 'window-capture' ($idle.windowColors -gt 8) "window_colors=$($idle.windowColors)"
        $page = Win $idle 'form'; $themed = Test-ThemeContent $idle.frame $page.content_x $page.content_y $ThemeId
        if ($WrongContentTheme) {
            $other = Test-ThemeContent $idle.frame $page.content_x $page.content_y $WrongContentTheme
            Record 'wrong-theme-detected' (!$themed.ok -and $other.ok) "requested $ThemeId $($themed.detail); painted $WrongContentTheme $($other.detail)"
            if (!$themed.ok -and $other.ok) { $result.status = 'pass'; $result.reason = 'negative run: the wrong page theme was detected' } else { $result.reason = 'negative run: the wrong page theme was not detected' }
            $result.checks = $checks; $result.captures = $dir; $result.negative = $WrongContentTheme
            $result | ConvertTo-Json -Depth 5 | Set-Content "$dir/result.json"
            return [pscustomobject]$result
        }
        Record 'theme-content' $themed.ok $themed.detail
        $font = Test-ThemeFont $idle.frame $page.content_x $page.content_y
        Record 'theme-font' $font.ok $font.detail
        if (!$FirstFrameOnly) {
        # Without this, animation could make every later "changed" vacuous.
        $control = Shot '01-control'
        $d = [WmFrame]::Diff($idle.frame, $control.frame, 0, 0, $idle.frame.W, $idle.frame.H)
        Record 'control-no-input' ($d[0] -eq 0) "changed=$($d[0])"

        # Each step names the change it must cause; a frame that did not change fails.
        $w = Win $control 'form'; $go = Rect $w 24 24 160 44; $box = Rect $w 24 96 300 44; $nextRect = Rect $w 24 168 160 44
        $goX = $w.content_x + 104; $goY = $w.content_y + 46; $boxY = $w.content_y + 118
        $null = Send "move $goX $goY"; $script:watchLabel = '02-hover-over-time'
        $watch = Watch-Region $go $control 20
        $result.hover_frames_changed = $watch.changes
        $result.hover_transition = if ($watch.changes -gt 1) { 'fade' } else { 'jump' }
        $hover = Shot '02-button-hover'
        Record 'hover-mark' ((Win $hover 'form').content -match 'id="go"[^>]*data-ui-hover="true"|data-ui-hover="true"[^>]*id="go"') 'theme hover attribute on the button'
        Record-Region 'button-hover' $control $hover $go 100
        $null = Send 'button left down'; $press = Shot '03-button-pressed'
        Record 'press-mark' ((Win $press 'form').content -match 'data-ui-pressed="true"') 'theme press attribute'
        Record-Region 'button-press' $hover $press $go 50
        $null = Send 'button left up'; $clicked = Shot '04-button-clicked'
        Record 'button-click' ((Win $clicked 'form').content -match '>applied 1<') 'page click handler ran once'
        Record 'press-mark-removed' ((Win $clicked 'form').content -notmatch 'data-ui-pressed') 'after release'
        Record-Region 'button-click-text' $press $clicked (Rect $w 210 24 180 44) 20
        $null = Send 'move 10 700'; $away = Shot '05-pointer-away'
        Record 'hover-mark-removed' ((Win $away 'form').content -notmatch 'data-ui-hover') 'pointer on the desktop'
        Record-Region 'button-hover-end' $clicked $away $go 100

        $null = Click ($w.content_x + 236) $boxY; $null = Send 'move 10 700'; $focusBox = Shot '06-textbox-focused'
        Record-Region 'textbox-focus' $away $focusBox $box 10
        $hex = -join ([Text.Encoding]::UTF8.GetBytes('hello wm') | ForEach-Object { $_.ToString('x2') })
        $null = Send "text $hex"; $typed = Shot '07-typed'
        Record 'textbox-value' ((Win $typed 'form').content -match 'value="hello wm"') 'hello wm'
        Record-Region 'textbox-typing' $focusBox $typed $box 60
        $null = Send 'key 8 down'; $null = Send 'key 8 up'; $erased = Shot '08-backspace'
        Record 'backspace-value' ((Win $erased 'form').content -match 'value="hello w"') 'hello w'
        Record-Region 'backspace' $typed $erased $box 10
        # Only the caret may move here, so the change is small and the text stays.
        $null = Send 'key 37 down'; $null = Send 'key 37 up'; $caret = Shot '09-caret-left'
        $d = [WmFrame]::Diff($erased.frame, $caret.frame, $box[0], $box[1], $box[2], $box[3])
        Record 'caret-move' ($d[0] -gt 0 -and $d[0] -le 400 -and (Win $caret 'form').content -match 'value="hello w"') "changed_inside=$($d[0]) max=400"
        $null = Send 'text 58'; $inserted = Shot '10-insert-at-caret'
        Record 'insert-at-caret' ((Win $inserted 'form').content -match 'value="hello Xw"') 'hello Xw'
        $null = Send 'key 9 down'; $null = Send 'key 9 up'; $tabbed = Shot '11-keyboard-focus'
        Record 'keyboard-focus-mark' ((Win $tabbed 'form').content -match 'id="next"[^>]*data-ui-focus-visible="true"|data-ui-focus-visible="true"[^>]*id="next"') 'Tab moved focus to the next button'
        Record-Region 'keyboard-focus' $inserted $tabbed $nextRect 50

        # The same desktop point must hit the row that is painted there.
        $l = Win $tabbed 'list'; $lx = $l.content_x + 96; $ly = $l.content_y + 75
        $firstRow = (Click $lx $ly).json.input.receipt.semantic_target_id
        $null = Send 'move 10 700'; $row = Shot '12-list-click'
        $content = @($l.content_x, $l.content_y, $l.content_width, $l.content_height)
        Record 'list-click' ($firstRow -match '^r\d+$' -and $row.frame.Count($content[0], $ly - 10, $content[2], 20, 0x2563eb) -gt 500) "row=$firstRow"
        $null = Send "move $lx $ly"; $null = Send 'wheel 0 -2000'; $null = Send 'move 10 700'; $scrolled = Shot '13-scrolled'
        Record-Region 'scroll' $row $scrolled $content 1000
        $nextRow = (Click $lx $ly).json.input.receipt.semantic_target_id
        $null = Send 'move 10 700'; $rowAfter = Shot '14-click-after-scroll'
        $step = if ("$firstRow$nextRow" -match '^r(\d+)r(\d+)$') { [int]$Matches[2] - [int]$Matches[1] } else { -1 }
        Record 'click-after-scroll' ($step -eq 4 -and $rowAfter.frame.Count($content[0], $ly - 10, $content[2], 20, 0x2563eb) -gt 500) "row=$firstRow->$nextRow rows_scrolled=$step"

        # Both ends of the list: the last row shows, and more wheel moves nothing.
        $null = Send "move $lx $ly"; $null = Send 'wheel 0 -100000'; $null = Send 'move 10 700'; $end = Shot '14b-scroll-end'
        $null = Send "move $lx $ly"; $null = Send 'wheel 0 -1000'; $null = Send 'move 10 700'; $past = Shot '14c-scroll-past-end'
        $d = [WmFrame]::Diff($end.frame, $past.frame, $content[0], $content[1], $content[2], $content[3])
        $lastRow = (Click $lx ($l.content_y + $l.content_height - 45)).json.input.receipt.semantic_target_id
        Record 'scroll-end' ($d[0] -eq 0 -and $lastRow -eq 'r39') "last_row=$lastRow changed_past_end=$($d[0])"
        $null = Send "move $lx $ly"; $null = Send 'wheel 0 100000'
        $topRow = (Click $lx $ly).json.input.receipt.semantic_target_id
        $null = Send 'move 10 700'; $rowAfter = Shot '14d-scroll-top'
        Record 'scroll-top' ($topRow -eq $firstRow) "row=$topRow"

        foreach ($kind in 'css', 'js') {
            $a = Win $rowAfter $kind; $track = Rect $a 10 90 200 40; $before = Shot "15-$kind-before"
            $null = Click ($a.content_x + 104) ($a.content_y + 42); $null = Send 'move 10 700'
            $script:watchLabel = "16-$kind"
            $watch = Watch-Region $track $before 60; $after = Shot "17-$kind-after"
            Record "$kind-animation" ($watch.changes -ge 3 -and $watch.settled) "frames_changed=$($watch.changes) settled=$($watch.settled)"
            Record "$kind-animation-end" ($after.frame.Count($a.content_x + 150, $a.content_y + 78, 80, 64, 0x16a34a) -gt 800) 'the box is at the right end'
        }
        $null = Send "move $($a.content_x + 190) $($a.content_y + 110)"; $moveSeen = Shot '18-page-pointermove'
        Record 'page-pointermove' ($moveSeen.frame.Count($a.content_x + 150, $a.content_y + 78, 80, 64, 0x2563eb) -gt 800) 'page handler recoloured the box'

        $f = Win $moveSeen 'js'
        $null = Send "move $($f.x + 60) $($f.y + 12)"; $null = Send 'button left down'
        $null = Send "move $($f.x - 100) $($f.y + 92)"; $null = Send 'button left up'; $moved = Shot '19-moved'
        $g = Win $moved 'js'
        Record 'window-move-geometry' ($g.x -eq $f.x - 160 -and $g.y -eq $f.y + 80) "from=$($f.x),$($f.y) to=$($g.x),$($g.y)"
        Record-Region 'window-move' $moveSeen $moved @(($f.x - 160), $f.y, ($f.width + 160), ($f.height + 80)) 1000

        $t = Win $moved 'list'
        $null = Click ($t.x + 60) ($t.y + 12); $focused = Shot '20-focused'
        Record 'focus-state' ((Win $focused 'list').focused -and -not (Win $focused 'js').focused) 'list takes focus from js'
        Record-Region 'focus-titlebar' $moved $focused @($t.x, $t.y, $t.width, 32) 20

        # Minimize and restore through the live key handler (M, then R).
        $null = Send 'key 77 down'; $null = Send 'key 77 up'; $min = Shot '21-minimized'
        Record 'minimize-state' ([bool](Win $min 'list').minimized) 'list minimized by key M'
        Record-Region 'minimize' $focused $min @($t.x, $t.y, $t.width, $t.height) 1000
        $null = Send 'key 82 down'; $null = Send 'key 82 up'; $restored = Shot '22-restored'
        Record 'restore-state' (-not (Win $restored 'list').minimized) 'list restored by key R'
        Record-Region 'restore' $min $restored @($t.x, $t.y, $t.width, $t.height) 1000

        # F9 steps through the four themes in the running window; the fourth press
        # must bring back the first picture, page state included.
        $order = 'liquid_light', 'liquid_dark', 'glass_light', 'glass_dark'; $at = [array]::IndexOf($order, $ThemeId); $wrong = @(); $shotNow = $restored
        if ($at -ge 0) {
            foreach ($n in 1..4) {
                $want = $order[($at + $n) % 4]
                $null = Send 'key 120 down'; $null = Send 'key 120 up'; $shotNow = Shot "22-theme-$n-$want"
                $p = Win $shotNow 'form'; $is = Test-ThemeContent $shotNow.frame $p.content_x $p.content_y $want; $word = Test-ThemeFont $shotNow.frame $p.content_x $p.content_y
                if (!$is.ok -or !$word.ok) { $wrong += "${want}: $($is.detail) $($word.detail)" }
            }
            Record 'theme-switch' ($wrong.Count -eq 0) "F9 four times $($wrong -join '; ')"
            $same = @(Compare-Windows $restored $shotNow)
            Record 'theme-switch-back' (@($same | Where-Object changed -ne 0).Count -eq 0) (($same | ForEach-Object { "$($_.window)=$($_.changed)" }) -join ' ')
        }

        # The host window itself, without activating it over the user's work.
        $r = [WmWin+RECT]::new(); $null = [WmWin]::GetWindowRect($hwnd, [ref]$r)
        $null = [WmWin]::SetWindowPos($hwnd, [IntPtr]::Zero, $r.L + 24, $r.T + 24, 0, 0, 0x0015); Start-Sleep -Milliseconds 400
        $n = Send 'snapshot'
        Record 'host-window-move' ([Math]::Abs($n.json.surface.geometry.x - $first.json.surface.geometry.x) -ge 20) "geometry_x=$($first.json.surface.geometry.x)->$($n.json.surface.geometry.x)"
        $null = [WmWin]::ShowWindowAsync($hwnd, 7); Start-Sleep -Milliseconds 600; $iconic = [WmWin]::IsIconic($hwnd)
        $null = [WmWin]::ShowWindowAsync($hwnd, 4); Start-Sleep -Milliseconds 600; $back = Shot '23-host-restored'
        Record-Screen 'host-minimize-restore' ($iconic -and -not [WmWin]::IsIconic($hwnd) -and $back.windowColors -gt 8) "iconic=$iconic window_colors=$($back.windowColors)"

        # Alternate textbox clicks and scrolls: each one is a semantic event
        # that the receipt times from handler entry to completed present.
        $w = Win $back 'form'
        for ($i = 0; $i -lt $LatencyEvents; $i++) {
            $a = Click ($w.content_x + 56 + 4 * $i) $boxY
            $rc = $a.json.input.receipt
            if ($rc.event_id -gt 0 -and $rc.present_completed_us -gt 0) { $latency.Add([long]$rc.input_to_present_us) }
        }
        $lastBackend = $a.json.render.engine2d_backend
        } else { $lastBackend = $idle.json.render.engine2d_backend }

        $null = [WmWin]::PostMessage($hwnd, 0x0010, [IntPtr]::Zero, [IntPtr]::Zero)
        if (!$proc.WaitForExit(60000)) { throw 'window did not close on WM_CLOSE' }
        $proc.WaitForExit()
        Record 'clean-exit' ($proc.ExitCode -eq 0) "exit=$($proc.ExitCode)"

        # stdout is only guaranteed complete after exit.
        $log = @(Get-Content "$dir/stdout.log")
        # Text that left the normal path, before and after the first paint.
        $result.text_fallback_first_paint = @($log | Select-Object -First $firstLines | Where-Object { $_ -match 'advances-draw-failed' }).Count
        $result.text_fallback_later = @($log | Select-Object -Skip $firstLines | Where-Object { $_ -match 'advances-draw-failed' }).Count
        # The theme of the window frames; theme-content covers the pages.
        $themeLine = @($log -match '^\[theme-evidence\] id=') | Select-Object -First 1
        if ("$themeLine" -match 'id=(\S+) source_manifest_sha256=([0-9a-f]{64})') { $result.theme_sha256 = $Matches[2] }
        Record 'theme' ("$themeLine" -match "id=$ThemeId " -and $result.theme_sha256) "$themeLine"
        # Local test builds may contain traps or stubs for runtime functions that are not implemented yet.
        $link = @($log) + @(Get-Content "$dir/stderr.log")
        $traps = @($link -match 'LINK TRAP')
        Record 'no-link-trap' ($traps.Count -eq 0) "$($traps | Select-Object -First 1)"
        $result.link_stub = "$(@($link -match 'LINK STUB') | Select-Object -First 1)"
        Record 'scene' (@($log -match 'live-scene windows=4 ').Count -eq 1) 'four windows from the scene file'
        $hoverUs = [long[]]@($log | ForEach-Object { if ($_ -match '\[hosted-wm\] hover window=\d+ micros=(\d+)') { $Matches[1] } })
        if ($hoverUs.Count) { $result.hover_p50_ms = [Math]::Round((Percentile $hoverUs 0.5) / 1e3, 3); $result.hover_p95_ms = [Math]::Round((Percentile $hoverUs 0.95) / 1e3, 3) }
        $adopted = @($log -match 'raster-backend=vulkan-window-swapchain adopted=true').Count
        $fellBack = @($log -match 'vulkan-window-adoption-failed|draw-ir-rejected retry=compatibility|native-safe-fallback')
        $result.engine2d_backend = $lastBackend
        if ($Name -eq 'vulkan-window') {
            $device = @($log -match '\[hosted-wm\] vulkan-device ') | Select-Object -First 1
            $result.vulkan_device = "$device" -replace '^.*vulkan-device ', ''
            Record 'backend' ($adopted -ge 1 -and $fellBack.Count -eq 0 -and "$lastBackend" -match 'vulkan' -and $device -match 'name=.+ type=\S+') "adopted=$adopted fallback_lines=$($fellBack.Count) engine2d=$lastBackend $($result.vulkan_device)"
            if ($FirstFrameOnly) {
                $before = Read-VulkanWork @($log | Select-Object -First $firstLines); $work = Read-VulkanWork @($log | Select-Object -Skip $firstLines)
                $result.vulkan_first_paint = "flushes with work=$($before.Done) fallback or failed=$($before.Bad.Count) $($before.Bad | Select-Object -First 1)"
                Record 'vulkan-work' ($work.Done -gt 0 -and $work.Bad.Count -eq 0) "after the first paint: flushes with work=$($work.Done) fallback or failed=$($work.Bad.Count) $($work.Bad | Select-Object -First 1); first paint: $($result.vulkan_first_paint)"
                $again = @($work.Bad | Where-Object { $_ -match 'cpu-fallback' })
                $checks['vulkan-no-later-fallback'] = if ($again.Count) { "FAIL $($again.Count) fallbacks after the first paint: $($again[0])" } elseif ($work.Unclear -and $script:noPixels) { "not run: the renderer's fallback flag stays set after the first one, so $($work.Unclear) later flushes prove nothing about it" } else { 'pass no fallback traced after the first paint' }
            }
        } else {
            Record 'backend' ($adopted -eq 0 -and $fellBack.Count -eq 0 -and $lastBackend -eq $Name) "engine2d=$lastBackend fallback_lines=$($fellBack.Count)"
        }

        if (!$FirstFrameOnly) {
        $all = @(Get-Content $samples | ForEach-Object { [long]$_ }); $skip = [Math]::Max(12, $samplesBefore); $steady = @($all | Select-Object -Skip $skip)
        Record 'frame-samples' ($steady.Count -ge 20) "count=$($steady.Count) warmup_skipped=$skip"
        $result.first_frame_render_ms = [Math]::Round($all[0] / 1e6, 3); $result.warmup_max_frame_ms = [Math]::Round((($all | Select-Object -First $skip | Measure-Object -Maximum).Maximum) / 1e6, 3)
        $result.frame_p50_ms = [Math]::Round((Percentile $steady 0.5) / 1e6, 3); $result.frame_p95_ms = [Math]::Round((Percentile $steady 0.95) / 1e6, 3)
        Record 'latency-samples' ($latency.Count -ge 10) "count=$($latency.Count)"
        if ($latency.Count) {
            $result.input_to_present_p50_ms = [Math]::Round((Percentile $latency.ToArray() 0.5) / 1e3, 3)
            $result.input_to_present_p95_ms = [Math]::Round((Percentile $latency.ToArray() 0.95) / 1e3, 3)
        }
        }
        $bad = @($checks.GetEnumerator() | Where-Object { $_.Value -notlike 'pass*' -and $_.Value -notlike 'not run*' } | ForEach-Object Key)
        $unseen = @($checks.GetEnumerator() | Where-Object { $_.Value -like 'not run*' } | ForEach-Object { "$($_.Key) ($($_.Value -replace '^not run: (session locked|display off).*', '$1'))" })
        if ($bad.Count) { $result.reason = "failed: $($bad -join ', ')" } elseif ($unseen.Count) { $result.status = 'partial' } else { $result.status = 'pass' }
        if ($unseen.Count) { $result.reason = (@($result.reason, "not run: $($unseen -join ', ')") | Where-Object { $_ }) -join '; ' }
    } catch {
        $result.reason = "$($_.Exception.Message)"
        # Still a failure: a window that gets no frames may be the desktop state or the window manager.
        $why = Get-NoScreenReason ([WmDesk]::Locked()) ([WmDesk]::Display()); if ($why) { $result.reason += " ($why at that time)" }
        if (Test-Path "$dir/stdout.log") {
            $hint = @(Get-Content "$dir/stdout.log", "$dir/stderr.log" | Where-Object { $_ -match 'adoption-failed|ERROR|rejected|LINK TRAP' }) | Select-Object -Last 3
            if ($hint) { $result.log_hint = $hint -join ' || ' }
        }
    } finally {
        if (!$proc.HasExited) { $proc.Kill($true); $proc.WaitForExit() }
    }
    $result.locked_at_end = [WmDesk]::Locked(); $result.display_at_end = [WmDesk]::Display()
    $result.peak_private_mb = [int]($script:peakBytes / 1MB)
    $result.checks = $checks; $result.captures = $dir
    $result | ConvertTo-Json -Depth 5 | Set-Content "$dir/result.json"
    [pscustomobject]$result
}

# Hidden windows may get no frames while the display sleeps, so ask Windows to
# keep it on for the run: ES_CONTINUOUS | ES_DISPLAY_REQUIRED | ES_SYSTEM_REQUIRED.
"windows_hosted_wm_live_window desktop at start: locked=$([WmDesk]::Locked()) display=$([WmDesk]::Display())"
$awake = [WmDesk]::SetThreadExecutionState([uint32]2147483651L)
if (!$awake) { 'windows_hosted_wm_live_window note=Windows refused the keep-awake request' }
try {
    $runs = @(foreach ($b in $Backend) { foreach ($id in $Theme) { Invoke-BackendRun $b $id } })
} finally { $null = [WmDesk]::SetThreadExecutionState([uint32]2147483648L) }
$runs | ForEach-Object {
    "windows_hosted_wm_live_window backend=$($_.backend) theme=$($_.theme) status=$($_.status) scope=$(if ($FirstFrameOnly) { 'first-frame' } else { 'full' }) $(if ($TimingNote) { "timing='$TimingNote' " })reason=$($_.reason)"
}
# Two themes with one source are one theme under two names.
$shas = @($runs | Where-Object theme_sha256 | Group-Object theme_sha256 | Where-Object { @($_.Group.theme | Sort-Object -Unique).Count -gt 1 })
if ($shas.Count) { "windows_hosted_wm_live_window status=fail reason=themes share one source: $(@($shas[0].Group.theme | Sort-Object -Unique) -join ', ')"; exit 1 }
if (@($runs | Where-Object status -notin 'pass', 'partial').Count) { exit 1 }
# 2 = nothing failed, but something could not be looked at.
if (@($runs | Where-Object status -eq 'partial').Count) { exit 2 }
