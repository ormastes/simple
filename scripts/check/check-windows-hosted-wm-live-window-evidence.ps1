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
# A vulkan-window run passes only if the swapchain was adopted and never fell
# back; the entry's own `fallback=false` text is a constant and is not used.
[CmdletBinding()]
param(
    [Parameter(Mandatory)][string]$Exe,
    [ValidateSet('software', 'cpu', 'cpu_simd', 'vulkan-window')][string[]]$Backend = @('software', 'vulkan-window'),
    [string]$WinitDll = $env:SIMPLE_SPL_WINIT_PATH,
    [string]$VulkanProvider = $env:SIMPLE_VULKAN_PROVIDER_PATH,
    [string]$VulkanIcd = $env:VK_DRIVER_FILES,
    [string]$OutDir = 'build/windows-hosted-wm-live-window-evidence',
    [int]$FirstFrameTimeoutSec = 180,
    [int]$StepTimeoutSec = 60,
    [int]$LatencyEvents = 24,
    [double]$MemoryCapGB = 8
)
$ErrorActionPreference = 'Stop'
Set-StrictMode -Version Latest
if (-not $IsWindows) { throw 'Windows is required' }
Set-Location (Join-Path $PSScriptRoot '../..')
$Exe = (Resolve-Path -LiteralPath $Exe).Path
if (!$WinitDll -or !(Test-Path -LiteralPath $WinitDll)) { throw 'Set -WinitDll or SIMPLE_SPL_WINIT_PATH to libspl_winit.dll' }
$OutDir = (New-Item -ItemType Directory -Force -Path $OutDir).FullName

Add-Type -AssemblyName System.Drawing
# Newer PowerShell builds split System.Drawing.Common's interfaces into these.
$drawingRefs = @('System.Drawing.Common', 'System.Drawing.Primitives', 'System.Collections', 'System.Runtime') +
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
    public int Count(int x, int y, int w, int h, int rgb) {
        int n = 0;
        for (int r = Math.Max(0, y); r < Math.Min(H, y + h); r++) for (int c = Math.Max(0, x); c < Math.Min(W, x + w); c++) {
            int i = (r * W + c) * 3;
            if (((Rgb[i] << 16) | (Rgb[i+1] << 8) | Rgb[i+2]) == rgb) n++;
        }
        return n;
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

function Invoke-BackendRun([string]$Name) {
    $dir = (New-Item -ItemType Directory -Force -Path (Join-Path $OutDir $Name)).FullName
    Get-ChildItem -LiteralPath $dir -File | Remove-Item -Force
    $snap = "$dir/live.json"; $cap = "$dir/live.ppm"; $cmd = "$dir/command"; $samples = "$dir/frame_samples_ns.txt"
    $checks = [ordered]@{}; $latency = [Collections.Generic.List[long]]::new()
    $script:nonce = 0
    $result = [ordered]@{ backend = $Name; status = 'fail'; reason = ''; }

    $vars = @{
        SIMPLE_GUI_BACKEND = $Name; SIMPLE_HOSTED_WM_LIVE_PROOF = 'widgets'; SIMPLE_SPL_WINIT_PATH = $WinitDll
        SIMPLE_WM_EVIDENCE_SNAPSHOT_PATH = $snap; SIMPLE_WM_EVIDENCE_CAPTURE_PATH = $cap
        SIMPLE_WM_EVIDENCE_INPUT_FIFO = $cmd; SIMPLE_WM_FRAME_SAMPLES_PATH = $samples; SIMPLE_LIB = 'src'
    }
    if ($Name -eq 'vulkan-window') { $vars.VK_DRIVER_FILES = $VulkanIcd; $vars.SIMPLE_VULKAN_PROVIDER_PATH = $VulkanProvider }
    $clock = [Diagnostics.Stopwatch]::StartNew()
    $proc = Start-Process -FilePath $Exe -PassThru -Environment $vars -RedirectStandardOutput "$dir/stdout.log" -RedirectStandardError "$dir/stderr.log"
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
        $checks[$Label] = "$(if ($Ok) { 'pass' } else { 'FAIL' }) $Detail"
        Write-Host "[$Name] $Label $($checks[$Label])"
    }
    function Record-Region([string]$Label, $Before, $After, [int[]]$Rect, [int]$Min) {
        $d = [WmFrame]::Diff($Before.frame, $After.frame, $Rect[0], $Rect[1], $Rect[2], $Rect[3])
        Record $Label ($d[0] -ge $Min) "changed_inside=$($d[0]) changed_outside=$($d[1]) rect=$($Rect -join ',') min=$Min"
    }

    $script:peakBytes = 0L
    try {
        $first = Wait-Ack 0 $FirstFrameTimeoutSec
        $result.first_frame_ms = $clock.ElapsedMilliseconds
        $hwnd = [WmWin]::Find($proc.Id, 'SimpleOS Shared Hosted WM')
        Record 'window' ($hwnd -ne [IntPtr]::Zero) "hwnd=$hwnd size=$($first.frame.W)x$($first.frame.H)"
        if ($hwnd -eq [IntPtr]::Zero) { throw 'no visible top-level window for the started process' }

        $idle = Shot '00-initial'
        Record 'first-frame' ($idle.frame.Colors() -gt 8) "framebuffer_colors=$($idle.frame.Colors())"
        Record 'window-capture' ($idle.windowColors -gt 8) "window_colors=$($idle.windowColors)"
        # Without this, animation could make every later "changed" vacuous.
        $control = Shot '01-control'
        $d = [WmFrame]::Diff($idle.frame, $control.frame, 0, 0, $idle.frame.W, $idle.frame.H)
        Record 'control-no-input' ($d[0] -eq 0) "changed=$($d[0])"

        $w = Win $control 'widgets'; $cx = $w.x + 4; $cy = $w.y + 32
        $null = Send "move $($cx + 70) $($cy + 16)"; $null = Send 'button left down'
        $up = Send 'button left up'; $button = Shot '02-button'
        Record-Region 'button-click' $control $button @($cx, $cy, ($w.width - 8), 50) 500
        $blue = $button.frame.Count($cx, $cy, ($w.width - 8), 50, 0x2563eb)
        Record 'button-handler-color' ($blue -gt 500) "pixels_2563eb=$blue target=$($up.json.input.receipt.semantic_target_id)"

        $null = Send "move $($cx + 60) $($cy + 52)"; $null = Send 'button left down'; $null = Send 'button left up'
        $focusBox = Shot '03-textbox-focused'
        $hex = -join ([Text.Encoding]::UTF8.GetBytes('hello wm') | ForEach-Object { $_.ToString('x2') })
        $typedAck = Send "text $hex"; $typed = Shot '04-typed'
        Record-Region 'textbox-typing' $focusBox $typed @($cx, ($cy + 32), ($w.width - 8), 60) 20
        Record 'textbox-value' ((Win $typed 'widgets').content -match "value=['""]hello wm") "receipt_text=$($typedAck.json.input.receipt.last_text)"

        $null = Send "move $($cx + 100) $($cy + 120)"; $null = Send 'wheel 0 40000'; $scrolled = Shot '05-scrolled'
        Record-Region 'scroll' $typed $scrolled @($cx, $cy, ($w.width - 8), ($w.height - 36)) 1000

        $f = Win $scrolled 'files'
        $null = Send "move $($f.x + 60) $($f.y + 12)"; $null = Send 'button left down'
        $null = Send "move $($f.x + 100) $($f.y + 92)"; $null = Send 'button left up'; $moved = Shot '06-moved'
        $g = Win $moved 'files'
        Record 'window-move-geometry' ($g.x -eq $f.x + 40 -and $g.y -eq $f.y + 80) "from=$($f.x),$($f.y) to=$($g.x),$($g.y)"
        Record-Region 'window-move' $scrolled $moved @($f.x, $f.y, ($f.width + 40), ($f.height + 80)) 1000

        $t = Win $moved 'terminal'
        $null = Send "move $($t.x + 60) $($t.y + 12)"; $null = Send 'button left down'; $null = Send 'button left up'
        $focused = Shot '07-focused'
        Record 'focus-state' ((Win $focused 'terminal').focused -and -not (Win $focused 'files').focused) 'terminal takes focus from files'
        Record-Region 'focus-titlebar' $moved $focused @($t.x, $t.y, $t.width, 32) 20

        # Minimize and restore through the live key handler (M, then R).
        $g = Win $focused 'files'
        $null = Send "move $($g.x + 60) $($g.y + 12)"; $null = Send 'button left down'; $null = Send 'button left up'
        $pre = Shot '08-before-minimize'
        $null = Send 'key 77 down'; $null = Send 'key 77 up'; $min = Shot '09-minimized'
        Record 'minimize-state' ([bool](Win $min 'files').minimized) 'files minimized by key M'
        Record-Region 'minimize' $pre $min @($g.x, $g.y, $g.width, $g.height) 1000
        $null = Send 'key 82 down'; $null = Send 'key 82 up'; $restored = Shot '10-restored'
        Record 'restore-state' (-not (Win $restored 'files').minimized) 'files restored by key R'
        Record-Region 'restore' $min $restored @($g.x, $g.y, $g.width, $g.height) 1000

        # The host window itself, without activating it over the user's work.
        $r = [WmWin+RECT]::new(); $null = [WmWin]::GetWindowRect($hwnd, [ref]$r)
        $null = [WmWin]::SetWindowPos($hwnd, [IntPtr]::Zero, $r.L + 24, $r.T + 24, 0, 0, 0x0015); Start-Sleep -Milliseconds 400
        $n = Send 'snapshot'
        Record 'host-window-move' ([Math]::Abs($n.json.surface.geometry.x - $first.json.surface.geometry.x) -ge 20) "geometry_x=$($first.json.surface.geometry.x)->$($n.json.surface.geometry.x)"
        $null = [WmWin]::ShowWindowAsync($hwnd, 7); Start-Sleep -Milliseconds 600; $iconic = [WmWin]::IsIconic($hwnd)
        $null = [WmWin]::ShowWindowAsync($hwnd, 4); Start-Sleep -Milliseconds 600; $back = Shot '11-host-restored'
        Record 'host-minimize-restore' ($iconic -and -not [WmWin]::IsIconic($hwnd) -and $back.windowColors -gt 8) "iconic=$iconic window_colors=$($back.windowColors)"

        # Alternate textbox clicks and scrolls: each one is a semantic event
        # that the receipt times from handler entry to completed present.
        $w = Win $back 'widgets'
        for ($i = 0; $i -lt $LatencyEvents; $i++) {
            $null = Send "move $($w.x + 64) $($w.y + 84)"; $null = Send 'button left down'; $a = Send 'button left up'
            $rc = $a.json.input.receipt
            if ($rc.event_id -gt 0 -and $rc.present_completed_us -gt 0) { $latency.Add([long]$rc.input_to_present_us) }
        }
        $lastBackend = $a.json.render.engine2d_backend

        $null = [WmWin]::PostMessage($hwnd, 0x0010, [IntPtr]::Zero, [IntPtr]::Zero)
        if (!$proc.WaitForExit(60000)) { throw 'window did not close on WM_CLOSE' }
        $proc.WaitForExit()
        Record 'clean-exit' ($proc.ExitCode -eq 0) "exit=$($proc.ExitCode)"

        # stdout is only guaranteed complete after exit.
        $log = @(Get-Content "$dir/stdout.log")
        $adopted = @($log -match 'raster-backend=vulkan-window-swapchain adopted=true').Count
        $fellBack = @($log -match 'vulkan-window-adoption-failed|draw-ir-rejected retry=compatibility|native-safe-fallback')
        $result.engine2d_backend = $lastBackend
        if ($Name -eq 'vulkan-window') {
            $device = @($log -match '\[hosted-wm\] vulkan-device ') | Select-Object -First 1
            $result.vulkan_device = "$device" -replace '^.*vulkan-device ', ''
            Record 'backend' ($adopted -ge 1 -and $fellBack.Count -eq 0 -and "$lastBackend" -match 'vulkan' -and $device -match 'name=.+ type=\S+') "adopted=$adopted fallback_lines=$($fellBack.Count) engine2d=$lastBackend $($result.vulkan_device)"
        } else {
            Record 'backend' ($adopted -eq 0 -and $fellBack.Count -eq 0 -and $lastBackend -eq $Name) "engine2d=$lastBackend fallback_lines=$($fellBack.Count)"
        }

        $all = @(Get-Content $samples | ForEach-Object { [long]$_ }); $steady = @($all | Select-Object -Skip 12)
        Record 'frame-samples' ($steady.Count -ge 20) "count=$($steady.Count) warmup_skipped=12"
        $result.frame_p50_ms = [Math]::Round((Percentile $steady 0.5) / 1e6, 3); $result.frame_p95_ms = [Math]::Round((Percentile $steady 0.95) / 1e6, 3)
        Record 'latency-samples' ($latency.Count -ge 10) "count=$($latency.Count)"
        if ($latency.Count) {
            $result.input_to_present_p50_ms = [Math]::Round((Percentile $latency.ToArray() 0.5) / 1e3, 3)
            $result.input_to_present_p95_ms = [Math]::Round((Percentile $latency.ToArray() 0.95) / 1e3, 3)
        }
        $bad = @($checks.GetEnumerator() | Where-Object { $_.Value -notlike 'pass*' } | ForEach-Object Key)
        if ($bad.Count) { $result.reason = "failed: $($bad -join ', ')" } else { $result.status = 'pass' }
    } catch {
        $result.reason = "$($_.Exception.Message)"
        if (Test-Path "$dir/stdout.log") {
            $hint = @(Get-Content "$dir/stdout.log" | Where-Object { $_ -match 'adoption-failed|ERROR|rejected' }) | Select-Object -Last 3
            if ($hint) { $result.log_hint = $hint -join ' || ' }
        }
    } finally {
        if (!$proc.HasExited) { $proc.Kill($true); $proc.WaitForExit() }
    }
    $result.peak_private_mb = [int]($script:peakBytes / 1MB)
    $result.checks = $checks; $result.captures = $dir
    $result | ConvertTo-Json -Depth 5 | Set-Content "$dir/result.json"
    [pscustomobject]$result
}

$runs = foreach ($b in $Backend) { Invoke-BackendRun $b }
$runs | ForEach-Object {
    "windows_hosted_wm_live_window backend=$($_.backend) status=$($_.status) reason=$($_.reason)"
}
if (@($runs | Where-Object status -ne 'pass').Count) { exit 1 }
