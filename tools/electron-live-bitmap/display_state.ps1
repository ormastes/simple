# Prints the console display state (off, on, dimmed) and the seconds since the
# last user input. Read-only: it asks Windows to report the state to a hidden
# window; it changes no setting and sends no input.
Add-Type -ReferencedAssemblies System.Windows.Forms, System.Windows.Forms.Primitives, System.ComponentModel.Primitives, System.Threading.Thread -TypeDefinition @'
using System;
using System.Runtime.InteropServices;
using System.Windows.Forms;
public class DisplayProbe : NativeWindow {
  [DllImport("user32.dll")] static extern IntPtr RegisterPowerSettingNotification(IntPtr h, ref Guid g, int flags);
  [DllImport("user32.dll")] static extern bool UnregisterPowerSettingNotification(IntPtr h);
  [StructLayout(LayoutKind.Sequential)] struct LASTINPUTINFO { public uint size; public uint time; }
  [DllImport("user32.dll")] static extern bool GetLastInputInfo(ref LASTINPUTINFO i);
  public int State = -1;
  protected override void WndProc(ref Message m) {
    if (m.Msg == 0x218 && m.WParam.ToInt64() == 0x8013) State = Marshal.ReadInt32(m.LParam, 20);
    base.WndProc(ref m);
  }
  public static string Read() {
    var w = new DisplayProbe(); w.CreateHandle(new CreateParams());
    var g = new Guid("6fe69556-704a-47a0-8f24-c28d936fda47");
    var reg = RegisterPowerSettingNotification(w.Handle, ref g, 0);
    for (int i = 0; i < 50 && w.State < 0; i++) { Application.DoEvents(); System.Threading.Thread.Sleep(20); }
    UnregisterPowerSettingNotification(reg); w.DestroyHandle();
    var li = new LASTINPUTINFO(); li.size = 8; GetLastInputInfo(ref li);
    var name = w.State == 0 ? "off" : w.State == 1 ? "on" : w.State == 2 ? "dimmed" : "unknown";
    return name + " " + ((uint)Environment.TickCount - li.time) / 1000;
  }
}
'@
[DisplayProbe]::Read()
