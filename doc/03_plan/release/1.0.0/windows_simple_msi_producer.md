# Windows Simple and SPM MSI candidates

The Windows x64 producer creates a machine-scoped MSI with an embedded cabinet. The direct SDK MSI includes SPM. Windows Installer owns the files, install-root registry value and machine PATH entry. The GNU SDK, MSVC SDK and standalone SPM have separate upgrade identities and roots under Program Files. A newer Windows Installer product version upgrades the corresponding installation. The release owner assigns a monotonic three-part MSI version.

Use Windows PowerShell and WiX 6 to build from staged artifacts. The SDK input is the extracted release tree containing `SDK_INVENTORY.sdn` and `bin`. It must declare the selected Windows ABI, the release variant, `bin/simple.exe` and `bin/spm.exe`. For the standalone installer, pass the candidate x64 SPM executable.

```powershell
.\scripts\release\build-windows-simple-msi.ps1 -Product sdk-msvc -Version 1.0.77 -Payload C:\stage\sdk-msvc -Output C:\stage\Simple-SDK-msvc.msi
.\scripts\release\build-windows-simple-msi.ps1 -Product spm -Version 1.0.77 -Payload C:\stage\spm.exe -Output C:\stage\SPM.msi
```

The producer writes an unsigned candidate. Release signing and exact-byte verification apply to that file. Qualify the final signed installer on a clean Windows host with new-shell command resolution, SDK compile/run, SPM acquisition, repair, upgrade, uninstall and both product install orders. For coexistence, the existing machine PATH order determines which command resolves first. Explicit executable paths under `Simple\SDK-msvc\bin`, `Simple\SDK-gnu\bin` or `Simple\SPM\bin` select the installed provider. WinGet can use the same installer after direct qualification.

**REQ-SPM-WINDOWS-MSI-001.** Windows Installer can materialize standalone SPM and both x64 SDK payloads with their original bytes. A mismatched SDK ABI cannot produce an MSI. Run `.\scripts\release\test-windows-simple-msi.ps1` to check fixture builds and administrative extraction in a temporary directory.

See the [distribution plan](simple_spm_distribution_completion_2026-12-20.md) and the [WiX upgrade contract](https://docs.firegiant.com/wix/schema/wxs/majorupgrade/).
