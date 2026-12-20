# Windows Installer materializes Simple and SPM candidate payloads

**Requirement** `REQ-SPM-WINDOWS-MSI-001`

Run the [SPipe scenario](../../../../../../test/03_system/app/spm/feature/spm_windows_msi_candidate_spec.spl) on an x64 Windows fixture host with WiX 6 on PATH.

1. Build the standalone SPM, SDK MSVC and SDK GNU MSI candidates from fixture inputs.
2. Use Windows Installer to extract each cabinet into an administrative image. Check the standalone and bundled SPM bytes, the SDK compiler and its nested resource.
3. Ask the producer to build an MSVC installer from the GNU tree. Check that the ABI mismatch is reported and the installer file is absent.

The fixture verifies MSI production and payload materialization. The release candidate still requires signing and installed lifecycle verification on a clean host.
