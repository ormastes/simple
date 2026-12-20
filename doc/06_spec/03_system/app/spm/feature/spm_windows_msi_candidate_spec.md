# Windows Installer materializes Simple and SPM candidate payloads

**Requirement** `REQ-SPM-WINDOWS-MSI-001`

Run the [SPipe scenario](../../../../../../test/03_system/app/spm/feature/spm_windows_msi_candidate_spec.spl) on an x64 Windows fixture host with WiX 6 on PATH.

1. Build the standalone SPM, SDK MSVC and SDK GNU MSI candidates from fixture inputs.
2. Use Windows Installer to extract each cabinet into an administrative image. Check the standalone and bundled SPM bytes, the SDK compiler and its nested resource.
3. Ask the producer to build an MSVC installer from the GNU tree. Check that the ABI mismatch is reported and the installer file is absent.

For the installed scenario, set `SIMPLE_TEST_WINDOWS_MSI_EVIDENCE_DIR` to a new directory on a disposable Windows x64 host and run SPipe in elevated Windows PowerShell. The test installs the first SDK, resolves and launches its commands from a fresh shell, deletes and repairs its bundled SPM fixture, installs the newer SDK, and rejects the downgrade. It installs standalone SPM alongside the SDK, verifies SPM still resolves after SDK removal, and checks that the original machine PATH is restored after final uninstall. Installer logs are retained in the evidence directory.

The fixture uses unsigned local inputs. The signed release candidate requires its own clean-host evidence.
