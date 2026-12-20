# macOS SDK and standalone SPM package staging

**Requirement** `REQ-SPM-MAC-PKG-001`

[Executable SPipe spec](../../../../../../test/03_system/app/spm/feature/macos_spm_pkg_stage_spec.spl)

1. Stage a fixture SDK that bundles SPM and a separate SPM executable. Compare
   staged bytes with their inputs and check each product's command directory.
2. Request an installer architecture that disagrees with the SDK inventory and
   reuse the existing stage directory. Verify both requests fail.
3. Remove the bundled executable from the SDK fixture. Require a missing SPM
   diagnostic and verify that the requested stage directory is absent.

The fixture exercises the staging path. Signing, notarization, install,
upgrade and removal still require native macOS evidence.
