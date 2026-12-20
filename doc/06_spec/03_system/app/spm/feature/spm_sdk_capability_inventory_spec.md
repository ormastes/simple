# SDK capability inventory

**Requirement** `REQ-SPM-SDK-002`

1. Run `sh scripts/release/validate-downloads-manifest.shs test/fixtures/release/downloads_v1/two_windows_abis.sdn --sdk-capabilities`.
2. Require a successful exit, the inventory schema, and an SPM capability owned by each of the two Windows ABI-specific SDK rows.

The fixture verifies inventory projection. Device installation and SDK qualification use their own test lanes.
