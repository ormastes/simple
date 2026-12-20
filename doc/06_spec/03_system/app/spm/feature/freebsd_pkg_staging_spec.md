# FreeBSD packaging stage

**Requirement** `REQ-SPM-FREEBSD-001`

1. Stage a fixture SDK archive for FreeBSD 14 amd64 and verify that the complete SDK payload and both commands are in the package tree. Check the manifest ABI, payload digest and conflict declaration.
2. Stage pinned standalone SPM and verify that its tree contains only SPM and declares the SDK package conflict.
3. Request staging with an incorrect digest and with an SDK that omits standalone SPM. Verify failure and absence of staged output for both inputs.

The [executable SPipe scenario](../../../../../../test/03_system/app/spm/feature/freebsd_pkg_staging_spec.spl) calls the same shell acceptance check used on a portable staging host. Native qualification separately requires the real FreeBSD package manager and candidate payloads.
