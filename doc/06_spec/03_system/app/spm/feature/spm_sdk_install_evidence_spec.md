# SPM evidence for an installed Simple SDK

**Requirement** `REQ-SPM-SDK-001`

**Scenario** [Executable SPipe spec](../../../../../../test/03_system/app/spm/feature/spm_sdk_install_evidence_spec.spl)

**Plan** [Simple and SPM distribution completion](../../../../../03_plan/release/1.0.0/simple_spm_distribution_completion_2026-12-20.md)

1. Run SDK qualification with two locally built fixture archives. The working fixture extracts a library containing `fixture/ping.spl` and writes `tools-install.sdn` with the archive digest. The second client returns success for the same valid archive without writing either file.
2. Verify all six qualification gates pass for the working fixture. For the second archive, require the SPM gate to report a missing or mismatched installed fixture or receipt and reject the SDK.

The shell self-test covers the qualification gate with fixture clients. Native release qualification uses the actual SPM executable and SDK bytes from the candidate.
