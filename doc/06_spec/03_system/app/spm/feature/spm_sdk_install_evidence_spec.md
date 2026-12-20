# SPM evidence for an installed Simple SDK

**Requirement** `REQ-SPM-SDK-001`

**Scenario** [Executable SPipe spec](../../../../../../test/03_system/app/spm/feature/spm_sdk_install_evidence_spec.spl)

**Plan** [Simple and SPM distribution completion](../../../../../03_plan/release/1.0.0/simple_spm_distribution_completion_2026-12-20.md)

1. Run SDK qualification with locally built fixture archives. The working client is copied outside the SDK prefix, identifies itself with `spm --version`, extracts a library containing `fixture/ping.spl` and writes `tools-install.sdn` with the archive digest. Verify all six gates pass and the receipt identifies the relocated client.
2. Run qualification in release mode for a fixture that declares embedded SPM only. Require the SPM gate to reject it.
3. Run qualification with a client that returns success for a valid archive without writing the library or receipt. Require, and verify, an SPM gate failure.

The shell self-test covers the qualification gate with fixture clients. Native release qualification uses the actual SPM executable and SDK bytes from the candidate.
