# Ubuntu Simple SDK and SPM package ownership

**Requirement** `REQ-SPM-UBUNTU-001`

[Executable SPipe scenario](../../../../../../test/03_system/app/spm/feature/ubuntu_simple_deb_lifecycle_spec.spl)

1. Build the SDK and standalone SPM Debian packages from a fixture SDK with target-native executables.
2. Install the packages in both orders in separate temporary Debian package roots. Verify the selected SPM owner, exercise an SDK upgrade, and remove each package. The remaining provider must keep the public command until the last provider is removed.
3. Modify the SDK archive and verify the producer rejects the mismatched digest.

The fixture runs the host's Debian package manager and alternatives machinery. Release qualification still needs the real SDK and standalone SPM on clean Ubuntu hosts with their declared dependencies.
