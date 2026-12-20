# FreeBSD native Simple and SPM packages

**Requirement** `REQ-SPM-FREEBSD-001`

Build on the same FreeBSD amd64 major as the declared package ABI. Use the SHA-256 from the qualified SDK or standalone SPM record as the producer input. The SDK input is the exact release-variant FreeBSD SDK archive from the regular assembly path. The SPM input is the standalone executable.

```sh
sh scripts/release/package-freebsd-pkg.shs sdk VERSION FREEBSD_MAJOR SDK.spk SDK_SHA256 --out-dir OUTPUT
sh scripts/release/package-freebsd-pkg.shs spm VERSION FREEBSD_MAJOR spm SPM_SHA256 --out-dir OUTPUT
```

The SDK package owns `/usr/local/libexec/simple-sdk` and the `simple` and `spm` command paths. The standalone package owns the same public `spm` command. They declare a package conflict, so switching between products requires removing the old package through `pkg` before installing the other. Project files and user-local SPM state stay outside the package-owned prefix. Native package installation uses `pkg add` after independently verifying the recorded artifact digest.

Run the portable staging check with `sh scripts/check/check-freebsd-pkg-staging.shs`. The stage option builds the precise file and metadata layout for inspection and never emits a native package. Before promoting either product, use its real final package on a clean FreeBSD host to verify offline installation, command identity, one installed primitive, package ownership, upgrade and removal. Verify both install orders and preservation of user state when switching products. Keep host major, artifact digest, payload digest, version, path and execution receipts together.

This producer and staging evidence leave the FreeBSD release row pending until final native artifacts and clean-host receipts exist. [Regression scenario](../../../../test/03_system/app/spm/feature/freebsd_pkg_staging_spec.spl) · [FreeBSD pkg-create manual](https://man.freebsd.org/cgi/man.cgi?query=pkg-create&sektion=8&manpath=FreeBSD+14.4-RELEASE+and+Ports)
