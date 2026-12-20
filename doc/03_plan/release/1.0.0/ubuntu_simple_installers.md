# Ubuntu Simple SDK and SPM installer production

A direct SDK installer includes a standalone SPM executable. The standalone package can be upgraded separately. Both packages may coexist. Debian owns their files and `update-alternatives` selects a single `spm` command. Automatic selection prefers standalone SPM while it is installed. Removing it restores the bundled SPM when the SDK is present. The SDK always owns `/usr/bin/simple`.

Build on an Ubuntu host with GNU tar, dpkg, and binutils. Supply the exact SDK archive and the matching `qualification_summary.sdn` from `qualify-sdk-install.shs`. The producer requires all six passing SDK gates, a matching archive digest, a GNU release ABI and an ELF SPM of the declared architecture. The selected Ubuntu baseline is 24.04. The inputs come from the release build and qualification jobs.

```sh
sh scripts/release/build-ubuntu-simple-deb.shs \
    --product sdk --sdk-archive path/to/simple-sdk.spk \
    --qualification-summary path/to/qualification_summary.sdn --out-dir path/to/debs
sh scripts/release/build-ubuntu-simple-deb.shs \
    --product spm --sdk-archive path/to/simple-sdk.spk \
    --qualification-summary path/to/qualification_summary.sdn --out-dir path/to/debs
```

The producer currently sources both packages from the qualified SDK. Published standalone SPM still needs its own version and clean-host qualification. The package origin SDN records the inner SDK digest and installed SPM path. Release CI must measure the outer DEB digest, test installation and upgrades from its final bytes, verify prerequisite libraries on clean amd64 and arm64 Ubuntu, and exercise official acquisition with the installed client before publishing either package. The [SPipe scenario](../../../../test/03_system/app/spm/feature/ubuntu_simple_deb_lifecycle_spec.spl) tests Debian ownership and lifecycle against isolated package database roots.

## Local APT lifecycle verification

Use a disposable Ubuntu 24.04 minimal root filesystem with APT and the declared package dependencies already provisioned. Keep the root free of Simple and SPM. The test copies it into two temporary roots and preserves the supplied baseline. Run as root on a native Ubuntu host or in Ubuntu WSL so `chroot` can execute the target ABI.

```sh
sh test/fixtures/spm/ubuntu_simple_deb_lifecycle.shs --ubuntu-root /path/to/noble-root
```

This mode runs APT in an isolated network namespace with normal dependency enforcement. It installs in both orders, upgrades, removes, and invokes the installed launchers by command name in a clean process environment. The binaries in this scenario are native fixture executables. Repeat the candidate tests with the actual shipped compiler and package manager to qualify Simple or SPM behavior.

The first execution passed on Ubuntu 24.04 amd64 under WSL with a fresh Noble minbase and the declared prerequisites. It exercised the real APT and dpkg lifecycle with network isolation.
