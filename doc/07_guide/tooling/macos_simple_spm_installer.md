# macOS Simple and SPM installer production

The macOS adapter builds separate signed and stapled installer packages for the
Simple Developer SDK and standalone SPM. Release qualification requires a native
macOS runner, the recorded host and architecture, and authorized Apple signing
and notarization credentials. [Distribution plan](../../03_plan/release/1.0.0/simple_spm_distribution_completion_2026-12-20.md)

The stable package identifiers are `org.simple-lang.simple-sdk` and
`org.simple-lang.simple-spm`. They own separate roots under `/usr/local/lib`
and separate entries under `/private/etc/paths.d`. In a fresh macOS login shell,
`path_helper` adds the command directories. If both products are installed, the
SPM-only entry sorts before the SDK entry. Existing user PATH entries can still
affect command resolution. Use `command -v spm` and `command -v simple` to
identify the selected installation, or use either package's absolute path.

## Stage and produce

Prepare a release SDK for the exact platform from the SDK assembler. Supply the
extracted root for SDK setup, or the standalone executable for SPM setup. Sign
all native executable and dynamic library inputs with Developer ID Application
in the producer flow before sealing the chosen payload. The adapter verifies the
requested team without changing the payload bytes. Supply a Developer ID
Installer identity and an authorized `notarytool` keychain profile. Assign an
increasing integer to `--package-version` for each package identifier so OS
upgrades have a stable ordering across upstream prereleases. `--version` names
the exact Simple release in SDK inventory.

```sh
sh scripts/release/build-macos-spm-pkg.shs --product sdk --input "$sdk_root" \
  --arch arm64 --version "$sdk_version" --package-version "$package_build" \
  --installer-identity "$installer_identity" --team-id "$apple_team_id" \
  --notary-profile "$notary_profile" --output "$candidate_pkg"
```

Use `--product spm --input "$spm_binary"` for the separate package. Use
`--stage-root "$new_directory"` in place of the signed package arguments
when checking destination layout. Stage output contains no installer artifacts
or signing evidence. Use staging and fixture checks from the scenario manual
to review the input contract. [SPipe scenario](../../06_spec/03_system/app/spm/feature/macos_spm_pkg_stage_spec.md)

## Qualify the final artifact

Verify the package signature, ticket and Gatekeeper install policy on the
exact candidate. Transfer it to a fresh Mac running the supported macOS version
for the target architecture. With network disabled, install via Installer and
open a new login shell. Inspect command paths and installed package receipts
with `pkgutil --pkg-info`. Run the compiler and SPM from the SDK and execute
the SDK build and local SCV qualification. Exercise SPM's local package install
with a verified fixture. Reconnect for first official package acquisition.
Test both product installation orders and a monotonic upgrade, then confirm
each product owns only its own paths. macOS Installer has no package uninstall
command. Qualify an ownership-aware removal procedure before release, including
the path entry, package receipt and preservation of projects and caches.

Retain macOS build and architecture, artifact digest, installer and application
team identities, receipt IDs, and exact install, upgrade and removal results.
Only promote a package after that native qualification. The adapter does
build-time notarization using the supplied profile. It does not publish assets.
