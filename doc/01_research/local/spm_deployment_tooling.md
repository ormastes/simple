# SPM deployment tooling audit

The baseline is Simple main at `7118b0e379` on 2027-01-01. This audit covers the shared deployment service. The [ownership map](../../03_plan/infra/ecosystem_presentation/repository_ownership.md) assigns Office and its CLI to simple-ide. Build from a pinned product revision there. The compatibility target in `scripts/check/build-office-standalone-target.shs` checks the standalone build contract and provides no store receipt.

## Observed capabilities

| Probe on the Mac | Result | Consequence |
|---|---|---|
| Xcode version, iPhoneOS SDK version and notarytool lookup | Xcode 27.3, SDK 27.3, notarytool resolved | Can prepare Apple builds. The current keychain search returned zero valid code signing identities. Check the selected local signing profile before export. |
| Android SDK and Java | Build Tools 36.0.0 includes aapt2, apksigner and zipalign. adb resolves. bundletool reports 1.18.3. The system Java launcher found no runtime. Homebrew openjdk@21 reports 21.0.13.1. | Pin the local JDK for the Gradle wrapper and check its compatibility. No upload key or Play access inferred. |
| Windows and Ubuntu tools on PATH | No MakeAppx, SignTool, snapcraft or dpkg-deb | Route to a qualified Windows or Ubuntu worker. Other workers were outside this host probe. |
| Package tooling | gh resolves. Simple is absent from PATH. | Use the repository's pure-Simple launcher and probe its supported commands. |

## Integration boundaries

* [SPM dispatch](../../../src/app/spm/main.spl) routes publish through [cmd_publish](../../../src/app/spm/cmd_publish.spl) to [publish_cli](../../../src/app/pkg/publish_cli.spl). Dry run checks archive, sidecar, registry, scoped package, exact version and kind. Preparing a proposal additionally needs the repository, immutable tag, release asset URL and absolute proposal output. Neither action proves public availability.
* [Registry readback](../../../src/app/pkg/registry_hosted_readback.spl) checks hosted data before activation. Retain separate evidence for asset upload, registry acceptance and successful installation by a clean client.
* [Orchestrator remote build](../../../src/app/orchestrator/remote_build_service_port_v3.spl) has remote context admission and container completion verification. Reuse those controls for build evidence. Signing permissions must remain independent of build authority.
* The [earlier deploy menu](../../05_design/remote_error_report_and_spm_deploy.md) describes application workflows. Require provider evidence before reporting a release.

See [platform prerequisites](../domain/spm_deployment_tooling.md) and the [adapter proposal](../../05_design/spm_deployment_tooling.md).
