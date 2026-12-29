# Plan an app package with SPM

**Requirement** `REQ-SPM-APP-PACK-001` provisions the Android and iOS planning route in the [distribution plan](../../../../../03_plan/release/1.0.0/simple_spm_distribution_completion_2026-12-20.md).

From the application root, run `spm app pack --target=android --renderer=tauri --format=apk --manifest=mobile.sdn --dry-run`. The planner validates the descriptor, reports the selected backend and expected artifact path, and lists the platform adapter's commands. The output shows what the adapter would attempt. This command does not stage files or run a build.

To build a release, name the app's own shell project in the descriptor (`gui.project`, a relative path) and run the same command with `--release` instead of `--dry-run`. SPM checks the descriptor, then runs `<project>/scripts/package.shs` with `--target --format --id --version --out` and reports success only when that script succeeds and the artifact exists. Signing material stays outside the repository: set `SIMPLE_ANDROID_KEYSTORE_PROPERTIES` to a properties file, or `APPLE_DEVELOPMENT_TEAM`. Without it the build is refused, unless `--allow-unsigned-dev` asks for an unsigned one. An app without `gui.project` can only be planned.

The [SPipe scenarios](../../../../../../test/03_system/app/spm/feature/spm_app_pack_plan_spec.spl) check the APK override, the iOS development `.app`, and the build through a shell project with its unsigned, failing and empty cases, and refusals for an execution request without a project, an unavailable renderer, or a target/format mismatch. Desktop delivery, and Pure Simple web rendering require separate qualification.
