# Plan an app package with SPM

**Requirement** `REQ-SPM-APP-PACK-001` provisions the Android and iOS planning route in the [distribution plan](../../../../../03_plan/release/1.0.0/simple_spm_distribution_completion_2026-12-20.md).

From the application root, run `spm app pack --target=android --renderer=tauri --format=apk --manifest=mobile.sdn --dry-run`. The planner validates the descriptor, reports the selected backend and expected artifact path, and lists the platform adapter's commands. The output shows what the adapter would attempt. This command does not stage files or run a build.

The [SPipe scenarios](../../../../../../test/03_system/app/spm/feature/spm_app_pack_plan_spec.spl) check the APK override, the iOS development `.app`, and refusals for an execution request, an unavailable renderer, or a target/format mismatch. Signed artifacts, desktop delivery, and Pure Simple web rendering require separate qualification.
