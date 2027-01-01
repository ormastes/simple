# Simple 1.0.0 release handover for Simple Office mobile publishing

**2027-01-01 · Open · Private testing only**

The next release operator should help the owner complete Google sign-in first.
In parallel, check Apple membership. Neither store has a confirmed upload.
Stop after private installation and smoke testing. Public rollout, production
submission and external tester invitations need separate authorization.

## Scope and evidence

- This handover belongs to Simple `release/1.0.0`. Build Office in a separate
  [simple-ide checkout](https://github.com/ormastes/simple-ide/tree/ab027eecb40c7525c3e69f31418cf1e174270450).
  File product fixes and tracking there. Leave Simple's frozen Office copies alone.
- The [mobile manifest](https://github.com/ormastes/simple-ide/blob/ab027eecb40c7525c3e69f31418cf1e174270450/packages/simple-office/mobile.sdn)
  declares Simple Office `0.1.0`, ID `com.simple.office`. Confirm ownership and
  available version codes/build numbers in each portal before binding the ID.
  The SDK release number does not set the app version.
- Earlier local builds opened on Android `office16k` and iOS `office-iphone`.
  Both displayed the Office home screen. At the linked revision, Android arm64
  and x86_64 and iOS simulator arm64 engine/runtime archives passed object and
  symbol checks. Local evidence in the build checkout is under
  `build/manual/engines.log` and `build/manual/engine-sha256.txt`.
  No signed AAB or iPhone distribution archive was verified in that build.
- Follow the [SPipe enrollment skill](https://github.com/ormastes/Spipe/blob/main/plugin/skills/developer-account/SKILL.md).
  Simple [PR 22860](https://github.com/ormastes/simple/pull/22860) introduced a
  local adapter service on main. The inspected release checkout lacks
  `src/app/spm/deploy.shs`. Simulated adapters and local source staging do not
  establish store access. Use the portals below.

## Owner and operator responsibilities

The owner completes sign-in, two-step verification, identity checks, agreements,
fees and legal declarations in the provider UI. Confirm publisher type, country,
public name and private tester group with the owner. Check the selected account
and team on screen before each submission. If browser control is unavailable,
let the owner operate the portal and report only the resulting status.

Keep account references and signing files in private unsynced local storage
outside repositories, with owner-only permissions (0700 directories and 0600
files). Use the local Apple keychain for Xcode signing. Never put passwords,
codes, IDs tied to individuals, private keys, payment details or tester links
in Git, chat, command arguments, CI or logs. Pass only the local properties
path or team selector required by the packaging tools. Preserve existing keys.

## Android · Google Play internal testing

1. Resume [Play Console signup](https://play.google.com/console/signup) with
   the owner's chosen alternate Google account. Last confirmed screen was
   two-step verification. Check for an existing enrollment before paying.
   The old account closed for inactivity. Google support on 2025-07-04
   allowed a new account using a different email. Keep that reply private.
   If a policy termination appears, stop and contact Play support.
2. The separate Android Developer Console verification succeeded. Its closure
   and refund request was prepared locally, with no submission confirmed.
   Check support history and package dependencies before sending anything.
   Follow [Google's closure guidance](https://support.google.com/android-developer-console/answer/16641416?hl=en).
   Closing that account is independent of Play enrollment.
3. Complete [registration](https://support.google.com/googleplay/android-developer/answer/6112435)
   and outstanding verification tasks. For a new personal account, use the
   [Play Console app on a real Android device](https://support.google.com/googleplay/android-developer/answer/14316361).
   Verify release permissions and select or create the approved app record.
4. Follow the [mobile build instructions](https://github.com/ormastes/simple-ide/blob/ab027eecb40c7525c3e69f31418cf1e174270450/platform/mobile/tauri/README.md)
   from the product root with a compatible self-hosted Simple compiler.
   Set `ANDROID_NDK_HOME` and `NDK_HOME` to the same installed NDK 28 path.
   Missing `SIMPLE_ANDROID_KEYSTORE_PROPERTIES` blocked signing. Point it to
   the private upload-key properties file. Check the upload certificate against
   Play App Signing or enroll the approved key for a new app. Verify the signed
   AAB, package name, version code and checksum before upload.
5. In [Internal testing](https://support.google.com/googleplay/android-developer/answer/9845334),
   choose the approved tester list, create a release, upload the AAB, add notes,
   resolve blocking checks, review the track and roll out internally. Have an
   authorized tester use the opt-in link and install from Play.

## iOS · TestFlight internal testing

1. Sign in to [Apple Developer](https://developer.apple.com/account/).
   An April 2024 expiration notice is the last membership evidence. Confirm
   current status before renewing, enrolling or joining an existing team.
   Check agreements and app access in [App Store Connect](https://appstoreconnect.apple.com/).
2. Xcode was installed but the local keychain had no valid signing identity.
   Select the approved team in Xcode, configure distribution signing and
   provisioning, and verify the explicit bundle ID and app record match.
   Resolve any ownership conflict before proceeding.
3. Use the linked mobile build instructions with `APPLE_DEVELOPMENT_TEAM`
   set locally. Build for physical iPhone arm64 with a fresh build number.
   Validate signing, entitlements, version and archive in Xcode Organizer
   or verify the exported distribution IPA. [Upload](https://developer.apple.com/help/app-store-connect/manage-builds/upload-builds/)
   through Organizer or Transporter once. Wait for processing and resolve
   export compliance with the owner.
4. In TestFlight, add the processed build to the approved
   [internal group](https://developer.apple.com/help/app-store-connect/test-a-beta-version/add-internal-testers/).
   Confirm an eligible tester installs it on an iPhone via TestFlight.

## Completion and recovery

For each platform record the product commit, SDK revision, artifact digest,
version/build, upload time, provider processing state, private group assignment
and physical-device result in the release evidence. Keep sensitive receipts
local. An upload receipt alone leaves the task open.

On each installed build open Office, create a document, save it, restart,
reopen it and check the saved text. Record any failure against the product.
If upload status is uncertain, inspect the portal before retrying. For a bad
build, stop further distribution, remove tester access or expire the TestFlight
build as appropriate, then issue a corrected build with a new number.
