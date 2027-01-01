# Developer enrollment and deployment channels

These are candidate routes for the six SPM targets. The publisher must choose the account owner, application identity, distribution channel and audience. Keep legal details, verification documents and authentication material on the owner's machine. Enter required enrollment data directly in each provider's portal. The service needs only an opaque profile reference and readiness status.

## macOS and iPhone

[Apple enrollment](https://developer.apple.com/help/account/membership/program-enrollment/) requires a two-factor Apple Account and developer membership for distribution. Determine individual versus organization. For organizations prepare the legal entity name, D‑U‑N‑S number where applicable, website, work email and an authorized representative. Confirm agreements and the team identifier. One team can cover both targets with separate provisioning decisions.

* **macos**. For direct distribution, use Xcode, codesign with Developer ID Application, hardened runtime and timestamp. For a signed installer use productbuild with Developer ID Installer. [Submit for notarization](https://developer.apple.com/documentation/security/notarizing-macos-software-before-distribution) with xcrun notarytool, wait for acceptance, staple and validate the ticket, then check Gatekeeper on a clean Mac. Record the download URL separately. Mac App Store distribution requires the store route and matching entitlements.
* **ios**. Register the bundle ID, capabilities and App Store Connect record. Prepare distribution signing and provisioning. Archive for device with xcodebuild and [upload through Xcode or Transporter](https://developer.apple.com/help/app-store-connect/manage-builds/upload-builds). Wait for processing and check the intended [TestFlight group](https://developer.apple.com/help/app-store-connect/test-a-beta-version/testflight-overview/). Public release requires its own review and release decision.

## Android

Prepare a [verified Play Console developer account](https://support.google.com/googleplay/android-developer/answer/13628312?hl=en), owner contact and identity information, organization verification where applicable, package name, store declarations and testing eligibility. Configure [Play App Signing](https://developer.android.com/studio/publish/app-signing) with a separate local upload key. Gradle produces a release AAB. Verify its JAR signature and validate with bundletool. Use apksigner for APKs. Complete initial app setup and first upload in Play Console. For subsequent releases grant narrow app access to the publisher identity, then use [Android Publisher edits](https://developers.google.com/android-publisher/edits) to upload the bundle, update the selected track, validate, commit and read back the version code.

## Windows

[Register in Partner Center](https://learn.microsoft.com/en-us/windows/apps/publish/get-started), verify the individual or company, reserve a name and bind the manifest to the assigned package identity and publisher. Build MSIX with the Windows SDK MakeAppx. For sideloading use [SignTool](https://learn.microsoft.com/en-us/windows/msix/package/sign-app-package-using-signtool) with a trusted signing certificate matching the publisher and verify the installed package. For Store delivery complete the [initial submission](https://learn.microsoft.com/windows/apps/publish/publish-your-app/msix/create-app-submission) in Partner Center. Associate the authorized Entra application and use the [packaged app submission API](https://learn.microsoft.com/en-us/windows/uwp/monetize/create-and-manage-submissions-using-windows-store-services) for updates. Track certification and availability separately.

## Ubuntu

For Snap Store distribution use [Ubuntu One](https://documentation.ubuntu.com/craft-store/latest/tutorials/snap-store-login-ubuntu-one/), [reserve the snap name](https://snapcraft.io/docs/reference/development/registering-your-app-name/) and confirm publisher rights. Build with Snapcraft on Ubuntu, check confinement and interfaces, upload the snap, then [release its revision](https://documentation.ubuntu.com/snapcraft/9.0/how-to/publishing/manage-revisions-and-releases/) to the chosen channel. Verify install and refresh in a fresh VM. A private Debian repository instead needs an authorized repository operator, dpkg-deb, signed APT metadata and client trust configuration.

## SPM

Use the [Simple package workflow](../local/spm_deployment_tooling.md). Confirm the registry binding, namespace owner, repository release rights, immutable version and authorized registry signer. A developer store account grants no registry authority.
