# SPM deployment adapter proposal

The operator wants one service for macos, ios, android, windows, ubuntu and spm, with locally held login and signing material. This proposal describes the adapter boundary and future verification. It does not assert provider integrations are installed. See [host findings](../01_research/local/spm_deployment_tooling.md) and [provider requirements](../01_research/domain/spm_deployment_tooling.md).

## Local profile boundary

The proposed launcher at `src/app/spm/deploy.shs` initializes one private directory per target under `~/.spm-deploy`. Provision the trusted local `tool` executable and directory with mode 0700. Keep `login`, `signing-key` and `artifact` as owner-only 0600 files. The launcher may omit a signing key for ubuntu or spm when signing is delegated to the store or registry. Never fabricate key files to satisfy a probe. Where permitted, keep only local credential references in these files. Reject wrong ownership, links and unsafe permissions before use. On Windows require equivalent owner-only ACLs before qualifying a native runner.

The adapter runs in its profile directory with a fixed verb, check or publish. Only HOME, PATH and SPM_TARGET are required environment inputs. Resolve trusted absolute tool paths. Do not receive executable paths, shell fragments or arbitrary destinations from a client. Keep login files and signing keys outside the checkout, container mounts, logs, environment, command arguments, sync and artifact caches. Use provider-supported local authentication. If the provider requires transferring a private key or password to another runner, block that route. The account owner handles identity verification, MFA, agreements and payment directly with the provider.

## Scheduling and evidence

1. **Check** on demand. Verify the selected account's permissions, artifact format, digest, app ID, version, signing identity, destination and tool versions. Check must leave provider state unchanged. Allow all-target readiness checks. Return only target, phase and an allowlisted result code.
2. **Build** with Simple orch if needed. Send only a pinned source revision and nonsecret inputs to an admitted worker. A container can prepare dependencies. Route Apple archives and final export to a Mac with the correct Xcode and SDK. Verify returned build evidence and digest locally before signing. Do not use a generic Linux container for Apple signing.
3. **Publish** one explicitly selected target and audience. Bind approval to the provider, identity, version, digest and channel. Serialize by app and channel. Recheck before upload. On timeout query the provider for the same version before retrying. Stop on a different digest for an existing version. Never promote other channels as a side effect.
4. **Confirm** with an independent readback and clean installation. Keep an owner-only SDN journal with the artifact digest, nonsecret submission identifier, phase, time and result. An adapter exit status alone cannot distinguish uploaded, processing, rejected and available. Leave ambiguous submissions pending reconciliation. On rejection retain the previous distribution and publish a corrected version under the provider's version rules.

## Qualification before enabling each route

| Exercise | Required evidence |
|---|---|
| Missing credential, unsafe mode, untrusted worker or mismatched signature | Refusal before upload, no credential values in diagnostics |
| Repeated check and interrupted submission | No writes on check and no duplicate submission after reconciliation |
| macos and ios | Gatekeeper acceptance of the distributed bytes or Store build availability, and TestFlight install of the exact iPhone build |
| android and windows | Track version code installed on Android and the intended package identity installed on Windows |
| ubuntu and spm | Correct revision installed from the selected channel and exact package digest installed from the selected registry |

Open decisions include direct versus store distribution, beta versus public audience, Ubuntu packaging and the SPM registry. Confirm these separately for each release.
