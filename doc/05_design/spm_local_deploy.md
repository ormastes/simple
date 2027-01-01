# Local SPM deployment operations

From a trusted Simple checkout on macOS or Linux, run `sh src/app/spm/deploy.shs init`. This creates empty, owner-only directories under `~/.spm-deploy` and preserves existing files. Keep that directory outside all repositories and synced folders.

Each directory named `macos`, `ios`, `android`, `windows`, `ubuntu` or `spm` belongs to one release operator. Provision these files locally.

| File | Mode | Purpose |
| --- | --- | --- |
| tool | 0700 | Trusted platform adapter executable with an absolute interpreter path |
| login | 0600 | Adapter-specific account file or credential reference |
| signing-key | 0600 | Key or local key reference, optional for Ubuntu and SPM |
| artifact | 0600 | Nonempty release payload, packaged as one file |
| orch or container | 0700 | Optional Apple launcher, exactly one if used |

Use real files owned by the operator. Keep directories at 0700. Rotate credentials by replacing files while the service is stopped. Remove local credentials and revoke provider access when retiring a profile.

The adapter runs from its profile with HOME, system PATH and SPM_TARGET. Use absolute paths for additional programs. Implement `./tool check` to verify account, expected product ID, version, payload digest, signature and destination without uploading. Implement `./tool publish` to submit only that verified release and return zero upon a provider receipt. Keep receipts locally and consult them before any retry. Output is discarded. Never pass secret values in arguments or logs. Trusted adapters have operator access and must enforce these rules themselves.

For Apple jobs a launcher receives `./tool check` or `./tool publish`. Use Simple orchestration or container tooling there for build preparation. Run signing on the trusted Mac and never mount the credential directory into a remote job. Windows adapters can submit a previously signed package from the control host. Platform tools, developer enrollment and signing identities are provisioned separately.

Run `sh src/app/spm/deploy.shs check all` and inspect each result. For an authorized release use `sh src/app/spm/deploy.shs publish ios` or another target. The explicit CLI target `all` processes each independently in order and returns failure if any failed. Earlier submissions remain live. Retry only confirmed failures. A stale .busy directory requires checking for a running adapter before removing it.

For a persistent private pipe, start `sh src/app/spm/deploy.shs serve`. Send one newline-terminated `check ios` per request, substituting any one target. The service replies with a line such as `ios ready` or `ios error login`. EOF stops it. Only a trusted local parent should start `serve --allow-publish`, which also accepts `publish ios` and returns `ios submitted` on success. Never expose this pipe to untrusted clients. Submission reflects adapter status and does not imply store review or publication.
