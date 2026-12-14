# CSO-04: SSH Host Setup Wizard

Unit specification covering `REQ-CSO-04` (`src/app/llm_caret/workbench/host_setup.spl`).

## Scenarios Verified

1. **Host Input & Role Validation**: Validates alias, IPv4/IPv6/DNS host or IP (rejecting option-injection strings), port range (`1..65535`), SSH user, and non-empty host role selection.
2. **Host Key Verification**: Advances `Verify -> Connect` on `KnownMatch`, holds `NewFingerprint` until explicit independent user confirmation, and hard-blocks `ChangedKeyBlocked` with `error_code = "host-key-changed-blocked"`.
3. **Private TTY Capture Suspension & Zero-Secret Canary**: Offers external terminal setup when no private TTY exists; otherwise suspends all four capture channels (`capture_suspended`, `keyboard_recording_suspended`, `scrollback_suspended`, `screen_share_suspended`), builds password-free SSH arguments (`-o NumberOfPasswordPrompts=1 -o BatchMode=no -o StrictHostKeyChecking=yes -o UpdateHostKeys=no ... -- <host>`), restores capture on exit, and proves via a fake prompt callback that a secret canary string is absent from canonical SDN, argv, logs, and summary (`host_setup_assert_no_secret_v1`).
4. **Prompt Failure Modes & MFA**: Restores capture channels on `WrongPassword` (keeping `retry_count == 0` with `manual_retry_required = true`), `Cancelled` (`step = Cancelled`), and `MfaChallengeRequired` (holding for explicit `MfaAuthorized`).
5. **Prerequisites & Explicit Review**: Emits per-item remedies without silent elevation when rootless Podman, TTY, gateway route, or package compatibility fails, and requires explicit persistent-change approval before provisioning.
6. **Provisioning Verification & Atomic Rollback**: Rolls back to `previous_version` with `staged_version = ""` and `rollback_performed = true` on digest mismatch, architecture mismatch, health-check failure, or cancellation.
7. **Enrollment & Identity Separation**: Rejects missing credentials or lending the worker credential reference to the CS client profile, handles interrupted heartbeats in `"registered"` state, and transitions `pending-approval -> registered -> healthy`.
8. **Container & Provider Verification**: Checks container probe, interactive shell, and provider readiness, offering private direct login when `provider_login_required` is set.
9. **Lifecycle Separation**: Distinguishes `Detach`, `RemoveFromList`, `RevokeWorker` (draining while preserving dirty worktrees), and `Uninstall` (refusing until drained, revoked, and zero dirty worktrees remain).
