# Hosted release PR stale-base refusals

Both Required Gates jobs ran under actual GitHub `pull_request` events. Each
passed the trace gate and its selftest, bug-record and evidence-digest checks,
the concurrent seal fixture, the full seal scan (3,094 SDNs, zero stale), and
all 120 fast-gate rows. The sole failure was the final `Refuse a stale release
PR merge candidate` step. It exited `1` with `Release base changed during
validation. Sync the PR and validate the new merge tree.`
[#19251 job](https://github.com/ormastes/simple/actions/runs/50829641511/job/156873231664) · [#19252 job](https://github.com/ormastes/simple/actions/runs/50829880283/job/156874045945)

| PR | Synthetic merge | First parent (event base) | Second parent (PR head) | Landed merge | Shared tree |
| --- | --- | --- | --- | --- | --- |
| #19251 | `dd3212cdcc0b9d75e8b99b98e68c02de21ccb426` | `156554cf9cde1a7db81c066c0682a91806107206` | `63d232600d0f75d2a8b8b09f6dcd7b3daa5d01ea` | `2cdbf9d50704debd85fe5f1f3398cb6ffabbbc1a` | `ed055568dbdd27299aa9f94bc3ca8bc3d338f7ad` |
| #19252 | `2d7855c67909bb9f71304f8f04aec04ab7f1e0a4` | `2cdbf9d50704debd85fe5f1f3398cb6ffabbbc1a` | `534a4433eb86ff8335dfd43b05b2ad8e7bb7ed1f` | `6d38d5c2f1835695f4c2a88571928c8a16939172` | `3b2fd82dab8604afde4b1522a12544fd6e957958` |

The landed commits retain the same ordered parents and trees as their
respective synthetic merges. Both PRs had already landed when the jobs reached
the final check. The protected first-parent history had advanced to
`02f6282adf8be140411a99c3aceaeca9ac5fa8d8` before the first refusal
(15:22:32 UTC, 2026-12-21), and to
`a358d96ae448a9c3539bb8d8351213e6cce6b4e3` before the second
(15:24:45 UTC). The jobs log the event base and refusal. The value from their
live remote lookup is unavailable in the logs.

This evidence covers release base freshness. The separate stale-receipt control
exercises receipt source identity, and merge-group coverage remains offline.
[Stale-receipt control](https://github.com/ormastes/simple/pull/19174)

The fresh Required Gates dispatch passed on release commit
`4af595689489deda85d34081f67395cbf5f31844` (attempt 1). It passed the trace
selftest and background contract checks. The fast step reported no PR range,
so it ran no PR fast-tier rows. GitHub marked the trusted merge-group tier,
release merge-tree full seal check and final stale-PR guard as skipped. The
retained full log SHA-256 is
`01ac35daf505976175ea71fe76c7346a01c10131c4f7391743f628f185cc235c`.
[Fresh dispatch job](https://github.com/ormastes/simple/actions/runs/50834536103/job/156890266455)

In the later #19260 `pull_request` job, traceability, the full seal step
(3,094 SDNs, zero stale) and all 120 fast-gate rows passed. The final stale-PR
guard refused the candidate at 16:12:55 UTC, after #19260 had landed at
16:08:54 UTC on 2026-12-21. Synthetic merge
`30e8d2c893b59d8c4638e7814ac807126af68246` and landed merge
`210dc37137aad42fc4350efa57ee74f8224718b2` share tree
`40e1a676c039ad904b22da5cf5d1ef0743791323` and ordered parents
`ec6a4ec9ed5211cc3f071fe88a7277561625caa6`,
`f79c21c0f5782ab2a7816ce6bda96b22ccce7345`. The retained full log SHA-256 is
`b04278c00ec2329ce345a6aebfbc82bb6fb427167219abe81d897e2169a08896`.
[#19260 hosted job](https://github.com/ormastes/simple/actions/runs/50842197185/job/156917015301)

The table below gives SHA-256 digests of the retained failing-step output.
These PowerShell commands retrieve the same scope from GitHub without rerunning
the workflows.

```powershell
gh run view 50829641511 --repo ormastes/simple --job 156873231664 --log-failed |
  Set-Content -Encoding utf8 stale-release-19251-job-156873231664.log
gh run view 50829880283 --repo ormastes/simple --job 156874045945 --log-failed |
  Set-Content -Encoding utf8 stale-release-19252-job-156874045945.log
Get-FileHash -Algorithm SHA256 stale-release-19251-job-156873231664.log, stale-release-19252-job-156874045945.log

gh api repos/ormastes/simple/git/commits/dd3212cdcc0b9d75e8b99b98e68c02de21ccb426 --jq '{tree:.tree.sha,parents:[.parents[].sha]}'
gh api repos/ormastes/simple/git/commits/2d7855c67909bb9f71304f8f04aec04ab7f1e0a4 --jq '{tree:.tree.sha,parents:[.parents[].sha]}'
```

| Job | Failing-step log SHA-256 |
| --- | --- |
| 156873231664 | `43bb58fc404dbdd4563394556bfa5c48f7aed608968714e952820a3c192fe1bb` |
| 156874045945 | `d58975a27918cb265d686bbee0828b12821ea38a64cf3e17c423a7da47447e7a` |

Use the same `gh run view` commands with `--log` for the successful preceding
steps. The corresponding retained full-log SHA-256 digests are
`57618f2132f6f82295b3b5992574648c11c7c6634051c3fd20ee6b04579da153` for
#19251 and `bc1d8f8e83fe8b4fb1deb54eb04f9e1db4379ae70a1abb6b26d2a82614714d42`
for #19252.
