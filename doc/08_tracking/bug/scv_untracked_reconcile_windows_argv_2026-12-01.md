# SCV untracked reconciliation exceeds Windows argv limit

Status: OPEN. Observed 2026-12-01. Read-only reproduction by Astra.
No source fix, runtime test PASS or target qualification is claimed.

Producer: pure-Simple Stage 2 SHA-256
`658d1176189bcc0f07798c4498c157b95b6e19357818f465e4242f2c2f1607ee`.
The retained source owner is `src/app/compiler_entrypoint/inventory_events.spl`
near line 1015 in the producer snapshot and line 1047 in the reviewed tree.

The inventory was cold-initialized while the worktree's sparse index was
incomplete. Its cursor retained 15,440 supposedly untracked source identities.
After checkout completed, only the two newly authored candidate specs remained
untracked, and both already existed in the retained membership. The reconciler
classified the other 15,438 paths as removed and attempted to determine their
tracked status using one literal `git ls-files --cached -- <paths...>` call.

Reconstructing that exact read-only command produced 894,537 command-line
characters. Windows rejected process creation with error 206 before Git ran.
The compiler emitted `SCV-E-ADMISSION: untracked-membership-reconcile-failed`.
Candidate additions alone do not explain this failure; the previously incomplete
index and the unbounded reconciliation argv do. This does not diagnose the
independent native codegen wait.

Preserve the old CURRENT cursor, membership digest
`0396c5617733e3755f591b57132c0ed3a467d5f20580494eda36db342a8cca94`
and its `.paths` blob as reproducer inputs. Do not delete candidate specs or
invalidate every cache. Begin inventory initialization only from a stable,
complete index. A future qualified diagnostic may use the supported explicit
SCV cold-init/source-authority refresh mechanism while retaining old evidence.

Repair proposal: bound literal pathspec batches by platform command-line size,
check every subprocess result, preserve unexpected-path rejection and error
precedence, and retain the original process-creation reason. Regress empty,
addition-only, removed, now-tracked, quoted/CR/unexpected output and large
Windows inventories with a real owner-path test and no admission bypass.
The present native-build investigation exhausted its six-attempt budget;
this report does not authorize another build or mark the defect resolved.
