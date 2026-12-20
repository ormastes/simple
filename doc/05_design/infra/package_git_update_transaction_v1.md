# Single-alias Git workspace updates

`update_workspace_git_alias` begins with an existing schema-2 lock and an
owned POSIX symlink to its clean Git checkout. It resolves one explicitly
named branch in the isolated update planner. The manifest and lock snapshots,
origin, commit, checkout state and current link are checked before the swap.
The planner preserves unselected entries and the original dev selection.
Pinned commits, tags, path dependencies, offline and frozen updates are refused.
Current Windows checkout views need a separate replacement owner, so this entry
refuses them before workspace mutation.

The writer uses the same `package.lock.sdn.view-writer` lock as install, add
and remove. It publishes a canonical no-replace `.simple-git-update.sdn`
journal and synchronizes the workspace directory before replacing the view.
The journal records the exact old and new lock digests and the verified Git
view witnesses. It contains no payload bytes. The POSIX view replacement
uses the existing symlink owner. The writer syncs the view directory and
checks the original workspace inputs again before the atomic rooted lock
write. That write is the sole commit decision.

Recovery uses the physical lock bytes. The old digest restores the old view
and the new digest completes the new view. The selected lock entry must
match the journal's source and commit. Recovery only replaces a view that
matches one of the verified Git witnesses. Unknown bytes, targets or missing
checkouts preserve the journal and stop the operation. Recovery synchronizes
both directories (whose supplied spellings must be exact canonical real paths) before removing the journal and synchronizes the workspace
again after removal. Post-commit failures return a committed outcome that
requires recovery.

The existing install, add and remove writers check for the journal under
the shared lock before changing package state. The legacy project layout
checks the same journal next to the shared package lock. Any journal entry,
including malformed bytes, blocks mutations; dry-run remains read-only.
The physical add transaction spec covers refusal by each writer, exact
manifest and lock preservation, installed payload preservation and a retry
after the test owner removes its intentionally malformed marker.

Run `simple pkg recover` in the affected workspace to inspect the pending
transaction and restore or complete its view. The command acquires the
same writer lock and invokes the existing recovery owner. It returns
`restored_old_view` when the old lock is durable or `completed_new_view`
when the new lock is durable. If no journal exists it returns
`no_pending_update` and creates no files. Optional `--json` reports the same
status. A malformed journal, conflicting lock digest, unknown view,
unsupported host or failed cleanup returns a nonzero status. The command
does not fetch packages or rewrite lock or manifest bytes. Keep both cache
checkouts and the workspace hierarchy stable for recovery.

Ordinary writers continue to require explicit recovery before mutation.
Automatic recovery would require decoupling the installer from its update
transaction/planner dependencies. The explicit CLI leaves that dependency
relationship unchanged.
The journal protects the link and lock decision across process interruption.
Payload storage durability and stable owner-controlled roots are host
preconditions. Unlocked readers can observe the interval between the two
renames. A generation pointer would be required for atomic observation.

The focused SSpec exercises canonical journal validation and lock digest
decisions. Its Linux fixture recovers both interruption directions using
real local Git clones through the lock-owning recovery and CLI entrypoints,
then exercises unknown lock bytes, malformed journal bytes, an empty
workspace and unexpected arguments. Execution with an admitted Linux runtime
and an end-to-end branch update are pending.
