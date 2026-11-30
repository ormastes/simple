# Git update resolution and replacement plan

Status: AUTHORED_UNRUN; no command wiring or update transaction is enabled.

`prepare_git_update_inputs` accepts exact prior manifest/lock bytes, explicit
selected aliases and the existing include-dev choice. Frozen/offline modes refuse
before parsing or effects. Schema-2 lock input must match manifest bytes and dev
choice exactly. Every selected manifest source retains its prior lock witness;
unknown, duplicate, excluded-dev, path, registry, tag and pinned-revision update
targets refuse. Explicit targets are required in this first layer; a later CLI
may deliberately expand all eligible branches rather than invent update policy.
Unselected lock entries, including dev entries, remain unchanged and in order.

The caller holds the project view-writer lock and captures/proves old view
ownership BEFORE invoking `resolve_git_update_plan`. Public input structs are
revalidated from their raw snapshots; they do not grant filesystem ownership.
The owner resolves the existing package storage root and creates a private scratch
checkout. It clones/fetches source in that isolated checkout, resolves the exact
origin branch commit, checks out and verifies clean source and bounded package
manifest there. It never calls the mutable branch-cache resolver and never touches
an existing live view, prior lock file or manifest. Git clone/checkout use bounded
60-second/1-MiB capture operations; existing local Git identity/cleanliness
validators retain their current provider semantics and qualification requirements.

The candidate uses the existing commit-key cache identity/storage receipt. The
private verified checkout is published by the existing atomic no-replace owner.
A preexisting or concurrent-winning cache is only inspected for exact origin,
HEAD and cleanliness, never fetched, reset, checked out or overwritten. This gives
synchronous producer isolation without a shared mutable branch checkout. Storage
root/ancestors must remain package-owned and stable throughout, as required by
the existing cache/publication owners. This layer does not introduce async work,
cross-process leases, hostile-parent protection or a new storage root convention.

The result carries exact old snapshots, each prior lock entry plus verified
candidate/cache receipts, complete merged entries and proposed lock bytes. Only
selected commits/versions change; original input_source and untouched entries are
preserved. An empty scratch root is removed; losing/nonempty stages remain private
diagnostic paths, never recursively deleted. A failed operation may leave verified
commit-cache objects/private scratch evidence, but cannot mutate the old lock or
view. A transaction owner must pin candidate lifetime before GC and manage retained
stages safely. No lifetime guarantee against the existing cache's external mutation
or eviction is claimed by this plan alone.

First transaction requirement remains: stage replacements under the old lock's
ownership witness; rollback BOTH the Windows owned installed checkout and lock
on replacement or lock-write failure. Windows needs an explicit clean old-checkout
backup and staged replacement, because the current create_git_package_view rejects
a changed existing checkout. POSIX must retain the prior verified symlink and must
not repoint a mutable live cache before commit. Before publication recheck exact
manifest/lock bytes and witnesses; journal every swap and recovery phase under the
writer lock. Existing multi-path operations do not provide instantaneous global
old-or-new view+lock visibility; that requires a shared generation pointer/read
authority. This owner does not claim that guarantee or reinstate snpm update.

Tests: pure focused spec covers complete snapshot/dev preservation and early
frozen/offline/unknown/path/duplicate/input mismatch refusal. Runtime qualification
must additionally use real local Git C1->C2 branches, a legacy branch-cache symlink,
an unrelated pinned dependency plus dev input, cold/warm commit caches, a concurrent
no-replace winner, corrupt/foreign cached candidate, clone failure and actual
Windows/POSIX publication. Assert old view payload and raw lock bytes unchanged
through preparation, exact candidate commit/payload and unchanged unrelated lock
entries. Transaction crash/rollback/lock-failure cases belong to the later owner.
