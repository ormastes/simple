# Local signed registry publication

The Linux filesystem writer applies the [signed publication plan](registry_snapshot_publication_v1.md).
It requires an operator-owned publication root and a separate private state
root. Each root needs a retained parent below `/`. Both roots and their
ancestors must stay under the operator's control throughout the operation.
Writers targeting the same publication root share
the pre-owned `.publication.lock` leaf. Serving infrastructure exposes only
the planned metadata resources and applies the media types from the plan.

The private approval binds the exact roots and their nonempty, distinct retained identities,
the current durable head, both public role keys, the signed snapshot and
the planned immutable object set. The writer compares the approval bytes
with the protected content-addressed record before and under the lock.
It checks the signed expiry and approval window again before activation.

Each immutable destination uses create-once publication, retained readback
and directory synchronization. Its existing contents must match exactly.
The writer stages a private immutable head receipt keyed by the snapshot
digest. It then makes one atomic update to `snapshot.sdn`. That pointer
alone selects the current head receipt, so an interrupted precommit can
leave immutable objects without advancing public state. An exact replay
checks the immutable objects and leaves the pointer untouched. An error
after pointer publication reports that committed state needs recovery.

Linux directory and file owner checks provide the retained readback
boundary. Lock acquisition, atomic publication and directory sync still
depend on stable paths and cooperative writers. A host without this
contract receives an unsupported result. Broader deployment needs
retained-owner lock, replace and directory sync capabilities and separate
hosting qualification.

The focused Linux SSpec covers root validation, approval, a held lock,
activation and replacement, stale competing approvals, exact replay,
immutable-object conflicts and retention of earlier snapshots and their
dependencies. The suite still needs an admitted Linux runtime and execution
evidence. Post-commit recovery also needs a Linux test that can force a
pointer readback or directory-sync failure after atomic replacement.
