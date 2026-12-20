# Darwin retained root-relative payload read qualification

## Scope

The production retained-file reader now admits native macOS AOT rooted
package input reads through the existing C root-relative no-follow walker,
using the platform SDK flags and the existing descriptor-stat V1 wire ABI.
The metadata snapshot is authoritative on the borrowed, already-open
descriptor. It records exact size, device/object identity, mode, link count,
mtime and ctime; atime and allocation are not identity fields. Rechecks
never return to the pathname. Windows and Linux retain their existing code.

The Darwin reader rejects interpreter/JIT lanes before opening a descriptor.
This is a narrow readonly rooted provider, not qualification of the separate
path-only create/open, standalone retained-directory/security-owner APIs,
spool writer or complete installer. Those provider surfaces remain subject
to their existing fail-closed host restrictions. No native ABI layout is
guessed and no filesystem shell fallback is introduced.

## Physical acceptance

Select the exact spec on a macOS host with a newly built, admitted native
FullCLI:

```text
simple test test/03_system/app/pkg/feature/fixtures/package_native_macos_retained_read_spec.spl --native-backend=llvm --assert-ran --no-cache --no-db --no-session-daemon --sequential --keep-artifacts
```

It creates private actual binary input under a trusted root, checks bounded
positional and sequential reads, owner identity, exact close semantics and
closed-owner refusal. A second scenario creates real directory and file
symlinks, rejects traversal, a root symlink with trailing slash, invalid
leaf kinds and size overflow, then changes bytes through a separate writer
and requires the retained reader to reject identity and positional access.
Every unexpected acquired owner is closed; absence of the native provider or
fixture creation is a failure, never a synthetic pass. Keep fixture paths
and test receipts for inspection.

The fixture is excluded from ordinary discovery. Run the existing Windows
and Linux retained payload reader tests separately on admitted corresponding
runtimes to check unchanged host behavior. No release support or performance
claim is made; physical Darwin execution is AUTHORED_UNRUN on the current
Windows development host.
