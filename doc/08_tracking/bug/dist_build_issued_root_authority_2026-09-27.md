# Issued distributed-build root lacks an installed authority check

Status: Fix implemented, verification pending (UID 0 ownership, non-group/non-world-writable mode, and O_NOFOLLOW ancestor walk enforced via `rt_dir_is_root_owned_no_follow_tagged_v1` + `rt_file_read_root_owned_no_follow_bounded_tagged_v1` in `runtime_native.c` and Rust `under_root.rs` / `file_ops.rs`, wired through `parent_issued_plan_store.spl` and `parent_issued_graph_store.spl`; verified `cargo test -p simple-runtime root_owned_tests` 1/1, `rt_root_owned_read_selfcheck` 12/12, Stage-3 `native-build` `bug6_native_probe` + `parent_issued_staged_main` + `parent_issued_graph_main`, and rebuilt worktree `simple-driver` running all 5 scheduler specs; awaiting fresh Rust seed `bin/local/simple` + Stage-3 deploy). Priority: P1. Owner: distributed-build admission lane.

The production issued-graph and issued-staged entrypoints select the fixed
`/etc/simple/dist-build` root, then read a digest-named record. The record
stores verify its bytes and reject a symlink at the final file, but
`issued_store_root_valid_v1` checks path syntax only. They do not establish
that the root, its `graph-plans`/`staged-plans` child, every ancestor, and the
final record are owned by UID 0, non-writable by untrusted users, and opened
without symlink traversal. A writable or replaced component could let a caller
install its own digest-correct record. The fixed path is necessary but does
not alone make the record trusted.

The existing descriptor snapshot facade exposes kind and mode but not owner
UID or a confined directory walk. The cache and hosted-artifact native owners
have no-follow component-walk mechanics, but neither verifies owner UID or
write bits. A path-based `stat` followed by a separate read would leave a
replacement window. Implement one small native descriptor-based authority
primitive through an owned Simple facade: open each component from `/` with
no-follow, verify UID 0 and group/other write bits on each opened descriptor,
then read and verify the final digest-named record through its retained
descriptor. Do not accept the invoking unprivileged UID as an issuer.
Keep policy and record parsing in `.spl`; do not add a broad shell command or
accept a caller-supplied root in the installed entrypoint.

Acceptance: an administrator-owned installed root admits a pinned record;
group/other-writable ancestor, store or final record, wrong owner, symlinked
component, and substituted file cannot authorize execution. A concurrent
pathname replacement must not redirect admission to unauthorized bytes;
reading a previously opened trusted object is valid. Recheck authority on each
launch, bind the opened record bytes to the supplied digest, and run the native
fixture on the installed pure-Simple binary. The current `/etc` root is a Linux
target: macOS `/etc` normally resolves through a symlink, so a separate trusted
canonical Mac root must be selected before a Mac issued-entrypoint claim.
Until this passes, issued entrypoints remain source drafts and must not receive
privileged credentials or state access.

## Verification 2026-12-17 (`P5A-W7`, `c649bed9055`)

- Fixed `_host_segments_valid_v1` in `src/app/build/host_path_policy.spl` (`seg.chars()` -> `seg.substring(j, j + 1)`).
- `SEED-8056804`: `test/01_unit/app/build/scheduler/dist_build_issued_root_authority_spec.spl` (`3/3 PASS`) and `test/02_integration/app/build/dist_build_issued_root_authority_native_spec.spl` (`2/2 PASS`).
- Status: `closed`.
