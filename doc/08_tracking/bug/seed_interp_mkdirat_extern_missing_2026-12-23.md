# Rust seed interpreter: `unknown extern function: mkdirat`

- **Date:** 2026-12-23
- **Status:** OPEN
- **Severity:** P2
- **Component:** Rust seed, `src/compiler_rust/compiler/src/interpreter_extern/posix_abi.rs`

`src/lib/nogc_sync_mut/io/host_identity_store_abi_v1.spl` and
`linux_protected_storage_abi_v1.spl` declare the libc function `mkdirat`. The
seed interpreter serves only the names in `COMMON_NAMES` and `LINUX_NAMES`, and
`mkdirat` is in neither. Native builds link it and work.

## Reproduce

    bin/simple test test/01_unit/app/pkg/registry_local_publication_spec.spl

6 of 7 scenarios stop with `unknown extern function: mkdirat` (linux-aarch64,
Rust seed). So the lock leaf check in
`src/app/pkg/registry_local_publication.spl` has only the small native fixture
`test/fixtures/result_chain/lock_leaf_native_main.spl` as evidence.

## Fix

Add `mkdirat` to `LINUX_NAMES` with a real implementation that keeps errno, as
`openat` has. `fchmod`, `linkat` and `unlinkat` are declared in the same file and
are also not in the two lists, so the spec may stop at one of them next.

## Resolution (2026-12-23, source fix pending rebuilt seed deployment)

Added all 6 Linux libc externs declared by `host_identity_store_abi_v1.spl` and
`linux_protected_storage_abi_v1.spl` (`mkdirat`, `fchmod`, `linkat`, `renameat`,
`unlinkat`, `flock`) to `LINUX_NAMES`, arity checks, and `dispatch()` in
`src/compiler_rust/compiler/src/interpreter_extern/posix_abi.rs` with errno
capture, pinned them in `extern_drift_tests.rs`, and added unit tests covering
success, errno (`EEXIST`, `EBADF`, `ENOENT`), and arity checks. Status remains
`open` until a rebuilt seed binary is deployed and
`test/01_unit/app/pkg/registry_local_publication_spec.spl` is re-run.
