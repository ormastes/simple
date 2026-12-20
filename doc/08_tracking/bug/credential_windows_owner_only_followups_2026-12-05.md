# Credential owner-only on Windows: two follow-ups (2026-12-05)

Status: fixed (verified 2026-12-18). Owner decision 2026-12-05: Windows secret files are owner-only
through a real protected DACL (SOSIX `secret_file_v1` / `windows/owner_only_acl_v1`),
not POSIX mode bits. Files and the seed `rt_file_atomic_write_mode` path now do
this; two gaps remain.

## 1. Key directory is not owner-only on Windows -- FIXED 2026-12-06

Fixed: `credential_key_generate` now also applies `secret_file_restrict_v1` to the
key directory on Windows (fails closed). Pinned by `secret_file_v1_spec`
("the owner-only DACL also locks a directory"), 6/6 on Windows.

`src/lib/nogc_sync_mut/terminal/credential/store.spl` (`credential_key_generate`)
calls `rt_package_chmod(dir_path, KEY_DIR_MODE)`. On Windows that does not
restrict the directory DACL, so other local users may list the directory (the
key file itself is owner-only). Fix: apply `secret_file_restrict_v1` (or a
directory variant with container-inherit ACE flags) to the key dir on Windows.

## 2. "atomic write itself fails" example cannot fail on Windows -- FIXED 2026-12-06

Fixed: on Windows the example now makes the directory read-only with a protected
owner DACL (`owner_only_acl_apply_mask_v1(dir, OWNER_ONLY_READ_EXECUTE,
OWNER_ONLY_INHERIT_ALL)`, the twin of chmod 0500) and restores full owner access
afterwards. Oracle unchanged. credential_upgrade_persist_spec 13/13 on Windows.

`test/01_unit/lib/terminal/credential_upgrade_persist_spec.spl`, P3
"leaves the ORIGINAL byte-intact when the atomic write itself fails": the
example makes the directory non-writable with `rt_package_chmod(dir, ...)`.
Windows ignores that, so the temp create succeeds and the upgrade returns 1
instead of the expected -1. Oracle is correct and unchanged; the fixture needs a
Windows-real way to deny file creation in the directory (e.g. a deny-write DACL
via SOSIX). Verdict on Windows: 12/13, this example only.

## Verification (2026-12-18, Windows host, interpreter mode)

- `test/01_unit/lib/nogc_sync_mut/sosix/secret_file_v1_spec.spl`: 7 passed, 0 failed (`exit 0`)
- `test/01_unit/lib/terminal/credential_upgrade_persist_spec.spl`: 13 passed, 0 failed (`exit 0`)
