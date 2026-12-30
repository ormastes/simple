# Self-hosted interpreter has no descriptor write arms: FileTextSession and FileHandle writes fail (2026-12-22)

- **ID:** `selfhosted_interpreter_descriptor_write_unbound_2026-12-22`
- **Severity:** P1 (no descriptor file write works in a script run by a self-hosted binary)
- **Status:** verification_pending (fixed in source; needs a self-hosted binary built with the fix)
- **Layer:** `src/compiler/70.backend/backend/interpreter_run_abi.spl`
- **Found by:** the write-path audit for `selfhosted_interpreter_rt_io_file_seek_unbound_2026-12-09` (closed; that fix bound the read path only)

## Symptom

Stage 2 binary built 2026-12-22 11:14 (sha256 `77ef6faed7fd5554...`, linux aarch64).
`read_file_text_result` and `file_write` work; `FileTextSession.write_file` stops with:

```
unbound extern function: rt_array_bytes_basis_len (no runtime binding)
```

## Cause

`FileTextSession` / `FileHandle` / `File` writes call `io_file_write` / `io_file_write_all`
in `src/lib/nogc_sync_mut/sffi/descriptor_write.spl`. None of the externs it
declares had an interpreter arm: `rt_array_bytes_basis_len`, `rt_array_bytes_basis_ptr`,
`rt_alloc`, `rt_array_bytes_copy_checked`, `rt_io_file_write`, `rt_io_file_write_all`,
`rt_free`. `FileHandle.flush` (`rt_io_file_flush`) was unbound too.

## Fix

`interpreter_descriptor_write_abi` binds the chain for the owner module
`lib.nogc_sync_mut.sffi.descriptor_write` only. An interpreted array has no packed
backing, so `rt_array_bytes_basis_len` answers -1 (as the seed does for a generic
array) and the write goes through a scratch buffer, an opaque handle that is never
reused. `rt_alloc` / `rt_free` stay unbound for every other owner, because those
callers hand the address to native code. `rt_array_bytes_basis_ptr` stays unbound:
it is reached only after a non-negative basis. `rt_io_file_flush` is bound for all owners.

## Evidence (P1-seed)

`test/01_unit/compiler/backend/interpreter_descriptor_write_abi_spec.spl`, whose first
case interprets the real `descriptor_write.spl` source: 0/2 before, 2/2 after.

## Verify

With a Stage 2 or later binary built from a tree that has this fix:

```
<self-hosted simple> test/04_smoke/selfhosted_interp_file_write_probe.spl
```

It must print `READ [hello world]` and `FILE-WRITE-SELFCHECK PASS`.

## Still unbound (not on the read/write path)

`rt_io_file_meta_size`, `rt_io_file_meta_flags`, `rt_io_file_meta_modified`,
`rt_io_file_meta_created`, `rt_io_file_set_permissions`, `rt_io_file_exists`,
`rt_io_file_delete`: `FileHandle.metadata` / `set_permissions` and
`File.exists` / `File.delete` in `src/lib/nogc_sync_mut/io/file.spl`.
