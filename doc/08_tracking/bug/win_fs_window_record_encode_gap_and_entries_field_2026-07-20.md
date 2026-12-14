# `lib.common.win_fs.window_record`: missing `window_record_encode` + internal `WindowRecord.entries` field mismatch

**Status:** CLOSED — projected from `bug_db.sdn` status `closed` on 2026-12-11; this record had no Status line.
## Resolved 2026-11-25 — both findings fixed in tree (see verification note at end)

Reviewed in the 2026-09-16 bug-ledger normalization pass; no resolution
evidence found in the body. This is bookkeeping, not verification.

**Date:** 2026-07-20
**Component:** `src/lib/common/win_fs/window_record.spl`,
`src/lib/common/win_fs/fs_encoder.spl`,
`src/app/simple_process_manager/winfs_shim_host.spl`
**Severity:** Medium — blocks the window-registration RPC contract test and
one publish-path test in `simple_process_manager`
**Found by:** whole-suite triage campaign, `test/02_integration/app/simple_process_manager/`

## Finding 1: `window_record_encode` imported but not defined

`test/02_integration/app/simple_process_manager/spm_service_spec.spl` line
20 imports:

```simple
use lib.common.win_fs.window_record.{WindowRecord, WindowState, Rect, BufferRef, window_record_encode}
```

and calls `window_record_encode(rec)` (lines 79, 81) to build/verify an RPC
body for the "AC-3: window_register RPC uses the shared record body
contract" example. Actual: `error: semantic: function
`window_record_encode` not found`. Confirmed by reading
`src/lib/common/win_fs/window_record.spl` directly — `WindowRecord` (fields:
`wid`, `generation`, `app`, `title`, `state`, `geometry`, `buffer_ref`,
`acl_id_path`) and its `static fn new(...)` constructor exist, but no
`window_record_encode` free function is defined anywhere in that file (nor
elsewhere under `src/lib/common/win_fs/`). This is a genuine missing
symbol, not an evaluator-resolution quirk — the function does not exist in
source.

## Finding 2: `WindowRecord` has no `entries` field, but encoder code reads `tree.entries`

`test/02_integration/app/simple_process_manager/winfs_shim_host_spec.spl`'s
"AC-4: publish writes /<app>/<wid>/title under runtime dir" example fails
with `error: semantic: class `WindowRecord` has no field named entries`.
`WindowRecord` genuinely has no `entries` field (see field list above). The
`.entries` accesses that would trigger this live in
`src/lib/common/win_fs/fs_encoder.spl` (lines 35, 80, 81, 89, 90) and
`src/app/simple_process_manager/winfs_shim_host.spl` (lines 58, 60), all
operating on a value named `tree` — consistent with an `FsTree`/entry-list
type, not `WindowRecord`, being the intended receiver. The failure suggests
a `WindowRecord` value is being passed where an `FsTree`-shaped value
(something with an `entries: [FsEntry]` field) is expected, somewhere in
the `winfs_shim_host.spl` publish path.

## Affected specs

- `test/02_integration/app/simple_process_manager/spm_service_spec.spl` —
  1 example (Finding 1); this file also has 2 unrelated failures from the
  already-documented `unknown static method` landmine
  (`AuthorityToken.public_none`, see
  `generic_class_static_method_unresolved_under_test_2026-07-20.md` —
  referenced here, not re-filed)
- `test/02_integration/app/simple_process_manager/winfs_shim_host_spec.spl`
  — 1 of 3 examples (Finding 2)

## Root-cause hypothesis

Both findings point at the same area (`win_fs` window/publish encoding)
having drifted: either `window_record_encode` was planned but never
implemented, or was renamed/moved and the `use` import wasn't updated: and
the publish path in `winfs_shim_host.spl` appears to conflate a
`WindowRecord` with an `FsTree`-like `entries`-bearing type at some call
site. Not root-caused to the exact call site or fixed here (source-reading
triage only, no Rust seed changes attempted).

## Note

Both spec files left unmodified — the imports and field accesses reflect
what the contract is supposed to be; fixing this means implementing/wiring
`window_record_encode` and correcting the `winfs_shim_host.spl` publish
path, not editing the tests.


## Verification 2026-11-25 (release/1.0.0) — both findings fixed, closing

Code inspection on the current tree:

- **Finding 1 (missing `window_record_encode`):** FIXED.
  `src/lib/common/win_fs/window_record.spl:84` now defines
  `fn window_record_encode(rec: WindowRecord) -> [u8]` (its own comment cites
  this bug doc), and the SPM client imports and calls it
  (`src/app/simple_process_manager/wm_spm_client.spl:21,160`).
- **Finding 2 (`WindowRecord.entries` mismatch):** FIXED. The publish path no
  longer conflates the types: `WinFsShimHost.publish_record(rec: WindowRecord)`
  converts through `encode_record(rec)` (`fs_encoder.spl:65`, returns
  `FsTree`), and `_write_tree(tree: FsTree)` is the only place `.entries` is
  read (`winfs_shim_host.spl:55-67`) — on an `FsTree`, which genuinely has
  `entries: [FsEntry]` (`fs_encoder.spl:29-33`).

Execution evidence not obtainable on this host: the pinned `bin/simple.exe`
seed rejects `@representation_boundary` repo-wide at this HEAD (fails in
`src/app/test_runner_new/test_runner_client.spl:9` before any spec loads), so
`spm_service_spec.spl` / `winfs_shim_host_spec.spl` could not be re-run; the
closure rests on the source-level evidence above. No code change in this
pass; ledger status only.
