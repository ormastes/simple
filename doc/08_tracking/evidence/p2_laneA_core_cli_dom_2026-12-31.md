# Plan-2 Lane A Evidence: Pure-Simple Core-Lib / FS / CLI / DOM / Crypto (2026-12-31)

- **Lane:** `p2-laneA` (`work/rel100-p2-laneA-core-cli-dom`, base `origin/release/1.0.0`)
- **Source fix SHA:** `7451ceaf200338eee31f35158b2529c7728f29ef`
- **Environment:** `linux_x86_64`
- **Test binary (`SIMPLE_LIB=src`, `--mode=interpreter`):**
  `/home/yoon/dev/simple/src/compiler_rust/target/bootstrap/simple`
  (`sha256: c41163d8f6864c2dcfb255ee008e59f89ed7e51c43a4c7ac208922883bf521a9`)

## Summary

| Item | Severity | Old Status | New Status | Key Verification |
|---|---|---|---|---|
| `ramfs_mkdir_through_mount_table_creates_nothing_2026-12-31` | P3 | `open` | `closed` | `ramfs_mount_table_mkdir_repro_spec.spl` 2/2 PASS, `ramfs_mount_table_mkdir_prevention_spec.spl` 3/3 PASS, `mount_table_closedir_rmdir_spec.spl` 11/11 PASS, `ramfs_open_smoke_spec.spl` 1/1 PASS, `mount_table_dbfs_dispatch_spec.spl` 8/8 PASS |
| `cli_parse_args_get_command_nil_as_plain_tuple_2026-12-31` | P3 | `open` | `verification_pending` | `cli_parse_args_unknown_command_repro_spec.spl` 2/2 PASS, `cli_parse_args_unknown_command_prevention_spec.spl` 2/2 PASS, `cli_flags_parse_args_spec.spl` 3/3 PASS (all via self-hosted HIR interpreter); awaiting Stage-2 native HIR interpreter proof |
| `dom_text_lost_when_children_change_2026-12-31` | P2 | `open` | `closed` | `dom_child_change_keeps_text_repro_spec.spl` 4/4 PASS, `dom_child_change_keeps_text_prevention_spec.spl` 12/12 PASS, `browser_session_dom_append_and_simple_script_spec.spl` 1/1 PASS |
| TODO `#48` | P3 | `open` | `verification_pending` | PR `#22688` (`2843564c99`) merged; `lambda_param_default_spec.spl` 9/9 PASS; `parser_default_keyword_spec.spl` parse-errors on older prebuilt Rust seed (`c41163d8...`), awaiting Stage-2 native verification |
| TODO `#444` | P1 | `verification_pending` | `verification_pending` | All 7 Curve25519/X448/SSH specs 42/42 PASS on `linux_x86_64` + 3/3 shell audits PASS; `stage4_crypto_docgen_and_coverage` (`stage4-native`, `all_required_routes`) still awaits admitted Stage-4 pure-Simple runner |

## Details

### 1. `ramfs_mkdir_through_mount_table_creates_nothing_2026-12-31` (`closed`)
- **Files:** `src/lib/nogc_async_mut/fs_driver/ramfs.spl`, `src/lib/nogc_async_mut/fs_driver/mount_driver_dispatch.spl`
- **Fix:** Wired `RamFsDriver.mkdir_path`, `stat_path`, `open_path`, `opendir_path`, `readdir_handle`, and `read_handle` to the real inode/fd table implementations, and wired `_driver_closedir_handle` for `DriverInstance.RamFs` to close the allocated directory fd cleanly.
- **Specs:**
  - Reproducer: `test/01_unit/lib/fs_driver/ramfs_mount_table_mkdir_repro_spec.spl` — 2/2 PASS
  - Prevention: `test/01_unit/lib/fs_driver/ramfs_mount_table_mkdir_prevention_spec.spl` — 3/3 PASS
  - Regression: `test/01_unit/lib/fs_driver/mount_table_closedir_rmdir_spec.spl` — 11/11 PASS; `test/02_integration/storage/dbfs/ramfs_open_smoke_spec.spl` — 1/1 PASS; `test/02_integration/storage/dbfs/mount_table_dbfs_dispatch_spec.spl` — 8/8 PASS

### 2. `cli_parse_args_get_command_nil_as_plain_tuple_2026-12-31` (`verification_pending`)
- **Files:** `src/lib/nogc_sync_mut/cli/flags.spl`, `src/lib/nogc_sync_mut/cli/commands.spl`
- **Fix:** Changed `get_command` in both `flags.spl` and `commands.spl` to return `tuple?` (`Some(cmd)` / `None`) and unwrapped with `if val cmd = get_command(parser, arg):` in `parse_args`.
- **Specs:**
  - Reproducer: `test/01_unit/lib/nogc_sync_mut/cli_parse_args_unknown_command_repro_spec.spl` — 2/2 PASS (self-hosted HIR interpreter)
  - Prevention: `test/01_unit/lib/nogc_sync_mut/cli_parse_args_unknown_command_prevention_spec.spl` — 2/2 PASS (self-hosted HIR interpreter, both `flags.spl` and `commands.spl`)
  - Regression: `test/01_unit/lib/nogc_sync_mut/cli_flags_parse_args_spec.spl` — 3/3 PASS
- **Remaining gate:** `crit_stage2_hir_interpreter` (`stage2-native`, `all_required_routes`) for Stage-2 native HIR interpreter confirmation in Stage 3.

### 3. `dom_text_lost_when_children_change_2026-12-31` (`closed`)
- **Files:** `src/lib/gc_async_mut/web/browser_session.spl`, `config/build/carbon_lib_packs.sdn` (`simple_gc_async_mut` `3.104.0` -> `3.105.0`)
- **Fix:**
  - Bound `#text` child nodes in `_bind_dom_node_rec` using shared `__simple_text_proto` and populated `childNodes`, `firstChild`, `lastChild`, `previousSibling`, and `nextSibling` on initial document bind (without waiting for mutation).
  - Updated `__simple_link_tree` to rebuild text nodes across script refreshes while preserving element object identity.
  - Reconciled direct `innerHTML`, `textContent`, and `innerText` property assignments inside `__simple_own_nodes` against per-element snapshots (`__simple_last_ih`, `__simple_last_tc`, `__simple_last_it`), preserving `document.body` mutation suppression and host body value sync.
- **Specs:**
  - Reproducer: `test/01_unit/lib/common/web/dom_child_change_keeps_text_repro_spec.spl` — 4/4 PASS
  - Prevention: `test/01_unit/lib/common/web/dom_child_change_keeps_text_prevention_spec.spl` — 12/12 PASS
  - Regression: `test/01_unit/lib/common/web/browser_session_dom_append_and_simple_script_spec.spl` — 1/1 PASS

### 4. TODO `#48` (`open` -> `verification_pending`)
- PR `#22688` (`2843564c99`) landed lambda default parameter support across `src/compiler/**` and `src/compiler_rust/**`.
- `test/01_unit/compiler/hir/lambda_param_default_spec.spl` — **9/9 PASS** on `linux_x86_64`.
- `test/03_system/feature/usage/parser_default_keyword_spec.spl` — `outcome=ERROR reason=parse-error` on the older prebuilt Rust bootstrap seed (`c41163d8...`), which predates PR `#22688`'s Rust parser edits.
- Advanced `#48` to `verification_pending` with explicit Stage-2 criterion `crit_48_stage2_parser_default`.

### 5. TODO `#444` (kept `verification_pending`)
- Executed all 7 RFC 7748 X25519/X448 & SSH framing specs on `linux_x86_64` (`--mode=interpreter`, **42/42 PASS**):
  - `test/01_unit/lib/crypto/curve25519_rfc7748_spec.spl`: 10/10 PASS
  - `test/01_unit/lib/crypto/curve448_rfc7748_kat_spec.spl`: 7/7 PASS
  - `test/01_unit/lib/crypto/curve448_field_boundaries_spec.spl`: 4/4 PASS
  - `test/01_unit/lib/crypto/curve448_field_sub_spec.spl`: 2/2 PASS
  - `test/01_unit/lib/common/crypto/x25519_rfc7748_kat_spec.spl`: 6/6 PASS
  - `test/01_unit/lib/crypto/curve25519_smalllimb_probe_spec.spl`: 6/6 PASS
  - `test/01_unit/os/apps/sshd/ssh_x25519_shared_secret_rejection_spec.spl`: 7/7 PASS
- Executed all 3 authority/boundary shell audits (3/3 PASS):
  - `scripts/audit/curve25519-dh-sffi-authority.shs`: PASS
  - `scripts/audit/curve25519-smalllimb-sffi-authority.shs`: PASS
  - `scripts/audit/ssh-kex-pure-push-boundary.shs`: PASS
- Kept `verification_pending`: criterion `stage4_crypto_docgen_and_coverage` (`stage4-native`, `all_required_routes`) still requires an admitted Stage-4 pure-Simple runner (`spipe-docgen` + branch coverage) per `doc/08_tracking/todo/algorithm_hardening_qualification_2026-11-03.md`.
