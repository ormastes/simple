# native-build: `app.package.registry.*` has two physical owners (dotted + nested tree)

- **Id:** native_module_name_collision_app_package_registry_auth_2026-12-16
- **Severity:** P2
- **Status:** CLOSED (2026-12-19) — dotted tree kept (Fable ruling), nested twin deleted; Stage-2 `--source src/app` native-build verified
- **Branch:** release/1.0.0 at `0ba59107f31`
- **Repro / guard:** `test/01_unit/compiler/driver/package_registry_single_owner_spec.spl` (0/2 before, 2/2 after) and `test/01_unit/compiler/driver/native_module_name_collision_spec.spl` (4/4, pins the collision check)

## Symptom

With `--source src/app` (or any bulk source root covering it), native-build stops at source loading:

```
native module name collision after path sanitization: 'src/app/package.registry/auth.spl'
and 'src/app/package/registry/auth.spl' both map to 'app.package.registry.auth'; rename one file or directory
```

The same error was recorded as a build-path boundary in
`target6_native_cas_batch_generation_corruption_2026-09-28.md`.

## Root cause: a duplicated source tree, not a symbol-mangling defect

The dotted directory `package.registry/` and the nested `package/registry/`
both derive the logical names `app.package.registry.{auth,config,index,oci,signing,trust,types}`.
That logical name is the import spelling, so every resolver treats the two
files as ONE module. `_driver_module_name_collision`
(`src/compiler/80.driver/driver_entry_closure_core.spl`) is right to refuse it.

History:
- 2026-07-24 `dot_dir_entry_import_fallback_collision_2026-07-24.md` found the
  same pair, kept `package.registry/` as canonical, and deleted `package/registry/`
  as a stale stub.
- 2026-08-27 `e274cd33719` ("merge all share-history worktree branches into main",
  the known stale-snapshot rewind) re-added `src/app/package/registry/`.
- 2026-12-09 `ba665432dbb` (#782-#786) built new API on the resurrected
  nested tree (`save_token_to`, `resolve_credentials_from`, public
  `latest_version`/`clear_cache`, `sha256_hex_digest`, ...).

## Which file an import bound to before the fix

Both resolvers probe `app/package/registry/<leaf>.spl` before the dotted
rewrite, so the effective module set is a per-leaf UNION:

| import | pure-Simple driver (`_driver_resolve_entry_import`) | Rust seed |
|---|---|---|
| `app.package.registry.auth` | `src/app/package/registry/auth.spl` | nested (a call to nested-only `save_token_to` runs and returns false) |
| `app.package.registry.verify` | `src/app/package.registry/verify.spl` | **unresolved** (E1034) |

So the dotted `auth/config/index/oci/signing/trust/types` are shadowed dead
code, and the dotted `verify.spl` imports `signing.{pkg_hex_to_bytes, pkg_hex_digit_value}`,
which the nested `signing.spl` it binds to does not define. The existing
`driver_source_loading_spec` assertion that `app.package.registry.signing`
resolves to the dotted tree is stale for the same reason.

## The API was split per file

| leaf | only in nested `package/registry/` | only in dotted `package.registry/` |
|---|---|---|
| auth | `save_token`, `save_token_to`, `resolve_credentials_from` (+ hardened write: atomic, 0600, no-follow) | `save_credentials`, `parse_token_from_sdn` |
| index | pub `latest_version`, `clear_cache` | `parse_index_entry` |
| oci | `exists_in_registry` | `version_exists` |
| signing | `bytes_to_hex`, `hex_to_bytes`, `sha256_hex_digest`, `verify_sha256_digest` | `sign_package`, `SigningKey*`, `pkg_hex_to_bytes`, `fingerprint_key`, ... |
| trust | — | `parse/serialize/format_trust_store`, `trust_level_*`, ... (420 vs 42 lines) |
| config | `~`-relative paths, `{prefix}/{name}.sdn` index layout | `$HOME` paths, crates-style sparse layout under `/index/` |
| types | `class`, no signature fields | `struct`, `VersionEntry.signature`/`signer_fingerprint`, `PublishResult.checksum` |
| verify | — | whole file |

Consumers: `stream_archive_spec`, `durable_store_spec` need nested-only
symbols; `august_audit_batch2_restorations_spec` and the dotted `verify.spl`
need dotted-only symbols; `dotted_package_dir_resolution_spec` documents
`package.registry` as the dotted-directory example "with no src/app/package/".

## Why a naming fix was rejected

Making the two module names unique (e.g. a path-derived suffix for one side)
removes the error but not the ambiguity: an import still names ONE logical
module, the renamed file becomes unreachable, and its own sibling imports
(`use app.package.registry.types`) bind to the other tree's files. The
mangling (`module_logical_name_from_path`, `00.common/module_path_naming.spl`)
was left untouched, so no module name, symbol, or cache key changes.

## Fix (applied 2026-12-16)

Fable ruled that `src/app/package.registry/` survives. The nested copy's newer
behaviour was merged into it and `src/app/package/registry/` (7 files) was
deleted; `src/app/package/mobile_cli.spl` stays.

- `auth.spl`: nested body (`save_token`, `save_token_to`,
  `resolve_credentials_from`, no-follow regular-file read, atomic 0600 write,
  token validation). `save_credentials` / `parse_token_from_sdn` dropped (no
  callers; `test/01_unit/app/package/index_spec.spl` uses a local copy).
- `index.spl`: dotted fetch/parse kept; nested SemVer `latest_version`
  (stable beats prerelease, `1.10.0` > `1.2.0`) and no-follow `clear_cache`
  replace the last-wins loop and `rm -rf`.
- `signing.spl`: `sha256_hex_digest`, `verify_sha256_digest` added;
  `pkg_hex_*` kept.
- `config.spl`: dotted sparse layout kept (`/index/aa/bb/name.sdn`,
  `/index/_listing.sdn`); paths are `~`-relative as in the nested copy, expanded
  by the new `expand_home_path` (used by auth, index fetch and clear_cache).
- `types.spl`: stays `struct` with `VersionEntry.signature` /
  `signer_fingerprint` (`text?`) and `PublishResult.checksum`; no caller mutates
  a field; a 5-field `VersionEntry(...)` still constructs (`signature` is None).
- `pub` added to every non-underscore top-level declaration in the dotted
  tree.
- Callers: `src/app/search/main.spl` passes `limit`; `stream_archive_spec` uses
  `pkg_hex_to_bytes` and `std.common.crypto.types.bytes_to_hex`;
  `august_audit_batch2_restorations_spec` imports `bytes_to_hex` from the same
  place.
- `scripts/check/use_target_resolves_baseline.txt`: registry rows only
  (-50 census rows that no longer occur, +4 for the two new specs). No enforced
  (MODULE_MISSING / MEMBER_MISSING) row changed.

No compiler change: module names, symbols and cache keys are unchanged.

Security follow-up (Fable review, 2026-12-16):
- `save_token_to` writes with `file_atomic_write_mode(path, body, 0o600)`, so the
  mode is set before the rename (the after-the-fact chmod is gone).
- `expand_home_path` fails closed: "" when HOME is unset or empty and for any
  `~user/...` form. `fetch_index_entry` and `clear_cache` refuse an empty cache
  root. Before this, with HOME unset the path became `/.simple/...`, and
  `~root/...` was written relative to the cwd. The red run of the new spec did
  exactly that: it created `./~root/.simple/credentials.sdn`.
- Credentials are read with one `file_read_regular_no_follow_bounded` call
  (64 KiB cap), not a check followed by a plain read.
- `test/01_unit/app/package/registry_auth_security_spec.spl`: 2/5 against the
  pre-fix auth/config/index, 5/5 after.
- Follow-up filed: `registry_client_status_bools_to_result_2026-12-16.md`.


## Verification (seed `bin/simple`, worktree `src/compiler`, 2026-12-16)

- Before (at `e3f386e71a5`): `package_registry_single_owner_spec` 0/2
  (`expected src/app/package/registry to equal src/app/package.registry`;
  collision message on the real tree); `driver_source_loading_spec` 6/10 with
  `expected src/app/package/registry/signing.spl to equal src/app/package.registry/signing.spl`.
- After: `package_registry_single_owner_spec` 2/2, `native_module_name_collision_spec` 4/4,
  `durable_store_spec` 6/6, `stream_archive_spec` 6/6,
  `august_audit_batch2_restorations_spec` 13/13, `info_1_complete_spec` 2/2,
  `package_cli_spec` 3/3, `search_limit_guard_spec` 1/1,
  `search_limit_numeric_guard_spec` 1/1, `dotted_package_dir_resolution_spec` 2/2,
  `dotted_package_dir_convention_prevention_spec` 3/3,
  `driver_source_loading_spec` 7/10. Its signing case is green. The 3 remaining
  failures were already red before this change and are unrelated (native-entry
  filtering, memory-family lib root).
- `test/03_system/feature/app/publish_spec.spl` 6/10, unrelated and pre-existing:
  `app.publish.main` no longer defines `parse_manifest`, and the spec shells out to
  `$REPO/bin/simple`, which a worktree does not have (exit 127).
- Seed: `use app.package.registry.verify.{verify_checksum}` now resolves and
  runs (was E1034).
- Still needed: a native-build with `--source src/app` (Stage 2 compiler) to
  confirm the source-loading collision is gone end to end.

Filed from this work (not fixed here):
`registry_server_flat_index_matches_no_client_layout_2026-12-16.md`,
`registry_client_status_bools_to_result_2026-12-16.md`,
`seed_driver_dotted_dir_fallback_disagree_2026-12-16.md`,
`llm_caret_new_agent_creation_hyphen_underscore_split_2026-12-16.md`.

## Wave C W3 Verification (2026-12-19)

- Host: `linux_aarch64`, checkout `0900435d3f85`, pinned `SEED_TIP` (`59dced1d2b11`) & `STAGE2_TIP` (`7c97737256b9`) from `c1f6d40415a5`.
- `SEED_TIP test --mode=interpreter`:
  - `test/01_unit/compiler/driver/package_registry_single_owner_spec.spl`: `2 total, 2 passed, 0 failed` (`rc=0`).
  - `test/01_unit/compiler/driver/native_module_name_collision_spec.spl`: `4 total, 4 passed, 0 failed` (`rc=0`).
- `STAGE2_TIP native-build --backend llvm --source src/app --source src/lib --entry-closure`:
  - Built cleanly with zero module-name collisions across `src/app` (`rc=0`), and ran `app.package.registry.types.VersionEntry` probe (`B1_OK ver=1.0.0 oci=ghcr.io/simple/pkg:1.0.0`, `rc=0`).
  - Parse-closure over `src/app/yank/main.spl` (`--source src/app`) also passed source loading/SCV (`selected=152`, 0 collisions).
- **Status:** `CLOSED (2026-12-19)`.
