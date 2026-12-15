# native-build: `app.package.registry.*` has two physical owners (dotted + nested tree)

- **Id:** native_module_name_collision_app_package_registry_auth_2026-12-16
- **Severity:** P2
- **Status:** open — owner decision needed (which tree owns the package registry API)
- **Branch:** release/1.0.0 at `0ba59107f31`
- **Repro:** `test/01_unit/compiler/driver/native_module_name_collision_spec.spl` (4/4 green, pins the collision check) and `test/01_unit/compiler/driver/package_registry_single_owner_spec.spl` (2/2 red, `@tag:in-development`, the real-tree owner invariant)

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

## Which file an import binds to today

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

## The API is split per file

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

## Fix (owner decision)

Merge the two trees into one owner and delete the other. Either:
1. **Dotted tree canonical** (matches the 2026-07-24 decision and the
   dotted-directory spec): port the nested-only API and hardened credential
   write into `package.registry/`, choose one `config` index layout and one
   `types` shape, delete `package/registry/`.
2. **Nested tree canonical**: move `verify.spl` and the dotted `signing`/`trust`
   implementation into `package/registry/`, delete `package.registry/`, and
   repoint `dotted_package_dir_resolution_spec` at another dotted directory.

The `config` URL layout must match the registry server
(`src/os/apps/registry/registry_server.spl`) either way.

## Verification

- Red today (seed `bin/simple`, worktree `src/compiler`, 2026-12-16):
  `package_registry_single_owner_spec` 0/2 (auth binds `src/app/package/registry`,
  verify binds `src/app/package.registry`; collision message on the real tree).
  `native_module_name_collision_spec` 4/4 (collision check behaves as intended).
  Existing `driver_source_loading_spec` is 6/10 at the release tip; one of the
  four failures is this bug: `expected src/app/package/registry/signing.spl to
  equal src/app/package.registry/signing.spl`. Green is expected after the
  merge, with no compiler change.
- After the merge, re-run `driver_source_loading_spec` and a native-build with
  `--source src/app` to confirm the collision is gone end to end.

Related, still open: hyphen/underscore directory twins still exist under
`src/app/llm_caret/claude_full/components/agents/` (`new-agent-creation` and
`new_agent_creation`, plus `wizard-steps`; noted in the 2026-07-24 record), which can keep a
whole-`src/app` native-build red for an unrelated reason.
