# Seed and pure-Simple driver disagree on dotted-directory fallback per leaf

- **Id:** seed_driver_dotted_dir_fallback_disagree_2026-12-16
- **Severity:** P3
- **Status:** FIXED (closed 2026-12-18, verified at `06889aa5d0dc2d118c6043c4bbb4b336c4d0fca0` on `TIP_SEED_SIMPLE`)
- **Found while:** `native_module_name_collision_app_package_registry_auth_2026-12-16.md`

## Symptom

When both `src/app/package/` (nested directory) and `src/app/package.registry/`
(dotted directory) exist, and a leaf exists only in the dotted one:

| import | pure-Simple driver (`_driver_resolve_entry_import`) | Rust seed |
|---|---|---|
| `app.package.registry.auth` (both trees) | nested `package/registry/auth.spl` | nested |
| `app.package.registry.verify` (dotted only) | dotted `package.registry/verify.spl` (via the rewrite table in `driver_entry_closure_core.spl`) | **E1034** "module path segment `app` not found" |

Measured 2026-12-16 at `e3f386e71a5` with the seed `bin/simple` and the
worktree `src/compiler`. The seed walks into `src/app/package/` and never
retries the dotted directory once a nested segment directory exists.
`interpreter_module/path_resolution.rs` strategy 5 is only reached when the
per-segment walk fails earlier.

## Current exposure

None in the tree after the duplicated `package/registry/` was deleted:
the seed now resolves `app.package.registry.verify` (`verify_checksum`
runs). The disagreement remains for any future dotted-directory and nested-directory pair.

## Fix direction

Either make both resolvers report an ambiguous import as an error, or make
the seed fall back to the dotted directory per leaf as the driver does. A
gate that rejects a nested twin of any dotted directory would prevent the
input instead.
