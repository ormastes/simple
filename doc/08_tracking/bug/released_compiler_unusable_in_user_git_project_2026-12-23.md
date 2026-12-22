# A released compiler cannot use the stdlib or link in a user's own Git project

Status: OPEN. Found 2026-12-23 with a Stage 2 built from `3be70438f1b` and the
unpacked rc.81 Linux x86-64 package as `SIMPLE_ASSET_ROOT`.

Project: a Git repository holding only `src/p.spl` (prints a line) and
`src/s.spl` (`use std.common.string_core.{*}`), both committed.

| command | result |
|---|---|
| `run src/p.spl` | works |
| `run src/s.spl` | `unresolved import 'std.common.string_core'` |
| `native-build --source src --entry src/p.spl` | `Runtime source directory not found: no src/runtime/runtime.c` |
| `native-build --entry src/p.spl --entry-closure` | `SOURCE_ROOT_MAPPING_MISSING: src/app` |
| any of these with `SIMPLE_LIB=<package>/src/lib` | same failure (tried for `run` and `native-build` of `s.spl`) |
| `native-build --source src --source <package>/src/lib` | `SCV-E-ADMISSION: native source root must be inside the checkout` |

Outside Git, `run` resolves the packaged stdlib (fixed with this record), but
`compile` and `native-build` are refused: they require a Git checkout.

## Cause

- `_driver_entry_import_checkout_prefix` roots `src/lib/` in the SCV snapshot of
  the user's repository, and the packaged-stdlib fallback applies only without
  a snapshot. SCV admits no source root outside the repository.
- The core-C runtime sources are looked up below the working directory; the
  package ships them under `src/runtime`.

The SDK launcher (`scripts/release/assemble-sdk-spk.shs`) exports the same
`SIMPLE_ASSET_ROOT` and `SIMPLE_LIB`, so an SDK is expected to fail the same way.
That has not been run.

## Done when

With only an installed package and the project above, `run` and `native-build`
succeed for both files. The SDK install qualification should include this case.

## Related limits

- `spm simple install --profile=bootstrap` copies only `bin/`, without `src/lib`.
- Windows release packages have no launcher that sets `SIMPLE_ASSET_ROOT`.
- A program importing `std.nogc_sync_mut.io.file_ops` was still in HIR (49 of 75
  modules, about 1.1 GB) after 40 s with this Stage 2.
