# A released compiler cannot use the stdlib in a user's own Git project

Status: OPEN for `native-build`; `run` has a source fix. The Stage 2 of
92c632e24ed runs a `std` program from another directory and from a Git project
with `SIMPLE_ASSET_ROOT` set to the rc.82 linux-aarch64 package; rc.82 itself
fails in both. No published package has the fix. Found 2026-12-23.

Project: a Git repository holding only `src/p.spl` (prints a line) and
`src/s.spl` (`use std.common.string_core.{*}`), both committed. Measured with
the unpacked rc.81 Linux x86-64 package through its own `bin/simple`:

| command | result |
|---|---|
| `native-build --source src --entry src/p.spl` | works, 4 s; the program runs |
| `run src/s.spl` | `unresolved import 'std.common.string_core'` |
| `native-build --source src --entry src/s.spl` | same unresolved import |
| `native-build --entry src/p.spl --entry-closure` | `SOURCE_ROOT_MAPPING_MISSING: src/app` |

**Correction:** the first version of this record said a plain native build also
fails (`Runtime source directory not found`). That was a test artifact: the
compiler was run from outside its package. It finds `src/runtime` by walking up
from the executable.

## Causes

- The import resolver looked for `src/lib` only in the project's SCV snapshot.
  It now falls back to the package under `SIMPLE_ASSET_ROOT` when neither the
  project nor its snapshot has a stdlib.
- With a frozen snapshot (the default), `native-build` accepts only sources in it
  (`visibility-manifest-source-binding-invalid`), so a packaged stdlib file is
  refused even when resolved. Admitting the package as a second root changes the
  SCV trust boundary and needs an owner decision.
- `--entry-closure` without `--source` hands off default roots (`src/app`, ...)
  that a user project does not have.
- The SDK assembler shipped `src/lib` and `src/app` but not `src/runtime`, so an
  SDK is expected to fail native links (not measured). Fixed with this record.

## Workaround

Copy the package's `src/lib` (and `src/compiler/00.common`) into the project.

## Done when

With only an installed package and the project above, `run` and `native-build`
succeed for both files. The SDK install qualification should include this case.

## Related limits

- `spm simple install --profile=bootstrap` copies only `bin/`, without `src/lib`.
- Windows packages other than debug have no launcher that sets `SIMPLE_ASSET_ROOT`.
- `use std.spec.*` loads 108 modules; a one-line spec took about 131 s and
  1.3 GB with the rc.81 compiler.
