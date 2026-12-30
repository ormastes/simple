# A released compiler cannot use the stdlib in a user's own Git project

Status: OPEN. `run` has a source fix: the Stage 2 of 92c632e24ed runs a `std`
program from another directory and from a Git project with `SIMPLE_ASSET_ROOT`
set to the rc.82 linux-aarch64 package; rc.82 itself fails in both.
`native-build` (#20539, and #20560 for the default closure route) is verified on an
installed package (2026-12-25): with a compiler built
from the local commit 58302380f35, which carries both fixes,
`test-installed-package.shs` builds and runs a library program in a
Git project (unpublished linux-x86_64 test package), so that test no longer accepts
a failure here. No published package has either fix yet; this record stays open until
one does. Found 2026-12-23.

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

**Windows (2026-12-25):** the rc.84 Windows compiler fails `native-build` of a program that
imports `std` with `visibility-manifest-source-binding-invalid`. rc.84 has neither fix. No
Windows compiler with #20539 and #20560 has been tested yet, so Windows is not verified.

## Causes

- The import resolver looked for `src/lib` only in the project's SCV snapshot.
  It now falls back to the package under `SIMPLE_ASSET_ROOT` when neither the
  project nor its snapshot has a stdlib.
- With a frozen snapshot (the default), `native-build` accepts only sources in it
  (`visibility-manifest-source-binding-invalid`), so a packaged stdlib file is
  refused even when resolved. The owner approved using the packaged stdlib with
  its checksums recorded in the build record (2026-12-23); see below.
- `--entry-closure` without `--source` hands off default roots (`src/app`, ...)
  that a user project does not have.
- The SDK assembler shipped `src/lib` and `src/app` but not `src/runtime`, so an
  SDK is expected to fail native links (not measured). Fixed with this record.

## `native-build` fix

The package is a second source authority with the same checks, not an exemption
(`src/compiler/80.driver/driver_build/package_stdlib_authority_v1.spl`):

- Every package ships `STDLIB_INVENTORY`: sha256 and size of every `.spl` and
  `simple.sdn` below `src/lib` and `src/compiler/00.common`, and of
  `src/compiler/__init__.spl` if it is shipped. Its own sha256 is the package identity.
- Only listed files are admitted, with content and `__init__.spl` policy checks.
  Symlinks, `..`, `src/app` and the rest of `src/compiler` are refused. Each directory below the package root must be a real one, which
  also refuses Windows junctions; that part has not run on Windows.
- An installed package is not frozen, so the `__init__.spl` policies of every
  used module are compared with the inventory on disk: an edited, removed or
  linked one is refused, and so is one the inventory does not list. The closure
  walk, the driver load and a warm-receipt hit all do this.
- "Has its own stdlib" means `src/lib/common/string_core.spl` exists, because
  `src/lib` is an ordinary directory name in user projects. A project with an
  unrelated `src/lib` uses its own modules first and the package for the rest;
  package modules resolve each other inside the package. Explicit source roots
  come first for every importer, though: with `--source src/lib` a project's
  `std.X` replaces the package's, for package modules too. A partial copy of the stdlib
  without that file therefore builds as a mix, with the package recorded.
- The coordinator pins package root and digest in the closure request (wire v3);
  workers verify the pin and never choose a package from the environment. A
  build without a package writes the same request bytes as before.
- A driver load refuses (`package-stdlib-request-not-opened`) when
  `SIMPLE_PARSE_CLOSURE_REQUEST` is set but this process neither opened nor
  wrote a request, whether or not the sources use the package.
- Cross-job unit resume records and the MIR shard run key bind the package digest as well.
- The digest is part of the source identities in the closure receipt, of the
  unit action keys and of the warm-receipt key. The warm receipt lists the
  inventory file with its sha256.
- An SDK without the inventory is still refused, now with the reason.

Builds without a published request (`compile --source`, positional builds with
`SIMPLE_TLDR_IMPORTS=1`) verify the same files and refuse a package without an
inventory. As for project sources, that route has no visibility evidence, so the
frozen visibility rules are not applied there. `compile` without `--source`
resolves imports in the driver, like `run`, and does not verify the package.

Imports of a packaged module are looked up only below `<root>/src/`, the tree
the inventory covers. Files elsewhere under the package root (`examples/`, or a
project below a root such as `$HOME`) are user sources: only the user's own
command line or imports reach them.

Such an import is answered by the package even when the project has a file of
that name (`src/json.spl` for a packaged `use json.*`). Only a declared
composition overlay (`--source <..>/compositions/<overlay>`) replaces a module
for packaged importers, and the hidden MC/DC probe import counts as packaged.
Modules are still bound by name, so a project that imports its own `json` while a
packaged module imports `json` is refused (`PACKAGE_MODULE_NAME_CONFLICT`).

The inventory detects corruption, partial upgrades and stray edits. It does not
prove authenticity: whoever can write to the package can also rewrite the
inventory. That rests on the `.spk` checksum verified at install.

Limit: 17 stdlib modules import `compiler.*` themselves. The 10 that need only
`compiler.common` work (`std.spec`, the diagnostics formatters, the structural
parse providers, the RISC-V ISA database). These 7 need layers that are not
admitted, so a native build that reaches one is refused:
- `compiler.mdsoc`: `security/aspects/{deny,auth,audit,validation}_advice`
- `compiler.backend`: `script_cache/packed_lib_builder`
- `compiler.loader`: `gc_async_mut/processing/processing_sdn_selection`
- `compiler.mir_opt`: `compiler/mir_opt/optimizer_manifest`

Three more reach such layers through `export use`: `compiler/mir_opt/__init__`,
`compiler/mir_opt/optimization_passes`, `gc_async_mut/gpu/browser_simple_parser_host`.

## Workaround

Copy the package's `src/lib` and `src/compiler/00.common` into the project.

## Done when

With only an installed package and the project above, `run` and `native-build`
succeed for both files. The SDK install qualification should include this case.

## Related limits

- `spm simple install --profile=bootstrap` copies only `bin/`, without `src/lib`.
- Windows packages other than debug have no launcher that sets `SIMPLE_ASSET_ROOT`.
- `use std.spec.*` loads 108 modules; a one-line spec took about 131 s and
  1.3 GB with the rc.81 compiler.
