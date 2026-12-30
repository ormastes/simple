# A private function of another module replaces a name that an import does not find

**Status:** fixed in source for a private function (2026-12-30), verification pending: no self-hosted run yet; two related points below are open.

- Severity: P1. Silent when both functions take the same arguments.
- Reported from rc.89: `use std.spec.{expect, fail}` and `fail("..")` ended with
  "function 'fail' requires argument(s) reason, but 1 were provided", from the
  private `fail(state, reason)` of `windows_command_owner_v2.spl` or
  `windows_stdin_command_owner_v1.spl`.

## What happens

`use m.{fail}` where `m` exists and has no `fail` gives no error by itself. The
name stays unbound, and a call then takes the only function of that name in the
whole build, public or private, whether its module is imported or not. The
undeclared import was recorded, but only looked at when a glob import was involved.

An import that does find its function always wins: seven import forms, both
orders, through a facade and beside a glob, are right on rc.89 and on the tip.

## Repair

`try_register_bootstrap_global_symbol` refuses a private function for a name
that the file imports from another module. The error is now
"unresolved name: fail .. (undeclared import from `m.fail`)". A function that
its module exports is not private here.
Spec: `test/01_unit/compiler/hir/private_name_beside_explicit_import_spec.spl`.

## Open

- **Why rc.89 does not find `fail` in `std.spec`** is not known. `spec.spl` has
  it, `spec/__init__.spl` does not, and the file lookup takes `spec.spl` first.
  No native build was run. With the repair such a build names the import.
- The same replacement by a **public** function is unchanged, and so is a call
  of a private function without `_` that no import names
  (`selective_import_makes_all_functions_callable_2026-12-23`, staged there).

## Census of existing imports (2026-12-30)

A script over 20,698 files (src/compiler, src/lib, src/app, src/os, examples)
followed about 231,000 imported names with the rules of
`find_reexport_source_walk`: plain imports, globs (`m.*` and `m*`),
whole-module imports, `export use`, package `__init__`, one matching sibling.
A name counts when the module does not lead to it, the file uses it, and a
private function of that name exists elsewhere.

- src/compiler and the 2,685 files reached from 19 entry programs: none.
- Elsewhere: about 20 wrong imports, corrected in the commit before this one.
- Two in src/os, which is frozen here: `src/os/apps/registry/registry_server.spl:33`
  and `src/os/tools/pkg/pkg_core.spl:20` import `readdir` from `os.userlib.fs`,
  which has no such function; with this change that is an error. simple-os owns
  them: its pkg_core already uses `list_directory_bounded`, its registry server
  gets the same (work/registry-reindex-directory-listing-20261230).
- Four in frozen office, scv and os files: the module they name passes the name on now.

`image_identity.spl:9` (`elf_read_u32_le`) and `llvm_backend.spl:36`
(`llvm_as_available`) are not affected: their facade imports the owner, and the
walk follows that. The spec covers these shapes.

Limits: the script reads text. It leaves out generated files, 23 examples that
were not checked out and imports of modules it cannot find (498), and it only
approximates how the compiler picks a library folder.
