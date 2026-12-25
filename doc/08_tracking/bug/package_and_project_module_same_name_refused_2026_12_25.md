# A project's and a package's module of the same name cannot be in one build

- **Status:** open, P3
- **Found:** 2026-12-25, `test/01_unit/compiler/driver/package_import_order_spec.spl`

A project has `src/json.spl` and writes `use json.*`. It also uses a module of an
installed package, and that module writes `use json.*` for the package's own
`json`. The two imports mean two files, but later phases look a module up by the
name as it is spelled, so one importer would get the other's file.

`native-build` therefore refuses the program: `PACKAGE_MODULE_NAME_CONFLICT` in
the unfrozen walks, `PRECLOSED_ALIAS_OWNER_CONFLICT` in the frozen alias walk.

Limit: the walks compare the names as the importers spell them. A project that
imports its file as `use .json.*` is not refused by them, and it is not known
which file each importer is then bound to.

**Fix:** give the binding key the origin of the importer (package or project), so
that both files can be in one build.

**Workaround:** rename the project file.
