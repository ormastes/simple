# Missing selective imports in sibling files

Run `bin/simple test test/02_integration/compiler/required_bare_import_spec.spl`.

REQ-SSPEC-INTEGRATION discovers a bare selective import and resolves it
against the checkout. With the same missing module in two sibling files,
only the top-level declaration requires a diagnostic naming both the
module and the importing file. The native-build system test separately
checks the compiler exit status and absence of an executable.
