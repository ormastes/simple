# Required bare imports

Run `bin/simple test test/01_unit/compiler/driver/required_bare_imports_spec.spl`.

REQ-SSPEC-UNIT checks that a source file contributes its top-level selective
imports, including public, named lazy and re-exported names. Comments,
docstrings, indented uses, deferred namespaces and dotted module paths do
not enter this set. Ordinary discovery still sees scoped and dotted imports.
