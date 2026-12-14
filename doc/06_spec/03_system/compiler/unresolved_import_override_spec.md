# Native build rejects missing dotted imports

Run `bin/simple test test/03_system/compiler/unresolved_import_override_spec.spl`
on Unix with an LLVM-capable compiler selected by `SIMPLE_BIN`.
REQ-SSPEC-SYSTEM checks that a missing dotted or bare selective import produces a diagnostic
naming the module, a failing status and no executable when warnings are
suppressed and the unresolved-import override is zero. The compiler library
test separately checks bare and dotted imports with five environment settings.
