# Prescan ownership with the compiler symbol table

Run `bin/simple test test/03_system/compiler/prescan_symbolkind_hir_native_spec.spl`
on a POSIX host with the self-hosted LLVM backend. This system test builds
`test/fixtures/compiler/prescan_symbolkind_hir_native.spl` with the compiler's
HIR implementation. A single worker keeps symbol lookup and code generation
in the same build without requiring the optional worker pool.

The fixture defines five symbols, reads them back by raw ID, and looks up
one invalid ID. It unwraps each present symbol before matching the bare
`Class | Struct` alternatives on the imported kind field. Expect the first
two lines to be `class-layout` and `struct-layout`, followed by four lines
of `none` for function, field, enum and missing ID. Stderr must be empty and
the binary must exit successfully.

The smaller imported-enum fixture in
[the field-subject matrix](or_variant_subject_field_type_system_spec.md)
also tests conflicting unit names with different ordinals.
