# Ordered unresolved symbol names

Run `bin/simple test test/01_unit/compiler/linker/unresolved_names_spec.spl --mode=interpreter`.
A new linker starts with an empty list. After a pending name is appended,
scanning with no additional readers must preserve that name in order.
