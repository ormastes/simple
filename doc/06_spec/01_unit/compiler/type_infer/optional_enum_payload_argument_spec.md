# Optional enum payload arguments

Run `bin/simple test test/01_unit/compiler/type_infer/optional_enum_payload_argument_spec.spl`.

Lower an enum with two optional Item fields and check the module under Advisory.
Only the unguarded call in probe must produce E-OPTION-ARG. An early return
on absence must narrow the first field, and the second field must remain
valid for an optional parameter. Expect zero lowering errors and no warnings.
