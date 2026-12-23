# Two unnamed hardware returns of one type: "duplicate return label: "

**Status:** FIXED 2026-12-23 (P3). `close_evidence reproducer=test/01_unit/compiler/vhdl/hardware_spawn_lower_spec.spl prevention=test/01_unit/compiler/vhdl/return_label_validation_spec.spl`

`validate_hardware_attr` (`src/plugins/backend_vhdl/vhdl/vhdl_hardware_metadata.spl`) asked for duplicate names first. Two
missing names are equal, so an entity with two unnamed returns of one type was refused with "duplicate return label: "
and an empty name, not with "same-type anonymous returns require labels". It was refused in both cases; only the reason
was wrong. The spec that shows it had not run since its import path was old.

The check for missing names is now first. It also looks at the third return, which it had left out. Two unnamed returns of
different types are still refused as a duplicate with an empty name: the lowering would write ports without a name.

Runs with the seed, before and after: `hardware_spawn_lower_spec` 50 of 51 and 51 of 51,
`return_label_validation_spec` 2 of 4 and 4 of 4.
