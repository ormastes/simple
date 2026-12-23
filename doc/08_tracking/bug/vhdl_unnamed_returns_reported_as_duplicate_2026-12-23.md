# Two unnamed hardware returns: "duplicate return label: "

**Status:** FIXED 2026-12-23 (P3). `close_evidence reproducer=test/01_unit/compiler/vhdl/hardware_spawn_lower_spec.spl prevention=test/01_unit/compiler/vhdl/return_label_validation_spec.spl`

`validate_hardware_attr` (`src/plugins/backend_vhdl/vhdl/vhdl_hardware_metadata.spl`) asked for duplicate names first. Two
missing names are equal, so an entity with two unnamed returns was refused with "duplicate return label: " and an empty
name. It was refused rightly; only the reason was wrong. The spec that shows it had not run since its import path was old.

The check for missing names is now first, for every return and whatever the types are: every return is a port, and a port
needs a name. The message is "anonymous returns require labels". A single missing name among named returns was accepted
before and would have become a port without a name; it is refused now. `vhdl_validation.spl` asks the same of a tuple.

A first repair compared only returns of one type, so two unnamed returns of different types still gave the empty duplicate
(review63). `return_label_validation_spec` has cases for two and three different types and for one missing name.

Runs with the seed: `hardware_spawn_lower_spec` 50 of 51 before and 51 of 51 now; `return_label_validation_spec` 6 of 6.
