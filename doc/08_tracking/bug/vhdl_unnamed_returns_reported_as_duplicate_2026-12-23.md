# Two unnamed hardware returns: "duplicate return label: "

**Status:** FIXED 2026-12-23 (P3). `close_evidence reproducer=test/01_unit/compiler/vhdl/hardware_spawn_lower_spec.spl prevention=test/01_unit/compiler/vhdl/return_label_validation_spec.spl`

`validate_hardware_attr` (`src/plugins/backend_vhdl/vhdl/vhdl_hardware_metadata.spl`) asked for duplicate names first. Two
missing names are equal, so an entity with two unnamed returns was refused with "duplicate return label: " and an empty
name. It was refused rightly; only the reason was wrong. The spec that shows it had not run since its import path was old.

The check for missing names is first now. The rule is that of the language reference
(`doc/07_guide/quick_reference/syntax_quick_reference.md`, "Anonymous tuple returns"):

- Unnamed returns of different types are allowed. Their ports are called `out0`, `out1`, `out2`, as in the VHDL of a
  compiled entity (`vhdl_return_field_name`); `lower_hardware_spawn` fills the names in.
- Two unnamed returns of one type are refused with "anonymous returns require labels".
- Some names present and some missing is refused with the same text; the parser refuses that too.

A first repair compared types and still gave the empty duplicate for different ones, a second refused every unnamed return
(both found in review63). Runs with the seed: `return_label_validation_spec` 7 of 9 before the last change and 9 of 9
now, `hardware_spawn_lower_spec` 51 of 51.

## Still open around it

- A compiled entity with `-> (bool, bool)` is accepted and gets `out0` and `out1`
  (`pure_simple_vhdl_source_of_truth_spec.spl` expects it), although the reference refuses it. The names are clear in VHDL,
  so nothing is wrong in the output; reference and compiler should say the same.
- `build_instance` maps only the first output to a port, and every signal is one bit wide. `lower_hardware_spawn` has no
  caller outside the specs, so nothing uses that today; it must be finished before it is wired.
