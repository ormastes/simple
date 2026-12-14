# Reference field diagnostics for TODO 1457

The Linux x86-64 compiler-library interpreter ran 16 distinct examples from
`test/01_unit/compiler/lint/fn_self_mutation_spec.spl` in focused groups.
The receipt identifies the final spec by SHA-256. Three new controls passed
on the first run. After correcting the last control to use the diagnostic's
`line_num` field, that control and the 12 existing examples passed.

- A direct field declared with a local class type accepts set, add, update,
  merge, put and take. Assigning the field itself still warns.
- Value, unknown, indexed, nested, generic and ambiguous cases still warn.
- A preceding standalone `# lint:allow(fn_self_mutator) reason` permits
  one call. A bare marker and an annotation on a store have no effect.

The check covers the source lint. Native execution and the broader receiver
migration remain separate work.
