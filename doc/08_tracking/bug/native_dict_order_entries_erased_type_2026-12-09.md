# Native dictionary-order fixture stops in MIR before assertions

Source candidate `45826b33da18aef30f61b4878744278a76c38e99`;
admitted attempt-4 compiler SHA-256 `5113610940bf...`.
Standalone direct native build of
`test/fixtures/runtime/dict_insertion_order_native_probe.spl` exited 1.
The exact build log is under the S4 direct probe output; SHA-256
`9b9e43eaa72cebdef3fb4b3ae672cf3ff9e59a706043b6f524c31ec3e715d78d`.

MIR reports unresolved method call `entries` (runtime-fallback route)
and for-in over non-array iterables (#143) with collection MIR type I64.
Current source contains `builtin_dict_entries_array` and typed dictionary
iteration lowering; the measured producer did not admit these routes.
The pinned current producer must be tested separately before claiming
that source fixes already address the issue. Related regression:
`test/01_unit/compiler/50.mir/stage2_test_runner_mir_type_propagation_spec.spl`.

Preserve the original dictionary syntax and full paired-order oracle.
No executable or runtime assertion was produced; this is a compiler
type-provenance/dispatch diagnostic, not a failed dictionary value assertion.

Astra traced both diagnostics to the same expression, the loop over
d.entries(), not independent loss of the bare dictionary local's type.
The dictionary method whitelist and typed pair-array branch both recognize
items but omit entries. Neither gate changed between the measured producer
source and the current release source. Route both zero-argument names
through the existing typed pair-array implementation, preserving receiver
provenance, custom/static dispatch and argument rejection. Focused MIR
regression covers the typed local loop, invalid arity and custom method.
This source repair remains pending execution by a compiler containing it;
do not claim the old admitted producer has been changed.
