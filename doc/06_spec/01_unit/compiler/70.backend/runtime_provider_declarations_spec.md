# LLVM runtime provider declarations

Construct AArch64 MIR with two integer parameters matching the archive
provider for rt_array_get. Translate as a non-entry module.

* A no-mangle provider defines rt_array_get once and retains the external
  rt_array_len declaration.
* A global provider keeps its bare symbol even when module mangling is enabled.
* An ordinary private body for rt_array_new keeps its external runtime ABI.
* A C export from rt_array_new to rt_array_get owns the latter symbol and
  leaves the former declaration available.

Run `bin/simple test test/01_unit/compiler/70.backend/runtime_provider_declarations_spec.spl`.
