# LLVM runtime prelude selection

Split all emitted declarations into two sets by their order in an unfiltered
prelude. For each set, emit the prelude with those names supplied locally.
Every declaration must be absent for its own set and unchanged for the other.
The control must contain more than 90 declarations.

Run `bin/simple test test/01_unit/compiler/70.backend/runtime_provider_prelude_spec.spl`.
