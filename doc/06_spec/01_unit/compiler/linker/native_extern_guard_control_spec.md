# Native extern guard subprocess controls

Run `bin/simple test test/01_unit/compiler/linker/native_extern_guard_control_spec.spl` on Unix.

REQ-SSPEC-UNIT invokes the guard's self-test with strict fallback policy set.
Its fake compiler requires one thread and disabled parse, HIR and MIR sharding
even when the parent enables all three. It also checks that the default case
clears the inherited strict setting and the strict case enables it. Failed
controls and interrupted builds must stop further probes. A successfully
linked missing symbol must fail the guard.
