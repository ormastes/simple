# An unknown or repeated argument name is reported as a missing argument: f(a: 1, z: 2) says requires argument(s) b, but 2 were provided

**Status:** CLOSED (P3)
**Found:** 2026-12-24
**Fixed:** 2026-12-25 (`check_call_arity_by_symbol_id` reports `unknown named argument: <name>` and `duplicate named argument: <name>` for functions and methods)

HIR refuses f(a: 1, z: 2) and f(a: 1, a: 2) for fn f(a, b) on both lanes, for functions and methods, but the text names the parameter that got no value and never the name z or the repeated a. mir_call_argument_slots_v1 has the exact texts (unknown named argument: z, duplicate named argument: a) and is not reached.

- 2026-12-24: probes e_unknown, e_dup, e_munknown, e_mdup in ~/.cache/c21f/values4-keep/argorder/.
