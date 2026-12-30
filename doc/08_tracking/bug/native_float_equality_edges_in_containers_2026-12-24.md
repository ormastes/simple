# Native: -0.0 and NaN inside a tuple, an array or an optional do not compare as floats

**Status:** FIXED (P2, 2026-12-27, wave4c) — added `HirTypeKind.Float(_)` to `element_needs_typed_eq_in_v1` (`src/compiler/50.mir/_MirLoweringExpr/element_equality_v1.spl`) and recovered unannotated float array MIR element types (`builtin_method_extras.spl`, `generic_struct_spec_v1.spl`) so float containers and generic `eq<T>` use IEEE `fcmp`. Verified natively via `test/01_unit/compiler/mir/native_float_equality_edges_in_containers_repro_spec.spl` and `test/01_unit/compiler/mir/native_float_equality_edges_in_containers_prevention_spec.spl`.

Self-hosted interpreter against native code: eq((0.0, 1), (-0.0, 1)) through fn eq<T> is true on the interpreter and false natively (the direct form was not measured). With n = NaN: xs = [n]; xs == xs is true natively (direct and through eq), false on the interpreter; o: f64? = Some(n); eq(o, o) and eq(Some(n), Some(n)) are true natively, false on the interpreter. A tuple (n, 1) and a record with a NaN field are false on both lanes.

## Evidence

2026-12-24: review 132, probes rev132/a.spl cases 5 to 7 and c.spl case 6; the NaN array and optional results are the same on the parent a785e6fc3a0. Not run: Cranelift, self-hosted binary, optimised levels.
