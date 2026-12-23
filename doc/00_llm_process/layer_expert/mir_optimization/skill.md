# MIR Optimization Layer Expert

## Ownership

Own `src/compiler/60.mir_opt/**`, including pass descriptors, effective pipelines,
shared `PerfFacts`, transform legality/profitability, structured remarks, and
analysis invalidation. Coordinate typed collection diagnostics with
`src/compiler/35.semantics/lint/**`; do not move typed semantic ownership into MIR.

## Required invariants

- A registered pass has one stable name, aliases, scope, provider, cost class,
  `PassStatus`, and `PassExpectation`.
- Only `Active` transforms dispatch. Requested inventory never implies activation.
- An active transform has an executable positive sentinel and changed-pass verifier.
- CFG order is not dominance. Block ID order is not CFG order.
- Loop movement requires a real preheader and zero-trip/speculation proof.
- Bounds/range facts are dominance-scoped and invalidated by relevant writes.
- Unknown effects, aliasing, calls, pointers, or escape flows fail closed.
- `PerfFacts` owns common graph and memory facts; consumers declare preservation.
- General fusion requires domain, dependence, alias, effect/order, exit, numeric,
  and profitability proofs.

## Review gates

Check zero/one/many trips, irreducible CFG, alias traps, exceptional flow, overflow,
floating-point mode, unsafe pointers, ownership/COW, destruction order, backend
matrix, idempotence, IR verification, and unoptimized/optimized differential output.

Do not accept a performance claim without compile-time/runtime/allocation evidence
from an admitted pure-Simple binary.

## Hotspot planner consumers (2026-12-01)

The hotspot planner (`src/compiler/95.interp/execution/tiered_jit.spl:827`
`jit_hotspot_optimization_plan`) reports selected and skipped MIR passes per
backend. A selected pass is a plan, not evidence that it ran. Its facts come
from a source byte scan (`:408`) and may only suggest candidates. The shared
service design that replaces source-fed specialization with validated IR, typed
descriptors, a benefit estimate and entered-code evidence is
`doc/05_design/compiler/jit/shared_hotspot_execution_service.md`.

## Web shared execution

Hotspot, tier and JIT-entry work that a web script engine will consume follows
`doc/05_design/ui/web/simple_web_shared_execution.md` (sections 5, 6 and appendix R.4 a, lane L10).
Read [simple_web_shared_execution](../../feature_expert/simple_web_shared_execution/skill.md) first; TODO ids 660 and up.

## Inliner and abort guards (2026-12-08, todo 1108)

`ModuleInliner` (`mir_opt/_Inline/driver.spl`) inlines single-block callees and
"guard chains": straight-line callees whose only branches are `If` -> leaf
`Abort` block (the integer div/mod zero-divisor check of todo 1099). The caller
block is split; the head keeps its id, the trap and continuation blocks get
fresh ids appended after the caller's blocks, and the trap is copied, never
dropped. Any other control flow stays a call. A caller with `enum_matches`
records is not split. MIR lowering skips the zero-divisor guard only when the
divisor's latest definition in the current block is a non-zero `Const` i64
(`val N = 8`). Spec: `test/01_unit/compiler/mir/int_div_guard_inline_spec.spl`.
The Rust seed inliner (`codegen/mir_inline.rs`) is separate and unchanged.

## Block-wide accumulators in the alloca transform (2026-12-10)

Do not thread one block-wide array through a by-value helper that pushes to it
(`acc = collect(acc, inst)` over a whole block). In compiled Simple the helper's
push copies the whole array and the superseded copies are not released until
the phase ends: 8*N*N/2 bytes for N pushes. `ssa_cross_block_live_locals` did
this with every operand use of a block and took the compiler from 0.36 GB to
2.78 GB on the unrolled SHA-512 loop body of `_pbkdf2_s5_iterate` (16,677 MIR
instructions). It only shows for a function with at least two blocks and one
very wide block; straight-line functions return early. Use a fresh list per
instruction, or push inline. Find such a spike with gdb breakpoints on the pass
helpers that print `VmRSS`/`VmHWM` (ptrace attach is blocked here, launching
under gdb is not). Spec:
`test/01_unit/compiler/mir_opt/ssa_cross_block_live_linear_memory_spec.spl` and
`ssa_alloca_transform_wide_block_memory_spec.spl`
(the memory bounds discriminate only when native-built; the seed test lane is
green on the unfixed source). Bugs:
`codegen_ssa_cross_block_live_quadratic_memory_2026-12-10` (fixed),
`native_by_value_array_param_push_copy_retained_2026-12-10` (open, the
underlying copy retention).
## `bounds_check_elim`: the size in an array type is only the first size (2026-12-23)

`Array(T, n)` of a literal names the size at construction. `_bce_drop_resized_arrays` keeps it as a proof only for a local whose every
use, through all copies, is known to keep the length. A call of a user function, an unknown runtime call, and a store into a field, a
global, an aggregate or another array drop it: the holder can shorten the array. A new runtime call that keeps the length of its
receiver belongs in `mir_is_structure_preserving_collection_runtime` (`loop_licm.spl`). A copy, move, load or store from an array of
another or an unknown size drops it too (`vs = [9]`). The static of a module array has size 0, `val` or `var`: HIR accepts `T.pop()` on a
`val` (`lower_module_initializer_v1`).
