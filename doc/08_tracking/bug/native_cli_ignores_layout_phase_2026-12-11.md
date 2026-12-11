# Native CLI compile ignores `@layout(phase=...)` and `--layout-optimize` (2026-12-11)

**Status:** open — pure-Simple wiring landed (2026-12-12), e2e verification-pending on a self-hosted binary. **Area:** compiler / native backend. **Host:** aarch64 Linux, Rust seed `bin/simple`.

## Observation

`bin/simple compile <src> --native --no-strip [--layout-optimize] -o <out>` on

```
@layout(phase="cold")
fn error_handler(code: i64): print "Error! {code}"
@layout(phase="startup")
fn init_system() -> i64: ...
fn main(): val rc = init_system(); if rc != 0: error_handler(rc)
```

produces byte-identical binaries (54824 bytes) with and without
`--layout-optimize`, and `nm -n` puts the cold `error_handler` (0x13f80)
**before** the startup `init_system` (0x14010) in both: plain source order,
no phase grouping, no 4 KiB page padding.

The in-process solver (`src/compiler/70.backend/backend/native/layout_solver.spl`,
unit-tested by `test/01_unit/compiler/backend/native_layout_spec.spl`) exists,
but its plan does not reach the linked binary on this path.

## Consequence

Placeholder scenarios that claimed phase ordering, layout-vs-baseline cold
start, scattered-vs-grouped page faults and padding size overhead were removed
from `test/02_integration/compiler/native_backend_e2e_spec.spl` and
`test/05_perf/native_layout_performance_spec.spl` (TODOs 71, 72, 162, 164, 166,
168): there is no difference to measure.

## Unblock

When the native CLI applies the layout plan, re-add an e2e scenario asserting
startup-phase symbols precede cold-phase symbols in `.text` (reachable cold
functions — unreferenced ones are dead-stripped) and a perf scenario comparing
`--layout-optimize` against the baseline.

## Root cause (2026-12-12)

Three gaps on the pure-Simple path, none of them in the solver:

1. `@layout(phase=...)` never reached MIR. The parser kept only a fixed set
   of decorator spellings for functions (`parser_pending_asm_placement`), the
   flat-AST bridge had no `layout` arm, `FunctionAttr` had no field, and no
   MIR lowering site set `MirFunction.layout_phase` (every construction was
   `None` or a copy). The solver therefore only ever saw its name heuristics.
2. The LLVM emitter defined functions in name-sorted order
   (`mir_module_functions_sorted`), never the plan's phase order.
3. `--layout-optimize` was not a pure-Simple CLI option at all (`cli_compile`
   rejected it as unknown).

## Fix (pure-Simple, 2026-12-12)

- `@layout(phase="startup"|"first_frame"|"steady"|"cold")` flows parser ->
  bridge (`Assign(Ident, StringLit)`) -> `FunctionAttr.layout_phase`
  (trailing, defaulted; anything but one `phase="<known>"` argument, e.g.
  `@layout(cold)` or a misspelled key, = `E-LAYOUT-PHASE`) ->
  `MirFunction.layout_phase` (`apply_function_attr_to_mir`). HIR codec
  regenerated, bumped to v27 / canonical v17.
- `layout_link_order` (`70.backend/backend/native/layout_solver.spl`) orders
  the definitions by phase group (startup, first_frame, steady, cold), each
  group keeping the name/id-sorted order (never Dict insertion order; same-named
  functions keep their own slots). Without the flag only annotated functions
  move; under `pad_pages` unannotated functions take the solver's
  `infer_phase` and the first function of each non-empty group is aligned
  to 4096. The LLVM emitter
  (`_MirToLlvm/core_codegen.spl`, `translate_module_with_entry_policy`) uses
  it for its definition loop. One object keeps `.text` in definition order and
  linkers keep intra-section order, so no symbol-ordering file or linker
  script is needed; the `align 4096` on each group's first `define` is the
  page padding. It is the identity unless some function carries an explicit
  phase or `--layout-optimize` is given, so ordinary builds are unchanged.
- `compile --layout-optimize` sets `SIMPLE_LAYOUT_OPTIMIZE=1`; `cli_compile`
  restores the previous value on return, so a later in-process compile
  without the flag does not pad. The emitter reads it.

Review follow-up (2026-12-12): positional, Dict-order-independent grouping,
annotated-only movement without the flag, duplicate names, strict `@layout`
arguments and the env restore; 4 new scenarios red on `6abc0a4fc48`, all 11
green after.

Evidence: `test/01_unit/compiler/backend/layout_phase_link_order_spec.spl`,
first 7 scenarios incl. source -> HIR -> MIR -> LLVM IR. On the base 1/7 pass
(only the identity scenario); with the fix 7/7. Neighbour specs
(`native_layout_spec` 2 failures, `naked_no_prologue_spec` 1 failure,
`hir_cache_fast_has_and_compact_span_spec` 1 failure) fail identically on the
base. `check-hir-codec-complete.shs`: PASS, codec fresh.

## Still open: verification-pending

The deployed `bin/simple` is the Rust seed; its `compile` is Rust
(`driver/src/cli/compile.rs`) and never runs the pure-Simple lane, so the ELF
cannot change until a self-hosted binary is built from this source. Running
the pure-Simple CLI in source mode under the seed stops at
`PLUG-E-K1-POLICY: binary composition does not match requested policy`.
Seed baseline on the neutral-name fixture (cold `alpha_rare`, startup
`beta_boot`, aarch64): 54752 bytes with and without `--layout-optimize`,
`alpha_rare` at 0x13f80, `beta_boot` inlined. The "after" size is pending.

Also needed before the e2e scenario below can run on the self-hosted CLI:
- pure-Simple `cli_compile` rejects `--no-strip` as an unknown option;
- pure-Simple `compile --native` without `--backend=llvm` routes
  `compile_native_source` to the C path (`aot_c_file`), not the LLVM lane
  this fix wires; use `--backend=llvm` or route the default.
- `SIMPLE_LAYOUT_OPTIMIZE` is process environment, not a `CompileOptions`
  field. It is folded into the native-build module semantic environment
  identity (`native_build_environment_identity.spl`) beside
  `SIMPLE_DEBUG_INFO_LEVEL`; explicit phases are in the MIR identity
  (`native_capsule_mir_identity.spl`).

Limits of the fix, stated rather than closed:
- grouping and padding are per object (per MIR module), not program-wide;
  a multi-module build gets one startup..cold run per object;
- under `--layout-optimize` the solver's name heuristics also apply to
  unannotated functions, so every module can gain up to four 4 KiB-aligned
  group starts (one per non-empty phase).

Scenario to add to `test/02_integration/compiler/native_backend_e2e_spec.spl`
once the self-hosted CLI deploys (neutral names, both functions called from
`main` and not inlinable, `compile --native --backend=llvm --no-strip
--layout-optimize`): ELF symbol of the startup function < cold function, and
both addresses 4096-aligned; without the flag, same order and no 4 KiB
alignment.
