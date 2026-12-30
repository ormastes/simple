# Native CLI compile ignores `@layout(phase=...)` and `--layout-optimize` (2026-12-11)

**Status:** Pending Verification (pure-Simple `@layout` and `--layout-optimize` wiring + `layout_phase_link_order_spec.spl` 19/19 landed 2026-12-12; e2e ELF symbol-order verification pending on a self-hosted binary). **Area:** compiler / native backend. **Host:** aarch64 Linux, Rust seed `bin/simple`.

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
  heuristic phase and the first function of each non-empty group is aligned
  to 4096. The LLVM emitter
  (`_MirToLlvm/core_codegen.spl`, `translate_module_with_entry_policy`) uses
  it for its definition loop. llc emits one `.text.<fn>` section per function in
  definition order and lld/mold keep input-section order (measured in the
  follow-up below), so no symbol-ordering file or linker script is needed; the `align 4096` on each group's first `define` is the
  page padding. It is the identity unless some function carries an explicit
  phase or `--layout-optimize` is given, so ordinary builds are unchanged.
- `compile --layout-optimize` (superseded by the follow-up below) first
  travelled as `SIMPLE_LAYOUT_OPTIMIZE=1`; it is now a compile option.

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
- `--layout-optimize` is `CompileOptions.layout_optimize` (follow-up
  below); explicit and stamped phases and alignment are in the MIR identity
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

## Review follow-up 2 (2026-12-12)

1. **`--layout-optimize` is a compile option, not process environment.**
   The env flag raced between concurrent in-process compiles, and the
   restore wrote `""` where it had been unset, a present `name=` pair that
   changed the native-build module environment identity. Now
   `CompileOptions.layout_optimize`: `cli_compile` routes a flagged
   `--native`/`--backend=llvm` build through `cli_compile_pure_simple` (as
   for `--xray`), and `driver_pipeline_aop.apply_layout_optimize` (next to
   `apply_xray_policy`) stamps every function's phase and each group's 4 KiB
   alignment into MIR with `layout_optimize_module`. The emitter reads no
   flag; the stamped phase/align are in the MIR identity, and the keys that
   skip MIR fold the flag only when set (prelower option identity, no-op
   admission, `compile_options_hash_compute`), so ordinary keys are
   unchanged. `compileoptions_normalize_mir_optimization` re-stores it like
   `xray_enabled`. Only the hosted LLVM native route carries it;
   `cli_layout_optimize_route_error` fails every other route closed before
   routing: a non-LLVM backend (`requires the llvm backend`), SMF output
   (with or without `--backend=llvm`), `--backend-plugin`, driver packaging,
   bare-metal / SimpleOS / WASM targets, and `--lto` / `--march` (the
   pure-Simple route has no LTO/march parameters). A set
   `SIMPLE_LAYOUT_OPTIMIZE` prints a one-line note that it is ignored. Without
   `--backend`, a flagged `--native` build now takes the driver, whose
   `auto` backend resolves to `llvm`, not `compile_native_source`.
   `SIMPLE_LAYOUT_OPTIMIZE` left the environment-identity allowlist and the
   CLI never touches the environment. Why not a backend option: the frozen
   native capsules rebuild `BackendCompileOptions` in the workers
   (`group_native_compile_pairs.spl`), so a field there would be dropped;
   MIR is what crosses. Verification-pending: `layout_optimize_module`
   copies the `MirModule` by value and reassigns `functions`; it has only
   run on the seed (the normalization comment notes tail-field corruption
   of large by-value aggregates on older bootstrap binaries).
2. **Link order under `--function-sections`/`--gc-sections`/`--icf=all`.**
   Measured on aarch64 with llc 23.1.0, LLD 23.1.2 and mold 2.42.0: llc
   emits `.text.<fn>` sections in definition order; two objects linked by
   `clang -fuse-ld={lld,mold} -Wl,--gc-sections -Wl,--icf=all` place the
   functions in object then definition order, and `align 4096` starts a
   page (`zz_startup 0x11118, mm_steady 0x1111c, aa_cold 0x12000, yy_boot
   0x12008, bb_rare 0x13000` for both). No `--symbol-ordering-file` is
   needed. Reorder triggers that would break this, none used today:
   `-z keep-text-section-prefix` (a function LLVM marks `cold` goes to
   `.text.unlikely.<fn>` and moved after `main` in the same probe), lld's
   call-graph-profile sort if a PGO lane ever emits `.llvm.call-graph-profile`,
   and `--icf` folding identical bodies into the first copy. Mach-O and COFF
   are unmeasured.
3. **Rust-seed `@layout` forms stay errors.** The seed (`#[layout(...)]`,
   `module_lowering/function.rs`) also accepts `anchor="..."`, `pin`,
   several arguments and `layout = "x"`, and silently ignores unknown keys
   and phases. No source in `src/`, `test/` or `examples/` uses any of
   them (only the seed's own doc comments). `FunctionAttr` has no warning
   channel, so accept-and-ignore would be silent; `E-LAYOUT-PHASE` now names
   `anchor`, `pin` and multi-argument use as "a Rust-seed @layout form, not
   supported here". Deliberate break with the seed.
4. **Group padding skips explicitly placed functions; heuristics match
   tokens.** The first `@naked` or `@section` function of a group keeps its
   alignment and the next one takes the 4 KiB start. The `--layout-optimize`
   heuristic (`infer_link_phase`) matches whole name tokens split at `.` and
   `_` (`finite_loop` is not startup, `freeze_frame` not cold);
   `infer_phase` stays as it was because `solve_layout` uses it for the
   in-house native backend's ordinary builds.
5. The env-restore spec started and ended at `""`. Replaced by: an absent
   `SIMPLE_LAYOUT_OPTIMIZE` stays absent after `cli_compile` (checked in the
   `env_list` snapshot, since `env_get` cannot tell unset from empty), env
   `=1` does not change the emitted IR, and the MIR stamp alone pads.

Evidence: `layout_phase_link_order_spec`: the 6 new scenarios fail on the
base (with the stamp stubbed as identity: 8/16 pass; the two padding
scenarios also fail there, a stub artifact); the options-hash scenario fails
against the first follow-up commit (`unknown argument layout_optimize`);
19/19 with the fix (incl. the route-error scenario). `driver_pipeline_split_contract_spec` 0/1 on this
branch: it expects `compiled.release_codegen_module()` in
`driver_pipeline_execution.spl`, which this change does not touch (absent
on the base too); its `driver_pipeline_aop.spl` expectations hold. Lint
not run; the ELF e2e still waits for a self-hosted binary. `native_layout_spec` 6/8 and
`naked_no_prologue_spec` 10/11 as on the base;
`native_noop_invocation_identity_spec` 3/3 (on vs off key),
`llvm_backend_linear_emit_sort_spec` 4/4.
