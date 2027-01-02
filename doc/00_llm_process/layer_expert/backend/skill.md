# backend Layer Expert

## Role

Own layer-specific process knowledge for the native codegen backend
(`src/compiler/70.backend/backend/_MirToLlvm/`). This layer transforms MIR
into LLVM IR, manages FFI marshalling (Simple ↔ C), handles aggregate
intrinsics (struct/array/enum construction), and coordinates with the linker.
Default backend is LLVM llc; Cranelift JIT is opt-in.

## Pipeline Links

- [verify skill](../../../../.claude/skills/verify/SKILL.md)
- [impl skill](../../../../.claude/skills/impl.md)

## Layer Links

- Core codegen: [src/compiler/70.backend/backend/_MirToLlvm/core_codegen.spl](../../../../src/compiler/70.backend/backend/_MirToLlvm/core_codegen.spl)
  (expression lowering, type marshalling).
- Aggregate intrinsics: [src/compiler/70.backend/backend/_MirToLlvm/aggregate_intrinsics.spl](../../../../src/compiler/70.backend/backend/_MirToLlvm/aggregate_intrinsics.spl)
  (struct/array/enum lowering, dispatch).
- Native linker: [src/compiler/70.backend/linker/_LinkerWrapper/native_linking.spl](../../../../src/compiler/70.backend/linker/_LinkerWrapper/native_linking.spl)
  (link order, external symbol resolution).
- LLVM bridge: `src/compiler_rust/compiler/src/backend/llvm/` (seed LLVM codegen,
  not production after stage3).
- Unit specs: `test/01_unit/compiler/70.backend/` (e.g. `core_codegen_spec.spl`).

## Known Issues (2026-07-10)

### rt_process_run Cranelift SFFI Marshalling Bug

**Symptom:** `rt_process_run()` (shell-out execution) is unsafe under Cranelift
JIT due to stale deployed binary + seed TAG_HEAP mask mismatch in calls.rs.
Shell-outs may segfault or lose handle marshalling.

**Workaround:** Prefer direct `rt_*` primitives:
- `rt_dir_create_all(path)` instead of shell `mkdir -p`.
- `rt_file_read_text(path)` / `rt_file_write_text(path, text)` instead of shell
  `cat` / `echo`.
- `rt_file_copy(src, dst)` instead of shell `cp`.

**Permanent fix:** redeploy the bootstrap pipeline with corrected SFFI
marshalling in the deployed binary (not seed-dependent).

**File refs:**
- Seed source: `src/compiler_rust/compiler/src/backend/llvm/calls.rs` (TAG_HEAP
  mask — context-only; no production change here after stage3).
- Simple wrappers: [src/runtime/](../../../../src/runtime/) (rt_* primitives).

## Gotchas

1. **Cranelift JIT is opt-in and has known regressions:** do not force
   `SIMPLE_BOOTSTRAP_REAL_LLVM` without smoke-matrix gate sign-off. FFI
   marshalling bugs are hard to triage. Use LLVM llc for bootstrap.
2. **nil argument type-checking:** all nil call arguments must pass
   `valid_llvm_type()` before lowering to Cranelift. See
   [src/compiler/70.backend/backend/_MirToLlvm/core_codegen.spl](../../../../src/compiler/70.backend/backend/_MirToLlvm/core_codegen.spl)
   (line ~1200 area, guard sites).
3. **Aggregate intrinsics dispatch:** struct/array/enum lowering is routed
   through method-call dispatch (method_calls_literals.spl) — if ambiguous
   method resolution happens, backend will stub a body, forcing interpreter
   fallback. See
   [doc/00_llm_process/feature_expert/codegen_ambiguous_method/skill.md](../../feature_expert/codegen_ambiguous_method/skill.md).
4. **Custom x86 AVX2 allocation is deliberately bounded:** straight-line
   f32x8 MIR reuses low-eight YMM lanes from exact last-use facts. Multi-block
   SIMD retains conservative unique allocation, calls reject, and peak pressure
   above eight rejects. Do not route vector values through `regalloc.spl`'s
   scalar spill rewrite: its slots and MOV operations are 8-byte GPR-only.
   Vector spills require one aliased XMM/YMM bank, CFG def/use liveness,
   32-byte-aligned slots, vector reload/store lowering, and call-clobber rules.
5. **Typed storage projection is opt-in:** only
   `mir.storage.project_address.v1`, built from the compiler-owned revisioned
   fixed-record sidecar, may select AoS/SoA affine addressing in the custom x86
   backend. Do not reinterpret generic GEP/GetField or RuntimeValue arrays.
   ABI-pinned/address-observed and specialized layouts must reject before ISel.

## Redeploy #79 Findings (2026-07-11)

**Cranelift Backend Bool Convention:** Bool is uniformly i64 across the
Cranelift adapter (signatures, constants, comparison results, Not mask, casts,
8-byte slot floor). Previously B1/i8 signatures disagreed with bodies and
callers, causing verifier failures. All Bool-returning operations now emit i64
to match the all-i64 call convention.
See: [src/compiler/70.backend/backend/cranelift_codegen_adapter.spl](../../../../src/compiler/70.backend/backend/cranelift_codegen_adapter.spl).

**MIR Erased-Receiver Text-Method Fallbacks:** Text methods on untyped
receivers now lower directly to `rt_string_*` runtime calls (arity-gated):
trim, lower, to_lower, split, replace, rfind. Caveat: rfind returns -1 (not
nil) on the fallback path due to C linkage compatibility.
See: [src/compiler/70.backend/backend/_MirToLlvm/core_codegen.spl](../../../../src/compiler/70.backend/backend/_MirToLlvm/core_codegen.spl).

## Session update 2026-07-18

**Seed import-alias bug fixed (origin 3f0acf071cf):** `use {Real as Alias}` + 
`Alias.new()` constructed the wrong class; seed static-method lowering now 
resolves aliases like type annotations do. This fix unblocked the SimpleOS C8 
boot fault storm. Related: `doc/08_tracking/bug/` for C1-C8 catalog.

**Receiver-binding miscompile under --entry-closure x86_64-unknown-none 
(94a893e77b9):** instance-method calls could pass the callee's own address as 
self under freestanding codegen. FontRenderConfig methods converted to free 
functions as workaround; seed-side root fix still pending.

**i64 print truncation fixed (5c71ca50c00):** 61-bit tag-box was truncating 
large i64 values. Bypass via `rt_raw_i64_to_string` now restores full precision.

## Session update 2026-07-19 (freestanding native-lane miscompile cluster)

Four new codegen defects filed from the SimpleOS vector-font rasterizer
campaign, all `--target x86_64-unknown-none --entry-closure --mode
dynload` (cranelift) only — none reproduce hosted:

- **Tuple spill/reload across a call boundary**: a stack-spilled tuple's
  element pointer can be read from a slot the callee's own tuple
  construction reused, after the call returns — silent wild-pointer
  dereference, not a crash-at-fault-site bug (79,403 exception frames from
  one instance before the workaround).
  [native_tuple_spill_clobber_across_call_2026-07-19.md](../../../../doc/08_tracking/bug/native_tuple_spill_clobber_across_call_2026-07-19.md).
- **`char_code_at` returns a tag-still-attached value**: the same logical
  byte reads as `v`, `v>>3`, or `v&7` at different call sites; fix belongs
  at the boxing/untag layer, not by compensating per call site (two wrong
  reads can cancel and look correct — a documented trap for whoever
  "fixes" this next).
  [native_char_code_at_tag_shift_2026-07-19.md](../../../../doc/08_tracking/bug/native_char_code_at_tag_shift_2026-07-19.md).
- **String interpolation silently passes through source text** for a
  nested `if/else` hole (`{if c: 1 else: 0}`) instead of evaluating or
  rejecting it — no diagnostic either way.
  [native_string_interp_nested_if_verbatim_2026-07-19.md](../../../../doc/08_tracking/bug/native_string_interp_nested_if_verbatim_2026-07-19.md).
- **Enum `==` is false for every variant** on this lane, including against
  a freshly constructed value of the same variant — silently no-ops whole
  subsystems with zero exceptions and zero diagnostics. Suspected
  tagged-vs-raw-discriminant mismatch between construction and compare
  sites; same family as the BoxInt `<<3` tag-shift class (2026-07-04) and
  the cross-module VHDL enum defect (2026-07-18).
  [native_enum_eq_always_false_freestanding_2026-07-19.md](../../../../doc/08_tracking/bug/native_enum_eq_always_false_freestanding_2026-07-19.md).

All four are cross-linked with concrete avoidance recipes
(snapshot-to-locals across calls, `bytes()` over `char_code_at`,
hoist-before-interpolate, route-around-the-compare) in the new
[vector_fonts](../../feature_expert/vector_fonts/skill.md) feature expert
— this entry is the codegen-defect index, that one is the "how to write
freestanding font/text code" guide; don't duplicate the recipe prose here.

Regression-test suggestion from the enum_eq filing, worth adopting as a
standing gate for this layer: construct each enum variant and
`==`-compare it against itself inside a `--target x86_64-unknown-none`
build.

## Session update 2026-07-20 (5th freestanding miscompile — scalar spill across loop calls)

- **Outer-scope scalar `val`s corrupt inside a `while` loop with
  intervening calls**
  ([native_scalar_spill_clobber_loop_intervening_calls_2026-07-20.md](../../../../doc/08_tracking/bug/native_scalar_spill_clobber_loop_intervening_calls_2026-07-20.md),
  same family as the 2026-07-19 tuple-spill bug above, generalized from
  tuples to plain u32 scalars and from one straight-line intervening call
  to repeated calls across loop iterations): a u32 computed once before a
  loop read back as pure black (`0xFF000000`) inside the loop body on
  every iteration but one, while the SAME producer call made once OUTSIDE
  the loop was correct. Discriminating evidence: the pushed command was
  well-formed (`cmd_present=1`, right height) — only the computed color
  was wrong, ruling out the render/push path; a spill-slot lifetime defect
  (slot reused by intervening calls, reloaded wrong on later iterations)
  is the leading theory. Found in `_wm_draw_ir_window_batch`
  (`window_scene_draw_ir.spl`, WM titlebar gradient); workaround direction
  (untried): recompute inside the loop each iteration instead of hoisting.
  `--target x86_64-unknown-none --entry-closure --mode dynload` only, does
  not reproduce hosted. Cross-linked from
  [wm_gui_window_drawing](../../feature_expert/wm_gui_window_drawing/skill.md)
  (the feature that hit it) — file a repro here alongside the other 4 if
  one lands.

## Stage4-lane miscompile family (self-hosted AOT driver)

The seed's `SIMPLE_BOOTSTRAP=1` native lane miscompiles several idioms in
backend/driver code; the self-hosted `native-build --backend cranelift` path
was silent-wrong until they were worked around (first correct output
2026-07-23, `probe_trivJ` prints `x5=42`). Rules for stage4-lane .spl:

- never pass a flat optional (or a field of a match-arm-bound optional) as a
  function argument — inline the `if val` extraction at the use site;
- never mix explicit `return` with implicit match-arm tail values — make all
  value tails explicit `return`;
- never construct with explicit `Some(...)` where a flat optional is expected —
  bare-lift (`var d: T? = nil; if cond: d = value`);
- avoid `.unwrap()` (box-assuming) and the `has()`+re-fetch Dict pair — single
  `.get` + nil-check, or `has()` for the miss case only;
- `rm -rf` the native cache before any conclusion-bearing rebuild (stale-object
  poisoning).

Details:
[bootstrap_stage4_optional_arg_and_mixed_tail_miscompile_2026-07-23](../../../08_tracking/bug/bootstrap_stage4_optional_arg_and_mixed_tail_miscompile_2026-07-23.md).
Touched: `cranelift_codegen_adapter.spl`, `cranelift_runtime_imports.spl`,
`mir_data.spl`, `switch_operators_calls.spl`, `driver_aot_output.spl`,
`driver_build/incremental.spl`.

## String-literal boxing is INTERNED (2026-07-24)

Every text-literal evaluation used to emit `rt_string_new(rodata_ptr, len)` —
one permanently-registered heap string per execution on the no-GC tier
(~9 live objects per source char during self-hosted parse; 64GB stage4 wall).
Literal sites now call **`rt_string_new_literal`** (interns by the literal's
stable rodata `(ptr, len)`): seed cranelift `compile_const_string` /
pattern-eq / fstring parts, seed LLVM equivalents, and the .spl adapter
`cranelift_codegen_adapter.spl` const-Str. Rules:
- New literal-boxing sites MUST use `rt_string_new_literal`, and MUST only
  pass static rodata pointers — never reusable heap buffers.
- New runtime symbols emitted by codegen itself (not referenced by user MIR)
  must be added to `runtime_symbol_is_codegen_root` (common_backend.rs) or
  cranelift AOT panics "no entry found for key"; also `elf_utils.rs` (JIT
  map), `runtime_sffi.rs` (spec), lib.rs/value-mod exports, C runtime
  `runtime_native.c` + `runtime.h`, and `stage4_symbol_closure.spl` lists.
  (`rt_text_cmp_any` is currently MISSING from the JIT map — pre-existing,
  makes `run` fall back to interpreter.)
Validated: 300k literal evals → 4 registered objects (was ~300k); multifile
parse 12.6 → 2.26 objects/char, per-file time flat (was quadratic).
Details: [bootstrap_stage4_selfhost_parse_memory_blowup_2026-07-20](../../../08_tracking/bug/bootstrap_stage4_selfhost_parse_memory_blowup_2026-07-20.md),
research: [ast_memory_management_survey_2026-07-24](../../../01_research/compiler/parser/ast_memory_management_survey_2026-07-24.md).

## JIT named-fn-as-value guard: extern-fn variant still open (2026-08-08)

`45e0e8d6` fixed Defect 2 of the JIT closure-ABI family (named function used
as a bare value bypassing the lambda-only guard, silently miscompiling via
`compile_indirect_call` — see
[mir_lowering layer expert](../mir_lowering/skill.md) for the full writeup of
that fix and its verification; not duplicated here to avoid drift between the
two copies).

**Still OPEN — extern fn as value** (filed by `c7a07467` as
`doc/08_tracking/bug/jit_extern_fn_as_value_still_miscompiles_2026-08-08.md`):
`first_named_fn_value_load` (`src/compiler_rust/compiler/src/codegen/jit.rs`)
only checks `mir.functions` (defined fns), not `mir.extern_fn_names`. Loading
an **extern** fn's name as a value still reaches the same closure-ABI
miscompile Defect 2 fixed for ordinary functions. Anyone extending the guard
should widen the lookup to cover both sets rather than adding a second
parallel check.

## Update Rule

After backend regressions, FFI fixes, or linker changes, refresh this skill
with new issue links and concrete marshalling patterns.

Template: `.spipe/spipe/doc/00_llm_process/template/layer_skill.md`

## Cranelift inline `.len()` reads the wrong heap tag space (2026-09-06)

The inline `.len()` fast path in
`src/compiler_rust/compiler/src/codegen/instr/helpers.rs` dispatches on the
header byte and carries BOTH heap numbering schemes at once: `:74` treats
`object_type == 3` as `RuntimeDict` (len @8), `:81` treats `object_type == 6` as
freestanding `SplDict` (len @16). Hosted and freestanding SWAP dict and closure
(`Dict 0x03` / `Closure 0x06` hosted; `CLOSURE 0x03` / `DICT 0x06` in
`src/runtime/runtime_native.c:250,252`), and `:81` is scoped to freestanding in
its comment only — so `.len()` on a *hosted* closure returns
`RuntimeClosure.capture_count` (offset 16) instead of the `-1` sentinel, i.e.
`0` for a non-capturing lambda.

Do NOT "fix" this by gating on the target triple: the same binary links both
runtimes (`linker.rs:1642`, ~514 duplicate `rt_*` symbols at `:1649` resolved by
archive order + `/FORCE:MULTIPLE` at `:1654-1668`). Full write-up, table and
landmine: [runtime layer expert](../runtime/skill.md) § Session update
2026-09-06. Tracking PR: <https://github.com/ormastes/simple/pull/403>.

## Session update 2026-09-26 — seed cranelift Stage-2 admission blockers + ARM32 M-profile triples

Two Rust-seed defects that every Stage-2 candidate hit. Neither reproduces in
the interpreter, which is why both were chased as self-hosted bugs for a
session before the seed was suspected:

- **Bare `return` in an inferred-`ANY` function lowered to `ud2`.** A function
  with no declared return type whose body ends in a value expression is
  inferred `ANY`; a bare `return` inside it fell through `Return(None)`
  lowering into the AOT fail-fast trap
  (`src/compiler_rust/compiler/src/codegen/instr/body.rs` ~:1299-1315). It now
  returns tagged nil as the **constant `3`** (`TAG_SPECIAL 0b011 |
  SPECIAL_NIL 0`, same as `helpers.rs`/`pattern.rs`) — no runtime call, because
  the AOT ObjectModule backend does not register `rt_value_nil` in
  `runtime_funcs`. First victim was `current_core_lexer_save`'s
  `if not flag[0]: return`, so every candidate SIGILL'd mid-`phase=parse` on
  its first token and the failure was attributed to the candidate's parser.
  Record: [seed_cranelift_bare_return_in_inferred_any_fn_traps_2026-09-26](../../../08_tracking/bug/seed_cranelift_bare_return_in_inferred_any_fn_traps_2026-09-26.md).
- **Cross-module selfless method calls dropped the receiver.** `method_arity`
  (`src/compiler_rust/compiler/src/pipeline/native_project/imports.rs:132`) now
  counts the implicit receiver — `params.len() + 1` when the method is not
  static and declares no `self` param — so the callee no longer reads its
  arguments one slot off. Record:
  [seed_cross_module_selfless_method_drops_receiver_2026-09-26](../../../08_tracking/bug/seed_cross_module_selfless_method_drops_receiver_2026-09-26.md);
  spec `test/01_unit/compiler/backend/cross_module_selfless_method_receiver_spec.spl`
  (shells out — it honours `SIMPLE_SPEC_COMPILER`, see the spipe skill).

Diagnostic rule from both: **a candidate that dies with SIGILL where the
interpreter is fine is a SEED codegen bug until proven otherwise** — check for
`ud2` at the faulting pc before reading candidate source.

**ARM32 bare-metal LLVM triples keep the M-profile arch** (`03553bcb5f6`,
[llvm_target.spl](../../../../src/compiler/70.backend/backend/llvm_target.spl)
`llvm_arm32_baremetal_arch` :29): `thumbv8m.main`/`.base`, `thumbv7em`/`v7m`/`v6m`
are preserved instead of collapsing to `armv7`, which emitted A32 on a
Thumb-only Cortex-M (UsageFault UNDEFINSTR at the first instruction).
Board-side consequences: [os layer expert](../os/skill.md).

The MIR-side member of the same admission family — `starts_with`/`ends_with`
returning the wrong boolean on the native path — is written up once in
[mir_lowering](../mir_lowering/skill.md) § 2026-09-26.

### Cranelift function-handle refusals (2026-10-29)

A zero import/call handle is not enough to identify the failing source module.
Retain the bridge's declaration diagnostic, including symbol, module, requested
signature and underlying Cranelift error. Import diagnostics distinguish stale
declarations from missing builder/module state. Return-zero ABI and fail-closed
build aggregation remain unchanged. The rebuilt bridge must be qualified;
editing its source cannot change a statically linked frozen producer. See
`doc/08_tracking/bug/buildrunner_cranelift_zero_function_ref_2026_10_29.md`.

## Cranelift rejected-call publication (2026-10-30)

A void call legitimately returns handle zero; do not use that value alone as an
error test. The Rust provider retains declaration/import/direct-call failures
per live module and refuses function completion and object/JIT publication.
Free/reset clear owned failures. Isolated provider evidence is separate from
new compiler qualification. See
[refusal propagation](../../../08_tracking/bug/cranelift_rejected_call_publication_2026_10_30.md).

## Pure-Simple JIT callee binding (2026-11-13)

The K1 JIT lane runs `cranelift_jit_run_main` (`cranelift_codegen_adapter.spl`):
the AOT lane's lowering into a host JIT module (`CL_TARGET_HOST`, `jit: true`
selects `cranelift_define_function`). `jit_extern_resolution.spl` classifies
named callees by `MirOperand.call_origin` once per module, before codegen.
Undefined Source and unproven-origin callees are refused there by name.
Local Source callees link in-module. Foreign and Runtime callees are imports,
and the provider admits or refuses them at declaration.
The provider (`cranelift_sffi.rs`) registers the seed JIT's own runtime symbol
table (`jit::seed_jit_runtime_symbol_table`, one source for both builders). It
admits a runtime-table import only with exactly its `RuntimeFuncSpec`
signature. It admits a process symbol only through plain import linkage
(1), never through linkage 5 (`CRANELIFT_LINKAGE_RUNTIME_IMPORT`). A refused
declaration returns 0. Do not add an `rt_*` name table in `.spl`: the provider
is the oracle. See
[provider fix](../../../08_tracking/bug/pure_simple_jit_provider_registers_no_runtime_symbols_2026-11-13.md).
Declare every import through `cl_declare_import_function`
(`cranelift_runtime_imports.spl`). In a JIT module it declares Foreign callees
with linkage 1 and everything else with linkage 5, and records refused names
in the ledger. `cranelift_jit_run_main` reports them by name before finalize:
`E-JIT-RUNTIME-EXTERN-UNBOUND`, `E-JIT-FOREIGN-EXTERN-UNBOUND` or
`E-JIT-LOWERING-IMPORT-UNBOUND`. A direct `cranelift_declare_function(..., IMPORT)`
skips the ledger, so the refusal surfaces only as `E-JIT-FINALIZE`.
Admission checks Cranelift types, not value representation (tagged versus raw,
boxed `text` versus (ptr, len)). `cranelift_runtime_import_seed_parity_spec.spl`
pins the adapter's runtime-import shims against the seed's `RuntimeFuncSpec`
table. `jit_runtime_extern_interpreter_parity_spec.spl` checks that JIT and
interpreter return the same values.

## Object -> SMF relocation mapping on aarch64 ELF (2026-11-13)

`compile -o x.smf` turns the Cranelift object into SMF relocations in
`linker/object_parser.rs::map_relocation_type`. `object` 0.36 classifies only
ABS/PREL/CALL26 for ELF AArch64 (CALL26 as `PltRelative`); everything else is
`Unknown` + `RelocationFlags::Elf`. Mapping only Mach-O flags left every ELF
ADRP/LO12/GOT reloc as `None` and CALL26 as x86 `Plt32`, so every SMF on
aarch64 Linux crashed (unpatched `adrp; ldr; blr` into its own code bytes).
aarch64 ELF is now mapped by `r_type` first and fails closed on anything the
loader cannot apply. Trap: ELF `r_type` numbers are per-machine; gate on
`obj_file.architecture()`. See
[bug](../../../08_tracking/bug/smf_aarch64_elf_relocations_dropped_2026-11-13.md).

Backend provider gate, receipt identity and backend contracts-as-data live in
`src/app/build/targets/` (#10181); `provider_entry` `.provider.sdn` + SVE/RVV VL
query merged in #10351 (review FAIL: provider gate self-attests; fix PR in
progress). Details: mission_critical_robustness feature note.

## 2026-11-23: seed Cranelift float call results are decoded at the producer

User functions return f64/f32 as raw bits in an i64 register. The caller's dest
vreg is typed f64 by `build_vreg_types`, and `decode_float_call_result`
(`codegen/instr/body.rs`) now bitcasts the i64 carrier back to f64 right after
the call (as `sync_vars_to_vregs` does for cross-block floats). Before this,
any consumer that picks float vs. int lowering from the Cranelift value type
broke on a direct call result: `floor_f64(x).to_i32()` gave 0, `.abs()`/
`.sqrt()` worked on the bits, and `.floor()`/`.max()` failed with
`function not found: f64.floor`. Trap: `simple test` runs spec bodies in the
interpreter, so a codegen regression spec must compile a child program
(`run` with `SIMPLE_EXECUTION_MODE` unset, and `native-build`). Also: the
in-process `JitCompiler` harness did not reproduce the free-function shape,
only `simple run` did. See
[bug](../../../08_tracking/bug/native_call_result_f64_to_int_conversion_bits_2026-11-23.md).

## 2026-11-24 — float -> int conversions saturate on every engine

`x as T`, `x.to_T()` and `to_int` on a float follow the interpreter's
`semantics::cast_float_to_numeric` (Rust `as`): truncate toward zero, saturate
to the target width, NaN -> 0. All three Cranelift lowerings (`basic_ops.rs`
cast, `methods.rs`, `closures_structs.rs`) call
`helpers::float_to_int_saturating`, which is `fcvt_to_*_sat.i64` + clamp +
`ireduce`. Do not bring back `fcvt_to_{sint,uint}` + `ireduce` for a user cast:
`ireduce` wraps (`70000.5.to_u16()` gave 4464), and plain `fcvt` traps (SIGILL)
on negative->unsigned, NaN, and out-of-i64 input. Integer-source narrowing
still wraps on every engine. Parity test (861 rows, every width, 5 receiver
shapes): `compiler/tests/float_to_int_saturating_cast_parity.rs`. Open: the
LLVM backend still emits `fptosi`/`fptoui`, and the compiled `[f64].sum()`
reads a boxed float as an int
([bug](../../../08_tracking/bug/compiled_float_array_sum_reads_boxed_float_as_int_2026-11-24.md)).
[Bug](../../../08_tracking/bug/compiled_float_to_narrow_uint_wraps_or_traps_vs_interpreter_saturates_2026-11-23.md).

## 2026-11-24 (2) — float sum typing, narrow-slot adapters, C rt_array_min

- `[f64]`/`[f32]` `.sum()` is typed F64 in HIR and unboxed as F64 in MIR. An I64 unbox of
  `rt_array_sum`'s boxed float read the heap handle as an int. Untyped mixed arrays still
  use I64 (open).
- `adapt_value_to_type`, the `calls.rs` argument adapt and the `body.rs` narrow return slot
  now call `float_to_int_saturating`; there is no trapping `fcvt_to_sint` left in instr/.
  Unit test: `codegen::instr::helpers::float_adapt_tests`.
- The C runtime has `rt_array_min` (twin of `rt_array_max`), so native-build of
  `[T].min()` links. Selfcheck: `src/runtime/test/rt_array_min_selfcheck.c`.
- Open: a float passed to an int-typed user parameter/return disagrees across engines
  ([bug](../../../08_tracking/bug/float_passed_to_int_typed_param_or_return_engines_disagree_2026-11-24.md)).

## 2026-11-26 — seed JIT binds every elf_utils name (jit-runtime-symbol-names lane)

- **Fix.** `JitCompiler::with_provider` adds an elf_utils `symbol_lookup_fn`, and `jit_import_resolves_without_dlsym` accepts every name that `elf_utils::resolve_runtime_symbol` defines. The import check now passes exactly the names the builder binds.
- **Names affected.** Before this, 81 declared `.spl` externs passed the check only through `dlsym`: 76 `rt_cranelift_*`, 3 `spl_cranelift_*_v2`, `spl_backend_plugin_run_v1` and `doctest_read_file`. On a seed without exported symbols, every call to one of them was spliced through the interpreter (`hybrid-interp-splice`).
- **Trap: `RUSTFLAGS` drops the dynamic exports.** Setting `RUSTFLAGS` in the env replaces the `.cargo/config.toml` rustflags, which carry `--export-dynamic`. An interactive-shell build (`RUSTFLAGS=-C link-arg=-fuse-ld=mold`) therefore has 0 dynamic symbols. Check with `nm -D --defined-only <seed> | grep -c ' T '`.
- **Scope.** The `cranelift_sffi` JIT modules keep their runtime-table-only contract: `register_seed_jit_runtime_symbols` is unchanged.
- **Test.** `elf_utils::tests::declared_externs_with_a_runtime_definition_resolve_for_the_jit_without_dlsym`.
- **Open.** The web catalog still splices 67 externs on both seeds. None of them is an elf_utils name: they are `rt_opengl_*`, `rt_oneapi_*`, `rt_intel_engine2d_*`, `rt_webgpu_*`, `rt_font_*`, `rt_fb_*`, `rt_bytes_alloc`, `spl_str_ptr`, `rt_text_count_codepoints_cached` and `rt_engine2d_blend_*`.

## 2026-11-29 Owner Target Architecture: Host-Static P3 & P4a -> P4b Backend Dynlibs (Landed macOS + Tiers 1–2)

**Landed baseline (`work/macos-spy-dynlib-unified-shs-ci-20261129`) & continuity rule:** `scripts/bootstrap/build-phase3-phase4.shs` (`#!/bin/sh`, `set -eu`, top-12 `PROTECTED BOOTSTRAP SCRIPT` banner), thin `.sh`/`.bat` wrappers sealed in `config/check/bootstrap_protected_scripts.sdn`, CI user-permission guard `scripts/check/check-protected-bootstrap-user-permission.shs` (`.github/workflows/{required-gates,bootstrap-scripts-contract}.yml` requiring `allow-protected-bootstrap-change` PR label or `ALLOW_PROTECTED_BOOTSTRAP_SCRIPT_EDIT=1`), and full macOS spy + `.dylib`. **Continuity:** any already-running bootstrap (e.g., active `mac_rc` Stage-4 build) finishes undisturbed first; Tier 1 changes apply when each platform begins its **next new bootstrap**.

1. **Phase 3 (`P3a -> P3b`) — `one-binary` Default + Spy-vs-Plain Debug (`G-P3-HOST-SPY`):**
   - `LINK_MODE` defaults to `one-binary` (`libsimple-primitive-<os>-<cpu>.a`, `--source src/compositions/backends_host_only`, zero optional `src/plugins` backends, `@when(arch = ...)` ISA gating in `native/mod.spl`). Builds in **spy debug** (`--profile=dev --debug --no-strip --xray`, `xray=1`) on spy-capable hosts (`darwin-{aarch64,x86_64}`, `linux-{x86_64,aarch64}-gnu`, `windows-x86_64`), and **plain debug** (`--profile=dev --debug --no-strip`, no `--xray`, `xray=0`) on platforms without spy yet.
2. **Phase 4a (`P4a`, FIRST in Phase 4, blocks `P4b`, `G-P4A-DYN-SPY-SANITY`):**
   - Runs `cli-debug-xray` -> `dynlib-backends-debug` -> `dynlib-backends-sanity` with `--xray` when spy-capable else plain debug (`--profile=dev --debug --no-strip`), forwarding `simple_backend_plugin_v1` via `spl_provider_*_v1` (`provider_entry_v1.c` <-> `provider_shim.spl`) and returning `SBP1` descriptor (`spl_backend_plugin_descriptor_v1`). Any mandatory failure blocks `P4b`.
3. **Phase 4b (`P4b`, SECOND in Phase 4, Gated on `P4a` PASS, `G-P4B-RELEASE-DYN`):**
   - Runs `cli-release` -> `dynlib-backends-release` -> Stage-5 essentials (`--profile=prod --release --strip`, zero `--xray`). `--path-check --phase=all` emits `actions=17` (non-Darwin) / `actions=19` (Darwin).
4. **Shipped macOS & Priority Tiers 1–2:**
   - **Shipped — macOS (`arm64`, `x86_64`):** `DarwinLlvmFlagGuardCandidate` (`observer_build_route_v1.spl`), `driver_xray_policy.spl` admission, `driver_xray_llvm_link.spl` + `driver_aot_native_output.spl` shared `.dylib` `--xray` linking, `xray_llvm_runtime_darwin.c` append-only segmented slot table + `_dyld_register_func_for_add_image` + `__simple_darwin_xray_host_edge_v1`, `XrayDarwinFlagLeafV1`, `XrayBackendV1.darwin*` (`xray_spy_v1.spl`), plus `codesign -s - --force`.
   - **Priority Tier 1 (next new bootstrap):**
     - **Linux `x86_64` & `aarch64` (`gnu`):** Complete `dynlib` backend plugins (`provider_entry_v1.c` `spl_provider_*_v1` + `SBP1` + per-backend `provider_entry.spl` + `plugin_search.spl` + lift Linux `shared == true` block + `dl_iterate_phdr` DSO spy in `xray_llvm_image_linux.c`) into `P3 -> P4a -> P4b`.
     - **Windows `aarch64` (`gnu` / `llvm-mingw` UCRT) + `x86_64` (`gnu`):** Complete `aarch64-pc-windows-gnu` primitive archive + `.dll` backend `dynlib` (`windows_abi: gnu` CRT isolation gate); plain debug (`xray=0`) on `windows-aarch64` until ARM64 spy lands.
     - **SimpleOS Complete + SMF `dynload` (`x86_64`, `aarch64`, `riscv64`):** Complete `P3 -> P4` using **SMF (role-2 library envelope) dynamic loading** (`simpleos_smf_dynload.spl`, `loader_api.spl` `loader_dynopen_smf_library_bytes_for_arch`/`loader_dynsym`/`loader_dynclose`, `dynsmf_session.spl`, `dynsmf_component_bridge.spl`, `smf_enums.spl`) in plain debug (`xray=0`) until `bm_spy_emitter` lowering lands.
   - **Priority Tier 2 (deferred after Tier 1):** Linux `musl`, Windows `aarch64` `msvc`, BSD (`FreeBSD`/`OpenBSD`/`NetBSD` W^X `xray_llvm_runtime_bsd.c`), and `linux-riscv64` — run plain debug (`--profile=dev --debug --no-strip`, no `--xray`).
5. **Cross-References & SSpec Gates:**
   - Detail design: `doc/05_design/compiler/backend_dynamic_plugin_build_groups.md` (§§9–10)
   - Master plan: `doc/03_plan/compiler/phase3_first_dynlib_architecture_bootstrap_2026-11-18.md` (§§20–21)
   - System test plan: `doc/03_plan/sys_test/backend_host_static_and_dynlib_per_platform.md`
   - System specs: `test/03_system/app/compiler/feature/backend_host_static_dynlib_{common,linux,windows,macos,bsd,simpleos}_spec.spl`

## 2026-12-01 — seed JIT sandbox (`rt_jit_sandbox_*`)

Seed-only externs for compiling page-script source in process:
`src/compiler_rust/compiler/src/interpreter_extern/jit_sandbox_native.rs`
(policy, marshalling, externs), `codegen/jit_sandbox.rs` (lowering helpers and
the budget cell), `compiler/csrc/jit_sandbox_trampoline.c` (entry and non-local
exit). Consumer design: `doc/05_design/ui/web/simple_page_script_shared_execution.md`.
Spec: `test/01_unit/lib/nogc_sync_mut/jit/jit_sandbox_seed_spec.spl` (fails on
any seed older than this change, so the merge and a seed swap go together).

How it is wired, and the traps:

- **Opt-in per function.** `CodegenBackend.sandbox_state_addr` marks every
  function AFTER inlining and cold outlining with the attribute
  `__jit_sandbox_state=<addr>`; `compile_function_body`, `compile_binop` and
  the trap sites read it. Nothing else sets it, so `simple run`, AOT and
  `rt_jit_*` lowering are unchanged. Mark after the MIR transforms, or an
  outlined helper escapes the fuel checks.
- **Imports fail closed at link level.** `JitCompiler::new_sandboxed` registers
  only allowed runtime symbols and host thunks, then a lookup function that
  answers every other name with a stub that leaves the sandbox. The codegen
  "root" imports (`runtime_symbol_is_codegen_root`) are declared whether or not
  the MIR names them, so a compile-time name check alone cannot see them:
  `print` links and then traps with status 7.
- **A declared `extern fn` must be named by the host.** The language runtime
  subset (`LANGUAGE_RUNTIME`, 273 reviewed names) is for codegen's own calls.
  Letting source declare one would hand it `rt_alloc` or `rt_cstring_to_text`
  with its own arguments.
- **`rt_panic`, `rt_function_not_found`, `rt_method_not_found` and
  `rt_value_not_callable` end the process.** A sandboxed module links a
  replacement that returns status 6.
- **Non-local exit is `_setjmp`/`_longjmp` in C**, not a signal handler and
  not Rust `setjmp`. clang has no `__builtin_setjmp` on aarch64. The frames
  skipped are Cranelift frames; a Rust runtime frame between two compiled
  frames (a closure called by `rt_array_map`) is skipped too and leaks what it
  owned.
- **Fuel is a memory cell at a baked address.** A load-decrement-store per
  loop iteration is a loop-carried dependency through memory, so a function
  with no call-capable instruction keeps the fuel in a register and only
  stores it (`fuel_in_register`). Function entries always use the cell.
- **`rt_pool_safepoint` is stripped** from sandboxed loops; the fuel tick is
  the per-back-edge check.
- **Heap guard lives in the tracking allocator** (`mem_trace.rs`,
  `sandbox_guard_set`). It unwinds from inside `alloc` before the inner
  allocator runs, only for requests of 64 KiB or more, only while compiled
  code runs (disarmed around host functions). Cargo tests cannot reach it:
  `TrackingAlloc` is the global allocator of the driver binary only.
- **Host functions resolve by name in the calling interpreter's function
  table.** Under the spec runner that is the spec's own functions. Host code
  compiled by the hybrid JIT (`simple run`) reaches the extern through the
  interpreter splice with an empty table, and the call returns status 8.

Added after review (same PR):

- **Trust input.** `rt_jit_sandbox_compile(handle, source, trust)` refuses
  `"hostile_page"` and any unknown value. Only `"trusted_bundle"` compiles
  until TODO 588 and 589 close, so no consumer can admit hostile source
  through the extern by accident.
- **Process-ending runtime sites.** `"ab".repeat(1 << 62)` reached
  `std::process::exit(70)`. Every `exit`/`abort` in the runtime value code
  (21 sites) now calls `sandbox_exit::before_fatal()` first; the compiler's
  hook leaves the sandbox with status 6 when compiled code is running on the
  thread. A Rust `panic!` inside a runtime function still aborts.
- **Fault guard** (`jit_sandbox_trampoline.c`): SIGSEGV/SIGBUS on an armed
  thread `_longjmp` to the innermost entry, status 5 when the fault address
  is at the thread's stack guard and 6 otherwise. This is what stops runtime
  recursion on guest data (formatting a 400,000-deep nested array) and a
  faulting dereference. `SA_NODEFER` is required because `_longjmp` restores
  no signal mask. The thread is armed only while compiled code (or the
  sandbox compile) runs; host functions run disarmed. An unarmed thread gets
  the previous handler, so `mem_guard.rs` and Rust's own overflow report
  still work.
- **Compile** runs below the same guard and without the instance lock (a
  trap would never release it), and refuses source over 256 KiB.
- **Deadline at runtime-call boundaries.** Allow-listed runtime functions
  with an integer-only ABI of at most six parameters are linked through
  `runtime_thunk`, which reads `CNTVCT_EL0` (aarch64; `Instant` elsewhere)
  when the call returns. Fuel alone never saw 400 calls of `contains` on
  64 MB.
- **Memory is charged for the lifetime of the instance and of the process.**
  The seed runtime never frees what a task allocated, not even at
  `cleanup`, so a per-task budget let 30 tasks of 64 MB reach 4 GB.
  `rt_jit_sandbox_set_process_memory` sets the process cap (default 1 GiB).
- The stack limit fails closed where the thread's stack floor is unknown
  (only Linux and macOS report it).

Added in the second round (same PR, 2026-12-02):

- **Type guard** (`hir/analysis/sandbox_type_guard.rs`, sandbox compile
  only): a value may not enter a slot of another representation (an integer
  or `any` into a struct, text, array, dict, tuple, enum, optional or
  function slot; a struct into another struct). The forges in
  `jit_sandbox_native_tests.rs::FORGES` are compile errors.
- **Guest-sized allocations are memory traps (status 3).** `[0; 1 << 62]`
  wrapped `cap * 8` to a short buffer and filled past it (heap corruption,
  then SIGSEGV that the fault guard could not contain). `array_data_layout`,
  the byte-array layout and `alloc_runtime_string` now go through
  `sandbox_exit::checked_layout`, which calls `before_fatal_memory()`; the
  `str.repeat` overflow does the same. Sizes that fit `isize` are stopped by
  the heap guard before the allocator runs.
- **Results are copied with a depth bound.** `runtime_to_value` ran after
  `enter` returned, outside the fault guard, so returning a 400,000-deep
  `any` aborted the host. `runtime_bridge::runtime_to_value_bounded` stops at
  1024 levels; the call returns status 5 ("result nests deeper than 1024
  levels"). Host-function arguments use the same bound.
- **The deadline is read inside long runtime calls.** `runtime_thunk` checks
  before the call as well as after. Runtime code whose cost is not one pass
  over the memory budget polls `sandbox_exit::poll()` while the thread runs
  sandboxed code (`set_thread_armed`, toggled by `enter_compiled` /
  `suspend_compiled` / `leave_compiled`): `value_eq` / `value_compare` charge
  the bytes (texts) or elements (arrays) they compare through
  `sandbox_exit::charge` and poll every `POLL_WORK` (1M) units, so millions
  of mid-sized comparisons in one `contains` stop too; each element of
  `rt_array_unique`, every
  4096 comparisons of `rt_array_sort` / `sorted` / `rt_string_sorted` (a
  polled `sort_by` replaces the unpolled kernels only while armed), and
  every 4096 rounds of the `repeat` loop. A poll site must hold no lock.
  Allow-listed functions the thunk cannot carry (no `RUNTIME_FUNCS` entry or
  a float ABI) get no boundary check; their list is pinned by
  `runtime_functions_linked_without_the_deadline_thunk`.
- **The heap guard does not raise while `track_transient_heap` grows its
  owner** (`sandbox_exit::hold_raise_if_armed`): leaving from inside that
  growth would keep the session `RefCell` borrowed. The per-slice check
  still sees the growth.
- **Cleanup frees the instance's objects.** Each instance owns a
  `SandboxHeap` (a session heap with `alloc_depth` 1, `collections.rs`),
  installed as the thread's session heap for the whole `invoke` (staged text
  arguments included) and swapped back to the host's around every host
  function; a nested `invoke` of the same instance finds it in `inner.heap`.
  `rt_jit_sandbox_cleanup` frees it in one sweep (shared strings and pinned
  closures excluded, as `rt_session_heap_end`) and returns the freed bytes,
  at most what the instance was charged, to the process budget. Thirty
  create / 64 MiB / cleanup rounds now all succeed under a 512 MiB cap.

Added in the third round (re-review FIX-FIRST, 2026-12-02):

- **A Rust panic in sandboxed code is status 6, not a host abort.** A panic
  in a runtime function cannot unwind through its `extern "C"` edge; Rust
  calls `abort()` there. `jit_sandbox::install_panic_hook` (chained before
  the driver's hook) only records the message and marks the thread
  (`spl_jit_sandbox_set_panic_pending`) while the thread is armed and a
  sandbox entry is live, then *returns*. Leaving from inside the hook is
  wrong: std holds its hook lock while a hook runs, so a longjmp there left
  it read-locked and the next `set_hook` (libtest's, at exit) blocked
  forever. The `abort()` that follows raises SIGABRT, and
  `spl_sandbox_abort` (csrc/jit_sandbox_trampoline.c) leaves the innermost
  entry with status 6; with no panic pending it forwards to the previous
  handler. `invoke` poisons the instance ("runtime panic in compiled code:
  <message>"); a compiler panic is a compile error. The compiler runs armed
  (`run_guarded`), and a trap restores the `hold_raise` depth the exit
  skipped. Pinned by `a_runtime_panic_is_a_code_trap_and_the_host_survives`
  (two panics on one thread, then host `catch_unwind` and a fresh module
  still work) and `a_compiler_panic_is_an_error_and_the_host_survives`.
  Traps: std still prints "thread caused non-unwinding panic. aborting."
  before the exit; the thread's panic count stays raised
  (`std::thread::panicking()` is true on it); Windows has no SIGABRT exit.
- **Sorting tagged values no longer panics.** `rt_sorted_value_cmp` is not a
  total order on purpose (NaN and values of different kinds compare equal,
  as in the C runtime, pinned by
  `test_array_sorted_text_mixed_pairs_preserve_existing_ordering`), and
  `slice::sort_by` panics on such an order. `stable_merge_sort` is the Rust
  twin of C's bottom-up merge in `rt_array_sorted`, so the order matches C
  and no input panics. Do not make the comparator total to fix a panic: that
  breaks Rust / C parity. `rt_string_split` and `rt_string_split_limit` cut
  at byte offsets: a byte-sliced delimiter can end inside a UTF-8 character.
- **Type guard, more doors closed:** a heap value may not enter a scalar
  slot (`val a: i64 = q` leaked the address); a method on an enum receiver
  checks its arguments like a struct method; a module method called on a
  receiver of unknown type is refused; arrays and dicts of scalars check
  their arguments too. New forges: `heap to scalar`, `enum method read`,
  `enum method write`, `leak and peek`, `heap into a scalar array`,
  `heap cast to scalar`, `method through any`.
  A method of a type the module does not declare (`impl i64:`,
  `impl text:`) is refused (`method on i64`, `method on text`). Scalar
  element containers check only the storing methods (`push`, `insert`,
  `set`, ...): `[1, 2].join(",")` and a closure result pushed to `[i64]`
  stay admitted (corpus `cjoin`, `cpush`, `cmap`).
- **Packed `[f64]` (release/1.0.0) in the sandbox.** New codegen runtime
  symbols must be added to `LANGUAGE_RUNTIME` in `jit_sandbox_native.rs`
  (and a float-ABI one to `REVIEWED` in
  `runtime_functions_linked_without_the_deadline_thunk`), or every module
  using them fails to compile in the sandbox: the release merge did exactly
  that to every `[f64]` program. New runtime exit sites must call
  `sandbox_exit::before_fatal()` (`typed_f64_store_type_trap` did not). The
  packed-`[f64]` branch of `rt_array_sort` polls while armed
  (`a_long_packed_f64_sort_stops_at_the_deadline`).
- **Packed `[f64]` vs other array kinds (2026-12-02).** Every inlined
  Cranelift typed-word writer (`[u32]`/`[u64]` set, push, known-slot store)
  branches cold to `rt_typed_f64_store_type_trap` on flag 0x80 through
  `trap_typed_word_store_into_packed_f64`; add that call to any new inline
  word writer. `+` of packed f64 with another kind boxes both sides in both
  runtimes; extending a `[u64]` from a packed f64 traps (both runtimes, exit
  70). Seed `insert` converts an int literal into a `[f64]` like push/index
  store. Plan: `doc/03_plan/compiler/native_codegen/unboxed_f64_array_storage.md` § 9-10.

- **Enum identity on a match.** `rt_enum_check_variant(v, id, disc)` with
  `id == 0` compares the index only. Lowering takes `id` from the SUBJECT's
  static type, so a match on `any` passes 0 and a `B.Num(..)` value matched
  `case A.Hold(b)`, binding B's payload as A's; with the `any` address leak
  that was arbitrary read and write. The guard refuses an id-0 variant test
  whose subject is not statically an enum (`enum confusion`,
  `enum confusion read`, `enum confusion write`). Do not "fix" it by taking
  the id from the pattern: co-compiled enums carry their flattened owner
  name's id and the bare pattern name would miss them
  (`enum_runtime_id_for_slot_pattern`).

Open, measured on the seed built from this change:

- Hostile trust stays refused: the type guard closes the forges it knows,
  but `val` reassignment, `i64 == text`, a non-bool condition and an
  untyped value (`any`, a closure result) entering a scalar slot still
  compile (TODO 589; the last discloses an address laundered through
  `any`, pinned in `type_checker_runs_and_its_known_gaps_are_pinned`), and
  the guard has not been fuzzed.
- Trust is a caller-chosen string. Nothing under `src/` calls
  `rt_jit_sandbox_*` yet; the wrapper that does must derive trust from
  provenance, never from page text.
- A trap that skips a Rust frame (the heap guard inside `alloc`, a fault,
  fatal or poll hook inside a runtime function, a trap in a closure called by
  `rt_array_map`, a compiler cut off by the stack guard) leaks what that
  frame owned, and a `Mutex` guard or `RefCell` borrow it held stays taken
  for the process. Poll sites hold none; the rest is not audited. A
  contained panic is the same: under `panic=unwind` a `Mutex` its frame held
  is poisoned, under `panic=abort` it stays locked (not demonstrated in the
  binary: no reachable panic in an allow-listed function is known).
- A runtime call linear in its input still runs to completion past the
  deadline: `replace` on a 64 MiB text returned status 2 after 129 ms
  against a 20 ms deadline.
- 28 runtime text functions view text bytes as `str` without validation;
  a byte-sliced text is not UTF-8, so that is undefined behaviour, bounded
  only by the panic and fault exits. `"héllo".slice(2,3).chars()` loops
  allocating to the memory budget (TODO 705).
- Objects allocated outside `track_transient_heap` (and code pages) are not
  freed at cleanup; the refund is measured, so they stay charged.
- The compile-time stack overflow (a 60,000-term chain) is stopped by the
  guard page, not by a depth bound.
- Function-entry fuel misses the 5 percent overhead target on call-heavy
  recursion (see the PR for the table).
- No f64 or function values across the boundary; at most 6 arguments and 64
  host functions per module.
- Windows and non-aarch64 hosts are unbuilt and untested. There is no fault
  guard on Windows, and the stack limit refuses every call there.

## Shared hotspot / JIT execution service (2026-12-01, design only)

Design: `doc/05_design/compiler/jit/shared_hotspot_execution_service.md`.
Nothing in it is implemented yet. Pointers that save a search:

- Stateful owner of tiering is `src/compiler/95.interp/execution`
  (`tiered_jit.spl` planner structs, `tiered_jit_manager.spl:65`
  `TieredJitManager`). Two other managers exist
  (`src/lib/nogc_sync_mut/jit/tiered_jit.spl:86`,
  `src/lib/common/js/engine/jit.spl:21`); do not add a fourth.
- `JitTier.Fast` is the top tier that really runs: no Tier-2 compiler exists
  (`_promote_slot` in `tiered_jit_manager.spl`). `safe_deopt` is gone (TODO 661);
  the unit's `RecoveryCapability` decides; no OSR, frame-state or stack-map code exists.
- Seed JIT externs are `rt_jit_*` in
  `src/compiler_rust/compiler/src/interpreter_extern/jit_native.rs`. The only
  compile entry is `rt_jit_compile_source` (`:128`): parse -> HIR -> MIR ->
  `compile_module`. Calls are by name string and `i64` only. `MirModule` has no
  serialized form, so the IR entry is a new validated container (JIR v1, design
  §8), not a `MirModule` dump.
- `src/app/io/jit_sffi.spl` has no externs; it is a soft interpreter fallback
  and `rt_exec_manager_compile_mir` (`:357`) refuses serialized MIR.
- Publish code through the loader's existing mechanisms, not a new one:
  `src/compiler/99.loader/joinpoint_slots.spl` (`patch_cell` `:289`,
  `drain_retired` `:321`), `hot_swap_pin.spl` (`hot_swap_try` `:126`),
  `smf_mmap_native.spl` (RW -> RX, icache flush). `rt_mmap_raw` refuses W+X.
- "Compiled" is not "entered" (owner decision D14): report evidence level E0-E3
  (design §9) with any native-tier claim.

## 2026-12-04 — pure-Simple interpreter: unbound extern is an error, not nil

Owner decision 2026-12-04. `call_hir_function`
(`src/compiler/70.backend/backend/interpreter_calls.spl`) routes an
`fn_.is_extern` call to `interpreter_run_abi_typed`; when that has no binding it
used to fall through to the extern's empty body and return `Value.Nil`
(`unregistered_extern_silent_nil` class). It now returns
`Err(runtime_error("unbound extern function: <name> (no runtime binding)"))`.
Externs never carry a Simple body (both parsers and `convert_decl_extern_fn`
build an empty block; the `@extern` decorator does not set `is_extern`), so no
body path is lost. When the symbol lookup misses, the ABI table is still tried
with owner `""` — many bindings match by name only. Spec:
`test/01_unit/compiler/backend/interpreter_unbound_extern_error_spec.spl`.
Fix for a newly surfaced error: bind the extern in `interpreter_run_abi.spl`
(pass-through to the std raw facade, pattern `interpreter_io_runtime_abi`),
never restore the nil fall-through.

## 2026-12-05 — interpreter extern owner is a source PATH, not a module name

`call_hir_function` hands `interpreter_run_abi` the extern's
`HirSymbol.defining_module`, which HIR lowering fills from `module_filename`:
the declaring file's path (`src/lib/common/text_bytes.spl`, or an absolute
workspace path). Module-gated ABI arms compare dotted names, so before
`interpreter_abi_owner_module` (folds `.spl` owners through
`hir_symbol_owner_module`) every gated arm missed. That was nil on the P4
interpreter (N1 `rt_bytes_to_text`, N3 `invalid operands for + at :0:0`) and an
unbound-extern error after 61005e7ef69. Trap: specs that call
`interpreter_run_abi` with a hand-typed dotted owner prove nothing about the
live path. Use the path spelling, as in
`test/01_unit/compiler/backend/interpreter_abi_path_owner_spec.spl`. The Rust
seed does not run this dispatch, so a seed control does not rule it out.
To see the real owner, use gdb with a breakpoint on
`compiler.backend.interpreter_run_abi.interpreter_run_abi` and
`write(1, rt_string_data($x1), rt_string_len($x1))`.

## Seed JIT closure calls: f64 boxing and the raw fast path (2026-12-09)

Every seed-JIT indirect call enters a closure through `L$boxed`
(`codegen/closure_boxed_entry.rs`, all-`RuntimeValue` ABI). So an f64
argument or result costs one `rt_value_float` `HeapFloat` per crossing (measured: +2 live
HeapFloat per call, none freed during the run). For example,
`var f: fn(f64) -> f64` called 1e7 times took 6.1 s and 640 MB, while the
same i64 loop took 0.15 s and 30 MB. `compile_indirect_call`
(`codegen/instr/closures_structs.rs`) now compares `rt_closure_func_ptr`
with the `L$boxed` address of each lambda this function creates with EXACTLY
the call's f64/i64, f64-crossing signature (`float_closure_creates`, at
most 4). On a match it calls the body `L` raw; otherwise it takes the boxed
door. Measured after the fix: 0.12 s and 29.5 MB, flat in N.

Traps:
- A static `fn(f64)` slot does not prove the body was compiled with f64.
  An open lambda can sit in a typed slot (#15600), so only a pointer match
  may pick the raw ABI.
- The inliner (`mir_inline.rs`) substitutes captures by `Copy` of the
  parent's i64-typed capture load. A float read of a capture then reached
  float math as an integer: `\x: x * k` with `k = 0.5` returned
  0.2 * bits(0.5) = 9.2e17. Lambdas whose body reads a capture as f32/f64
  are therefore not inlined; they stay a direct call.
- An unannotated lambda local (`var f = \x: x - k`) is `any`. MIR itself boxes
  three floats per call: the argument, the `k` operand box for `rt_any_sub`,
  and the `rt_any_*` result. See
  `doc/08_tracking/bug/jit_open_lambda_local_f64_boxes_per_call_2026-12-09.md`.
  Todo 1124 (2026-12-09) now frees all three without a raw path:
  - lambda lowering records `mir::LambdaBoundaryFacts` per lambda in
    `MirFunction::lambda_boundary_facts`: an f64 parameter, or an `any`
    parameter whose every mention is a direct operand of `+ - * / %` or
    `< > <= >=` against a number/`any`, is "consumed"; an f64 result, or an
    `any` body whose every result leaf is such arithmetic, is "fresh".
  - the facts travel WITH the closure: `compile_closure_create` stamps
    `LambdaBoundaryFacts::encode()` (16 bits: consumed mask bits 0..10,
    arity+1 in bits 11..14, fresh result bit 15; 0 = nothing known) via
    `rt_closure_set_boundary_facts`, only for a closure over `L$boxed`. A
    named fn value (`GlobalLoad` of `F$boxed`) gets the thunk's own facts
    (f32/f64 param consumed, f32/f64 result fresh), recorded by
    `closure_boxed_entry::record_named_fn_value_facts`. Rust keeps the word in
    `RuntimeClosure.reserved`, C in `RtCoreClosure.reserved[2]`.
  - the boxed door (`compile_indirect_call`) frees a box it owns (its own
    `rt_value_float`, or a MIR `BoxFloat` read only by this call in this block)
    via `rt_float_release_fresh` when the callee closure's word
    (`rt_closure_boundary_facts`) has the call's arity and the position's
    consumed bit -- whoever created the closure (param, struct field,
    factory). A fresh `any` result read only by the next `UnboxFloat` is
    freed by that decode (`InstrContext::closure_result_release`). Gated by
    `MirFunction::closure_box_releases` (off in the JIT sandbox, whose
    allow-list has neither helper).
  - `lower_binary_expr` frees the `BoxFloat` of the concrete f64 side right
    after the mixed `rt_any_*` helper; no `rt_any_*` keeps an operand.
  - (2026-12-10) module-level `val G = F` closures get the thunk's facts in
    `generate_module_init` (`global_init_function_facts`), and imported fn
    values get them from their value type (`fn_value_thunk_facts`).
  - (2026-12-10) runtime callers read the facts too: `rt_array_map` /
    `filter` / `find` / `each` / `reduce` / `any` / `all` free the element
    box `rt_array_get` made for a packed `[f64]` (decided PER element: a
    tagged array hands out its own boxes), a fresh verdict, a fresh mapped
    value pushed into a packed result, and a fresh intermediate `reduce`
    accumulator (never `init`, never the answer). Layout constants live in
    the runtime (`objects::CLOSURE_FACTS_*`); `LambdaBoundaryFacts` reuses
    them. `ClosureCallFacts` is the runtime reader.
  - (2026-12-10) closure OBJECTS: `closures_structs::dead_closures_by_block`
    proves a `ClosureCreate` dead at the end of its block (value only called
    -- `IndirectCall` callee or the body's own direct `Call` with it as ctx
    -- directly or through one local slot whose every access is in that
    block, every load after a store). `body.rs` then emits
    `rt_closure_release_fresh` (refuses pinned closures and live
    transient/session scopes; C twin in `runtime_native.c`), guarded by
    `rt_closure_unscoped` taken RIGHT AFTER creation. Trap: a scope-owned
    closure can be freed by a scope end mid-block and its address reused by
    an escaping closure; a release-time check sees a valid unscoped closure
    and frees the wrong object. Ownership must be decided at creation.
  - (2026-12-11, todo 1125) STRINGS, same trap: `mir::string_release_owner`
    (last MIR pass of the JIT lane) rewrites every `Drop { STRING }` into
    `rt_string_release_fresh(v, rt_string_unscoped(v))`, the answer asked
    right after `v` is made and carried through a companion `i64` local for
    local reads. MIR tests that count string releases must use
    `string_release_owner::released_string`, not `Drop { STRING }`.
  - Still leaking: an untyped lambda reached by its body's direct `Call`
    (`val f = \x: x + k; f(1.0)`: the `BoxFloat` argument, the `any` result
    and the `rt_any_add` result -- the direct-Call path applies no facts),
    an LLVM-built closure, >11 params, a closure passed to a
    runtime helper (`a.any(\x: ..)` in a loop: the closure object itself),
    and the raw fast-path direct blocks of `compile_indirect_call` (a
    call-owned MIR `BoxFloat` argument). `rt_float_release_fresh`,
    `rt_closure_set_boundary_facts`, `rt_closure_boundary_facts` and
    `rt_closure_release_fresh` must be codegen roots
    (`common_backend::runtime_symbol_is_codegen_root`) or the JIT drops the
    module with "missing runtime fn". Pinned by
    `compiler/tests/closure_boundary_box_release.rs`.

Pinned by `compiler/tests/f64_lambda_call_no_box.rs`
(`rt_heap_live_count_by_kind(Float)` delta, plus interpreter/JIT parity over
NaN, -0.0, inf and 0.1).

## Seed LLVM `Array.get` index ABI (2026-12-09)

- `rt_get` takes a TAGGED index (`(idx & 7) == INT`, `idx >> 3`) in both
  runtimes; `rt_at` / `rt_array_at` take a RAW i64. A raw index into `rt_get`
  shows up as "index 0 works, 1..7 are None, 8 reads element 1".
- LLVM `build_vreg_types` (`codegen/llvm/functions.rs`) is NOT Cranelift's
  map: runtime-call results such as `rt_array_len` / `rt_typed_words_i64_at`
  stay untyped and `BoxInt` dests are typed I64. Do not fix an ABI mismatch with
  a static-int boxing gate on LLVM. It missed `xs.get(xs.len() - 1)`. Route to
  the raw-index entry instead. Statically-Array `get` goes to `rt_at` through
  `llvm_get_owner_is_array`; a runtime name added to a qualified redirect table
  also needs a `qualified_runtime_arity` row, or the call falls through to an
  undefined `@Owner.method`.
- Evidence and the remaining erased-receiver gap:
  `doc/08_tracking/bug/seed_native_text_array_get_index1_none_2026-12-09.md`.

## Array / erased `get` index: raw vs tagged is decided in MIR, not by vreg maps (2026-12-09)

- `rt_get` reads a TAGGED index and `rt_at` a RAW one. A raw 8 sent to
  `rt_get` reads element 1, 1..7 answer None, and 16 reads element 2. A
  tagged 8 sent to `rt_at` reads 64, which is None.
- **Trap: backend vreg maps are lossy.** `build_vreg_types` in Cranelift
  (`codegen/instr/body.rs`) and LLVM (`codegen/llvm/functions.rs`) leaves
  many raw-int producers untyped: user and trait method returns, imported
  function returns, and runtime-call results. Also, an untyped value is not
  always tagged, and a raw value is not always typed. Each attempt to gate
  `rt_at`/`rt_get` or the index box on those maps found another hole
  (`ts.get(c.at())`, `lib_eight()`, `n.max(3)`).
- **Rule:** decide in MIR lowering from the HIR type
  (`lower_method_call_expr_with_generics`, `mir/lower/lowering_expr_method.rs`):
  - array receiver with an int index: `Call rt_at`;
  - array receiver with any other index: `Call rt_get`, index as-is;
  - array `contains` with an int needle: `Call rt_contains`, needle boxed;
  - erased (`ANY`) receiver: `Call rt_get`, with the index boxed by
    `box_runtime_key_by_hir_type` (int boxed, float raw). This happens ONLY in
    the dynamic-dispatch fallback: a trait-bounded generic or a trait-typed
    param also lowers to `ANY`, and deciding before trait dispatch broke them.

  The backends map those calls as-is. Test at MIR level:
  `mir/lower/tests/get_index_decided_in_mir.rs`.
- Integer `n.max(k)` / `min` / `clamp` decode an untyped argument
  (`coerce_args_for_param_slots`) before the raw compare.
- The default `run` lane is the Cranelift JIT. Check
  `SIMPLE_ENGINE_RECEIPT=1` (`engine=cranelift-jit ... demoted=no`) before you
  blame the interpreter; `SIMPLE_EXECUTION_MODE=interpret` is the real
  interpreter.
- Records: `doc/08_tracking/bug/cranelift_inline_text_len_array_get_raw_index_2026-12-09.md`,
  `doc/08_tracking/bug/llvm_array_get_untyped_index_tagged_into_rt_at_2026-12-09.md`.


## 2026-12-09 — seed LLVM float -> int converts the value (saturating)

Closes the "LLVM backend still emits `fptosi`/`fptoui`" item of 2026-11-24.
On a seed built `--features llvm`, `8.7.to_int()`, `8.7 as i64`, `as i32` and
`as u8` all returned the IEEE bits (4621087282649523814): the method arm
(`llvm/functions.rs` `MethodCallStatic`, and its `emitter.rs` twin) reshaped a
float through `rt_to_int_dynamic` (identity) or `coerce_value_to_type`'s
f64 -> i64 ABI bitcast, and `compile_cast` had no float -> int arm at all.

- One helper, `LlvmBackend::compile_float_to_int` (`llvm/functions/casts.rs`):
  `llvm.fpto{s,u}i.sat.iN.fM` at the target width, then sext/zext to the
  runtime int width. Never plain `fptosi` (poison on NaN/out-of-range; aarch64
  `fcvtzs` hides it, x86_64 does not), never `coerce_value_to_type` (its
  f64 <-> i64 arms are deliberate ABI bitcasts).
- The decision is MIR's HIR fact: `Cast.from_ty` F32/F64, or the `f64.`/`f32.`
  owner MIR writes into `func_name` (`float_receiver_owner`). A FloatValue
  receiver is also a real float. An i64 carrier of an F64 value is its bits and
  is bitcast back first.
- Test: `casts.rs` `llvm_f64_to_int_cast_and_methods_convert_the_value` (JIT,
  9 forms x 11 inputs vs Rust `as`); native matrix
  `test/fixtures/native/f64_to_int_matrix/` + `compiler/tests/f64_to_int_matrix_engines.rs`.
- Still open on LLVM (not casts): an `f32` parameter arrives as garbage
  (fixed 2026-12-09, below); an
  untyped param holding a float reads garbage; `\y: y.to_int()` links to a
  missing `to_int_any_opt`; `(-8).to_i32()` on an INT receiver prints
  4294967288 (zero-extended i32).
- Record: `doc/08_tracking/bug/llvm_f64_to_int_returns_ieee_bits_2026-12-09.md`.
- Follow-up (same lane): `compile_binop`'s mixed int/float arm did integer
  math (`5 * 2.5` = 10) and left an int word in an f64 slot. It now promotes
  the int operand (sitofp, uitofp when unsigned/bool, bitcast when MIR types it
  f32/f64) for `+ - * / % **` and orderings; `==`/`!=` stay on `rt_native_eq`
  (lanes disagree on `5 == 5.0`). Test:
  `llvm_mixed_int_float_binop_promotes_before_conversion`.
- Trap: the LLVM vreg type map (`build_vreg_types` -> `binop_result_type`,
  `llvm/functions.rs`) types a binop as its LEFT operand, like HIR. Any op the
  emitter computes in a different type than the left operand must be typed
  there too, or its result is stored in the wrong slot type and the next op
  misreads it. Int-left mixed `+ - * / % **` now types as the float operand
  (`w * s + 1.0` was 4609434218613702656.0). Test:
  `llvm_int_left_mixed_binop_result_feeds_the_next_float_op`.
- Fixed 2026-12-09 (section below): integer `a ** b` on LLVM returned `a`.

## 2026-12-09 — seed LLVM integer `**`, lossless float box, f32 word ABI

- Integer `**`: `LlvmBackend::build_int_pow` (`llvm/instructions.rs`) inlines
  exponentiation by squaring (phi loop, wrapping `mul`). Matches the
  interpreter's `wrapping_pow` and Cranelift's `imul` loop modulo 2^64; an
  exponent <= 0 gives 1 like Cranelift (interpreter errors,
  `semantics::int_pow` gives 0 — recorded, not unified). No narrowing: no lane
  narrows `**` on i32. Test: `llvm_integer_pow_squares_and_wraps` (JIT).
- Float box: the 64-bit `build_box_float_value` inlined
  `(bits >> 3) << 3 | TAG_FLOAT` (lossy: `0.1 + 0.2` printed
  0.2999999999999998, `2 ** 0.5` 1.414213562373094 — float pow itself was
  right). Box/unbox now call `rt_value_float` / `rt_value_as_float` like
  Cranelift. Trap: `build_vreg_types` typed the `BoxFloat` dest F64, so the
  box word spilled as a double and an `any` closure argument boxed it again;
  it is ANY now, like `BoxInt`.
- f32 word ABI: every LLVM param/return is a 64-bit word; a float in a word is
  the f64-widened bits. `coerce_value_to_type` f32 -> i64 = fpext + bitcast;
  decoding needs the MIR type, so `f32_word_to_float` runs at the f32 param
  entry, the f32-typed vreg spill (call results) and an f32 lambda capture.
  Do not change the generic int -> f32 `sitofp` arm: `val g: f32 = 2` and
  `P(f: 2)` use it. `field_slot_type` (`functions/objects.rs`) is the one
  store/load type for StructInit, FieldSet and FieldGet.
  Tests: `llvm_f32_param_and_return_carry_the_value` (JIT),
  `llvm_f32_field_store_matches_its_load_width`.
  Trap: every producer of an f32 vreg must yield a float, never an integer
  value — `compile_cast` int -> F32 now emits sitofp/uitofp to `float`
  (it returned the integer and the f32 spill read it as bits: `7 as f32` = 0).
- Native matrix `test/fixtures/native/pow_f32_matrix/` +
  `compiler/tests/pow_f32_matrix_engines.rs`: 4 lanes byte-identical.
- Open (both native backends): an f32-RETURNING lambda is declared I64 by
  `lambda_outlined_return_type` (closure ABI carries only I64/F64).
- Records: `doc/08_tracking/bug/llvm_integer_pow_returns_base_2026-12-09.md`,
  `doc/08_tracking/bug/llvm_f32_param_field_garbage_2026-12-09.md`.

## 2026-12-12 — compat SMF loader: Local relocation targets keyed by symbol index

`src/compiler/99.loader/module_loader_compat.spl` resolves a relocation by the
symbol-table index it names, never by name alone:

- A **Local** target resolves only through `local_addrs` (keyed by table index;
  segment-mapper bind key `{path}#local:{index}:{name}`). Two same-named Locals
  each get their own address; GotRel32 slots for Locals live in
  `got_slot_by_index`, separate from `got_slot_by_name`, so no Global name can
  collide with a Local slot key.
- Mapped: referenced Local `Function`/`Data` with `size > 0` in a **Code**
  section (`smf_section_kind` in `smf_segment_load.spl` must be
  `SMF_SECTION_KIND_CODE`). Refused: a Local in a non-Code section, a referenced
  Local sharing a Global/Weak name; size-0 or other-type Locals fail
  "Unresolved".
- **Trap:** the SMF reader's symbol dict (`_SmfReaderMemory`) is name-keyed
  last-wins, so a later Local silently hides a same-named Global from
  `exported_symbols()`. A non-Local target whose name any Local of the module
  carries therefore NEVER falls back to `global_symbols` (that bound another
  module's symbol). Keep `local_binding_names` on both the reloc and GOT paths.
- Spec: `test/01_unit/compiler/loader/compat_loader_local_reloc_target_spec.spl`
  (13 cases). The lazy loader (`loader/module_loader.spl` `moduleloader_load`) is
  index-keyed too (`{path}#local:{index}:{name}`); the old name-keyed
  `moduleloader_apply_relocations` had no product caller and was deleted
  2026-12-12 (its v1.3 Code + Note acceptance case now runs through
  `moduleloader_load` in `hot_swap_identity_accept_spec.spl`)
  (spec `lazy_loader_local_reloc_target_index_spec.spl`; closed bug
  `doc/08_tracking/bug/lazy_loader_local_reloc_targets_keyed_by_name_2026-12-12.md`).

## 2026-12-12 — HIR interpreter `mut` container param copy-out

- **Defect.** `call_hir_function` binds args by value, and an indexed/field
  store into a `mut name: [T]` param rebuilds the value in the callee's own
  binding, so the caller never saw it (self-hosted `run` differed from the
  seed). Fixed with the seed's copy-out (`write_back_mutable_arguments`,
  `function_exec.rs`): after the body, `call_hir_function` reads each
  eligible `mut` param still holding Array/Dict/Struct/Tuple and publishes
  `(param_index, value)` in module vars in `interpreter_calls.spl`, tagged
  with the callee's `frame_depth`.
- **Consumers.** `copyout_begin` (clear + record `scope_depth()`) and
  `copyout_finish` (apply only when the tag matches, via `write_back`) wrap the
  Call arm (name fast path, import alias, `call_function` fallback incl. owner
  / provider dispatch), StaticMethod, InstanceMethod, UFCS FreeFunction
  (param 0 = receiver), StaticCall, `call_trait_method` and the user-method
  fallback of `eval_builtin_method`. The JIT detour never runs a container
  arg natively (`try_jit_execute` returns None for Array/Dict/Struct), so it
  falls back to `call_hir_function` and publishes normally.
- **Places.** `copyout_place_kind`: only Var/NamedVar roots through
  Field/Index chains whose indices are literals or caller-LOCAL variables
  (`write_back` re-evaluates them after the call, and the callee may change a
  module var). Every store is best-effort: copy-out never changes the call
  result, matching the seed. A module-level index variable is pinned to its
  value at that argument's own evaluation (`copyout_pin_arg_at` /
  `copyout_pin_place` run inside each arg-eval loop and rewrite it to a
  literal; nothing is allocated when no argument needs it), so
  `set0(rows[g], bump())` stores into `rows[old g]` like the seed. Pinning
  after all arguments was wrong (Fable F1: 19 vs 93). The unresolved
  user-method site pins only all-pure argument lists (fail closed). Tuple-field
  places (`TupleIndex`) stay unwritten, as in the seed interpreter. Interim
  Mach-O workaround removal: todo 1214.
- **Excluded, on purpose.** `x: mut T` (lowers to `Ref(T, true)`), `self`/`me`
  params, closure params (HIR lambdas never carry `is_mutable`), and builtin
  collection callbacks (a stale publication is dropped by the depth tag). Aliasing: only `mut` params write
  back, so `f(mut a, a)` keeps `a`'s write; two `mut` params naming the same bare caller
  ARRAY variable (and no other argument naming it) are merged against the
  caller value by `copyout_merge_aliases` (seed `merge_aliased_mut_array_group`:
  append tail / per-index diff, later param wins / replace); struct, dict and
  field-place aliases stay last-wins, as in the seed. Closure captures are not
  written back and `__add__` (from `+` or `+=`) never copies out (seed
  interpreter parity).
- **Oracle trap.** The seed `run` lane does NOT reach
  `write_back_mutable_arguments` (`SIMPLE_DEBUG_WBMA=1` prints nothing) and
  disagrees on struct aliases, tuple fields and closures; measure seed parity
  through `simple test` with top-level probe fns (an `it` body is itself a
  lambda). Parity target is the seed interpreter; the remaining `run`-lane
  differences and the lambda-forwarding case (both seed lanes write back, the
  backend keeps "only `mut` params") are listed in the bug doc.
- **Trap.** `EvalContext`/`InterpreterBackendImpl` are value structs, and
  `fn` methods cannot mutate them, so per-call state must live in a module
  `var` or on the shared `Environment`.
- Spec: `test/01_unit/compiler/backend/interpreter_mut_param_copyout_spec.spl`
  (seed-run, parses source -> HIR -> `InterpreterBackendImpl`). Bug:
  `doc/08_tracking/bug/backend_interp_mut_array_param_index_store_lost_2026-12-12.md`
  (verification pending a Stage 2 rebuild). Interim inline: Mach-O
  `_macho_trie_insert` returns the node array; dead-strip marks `live` in the
  caller.

## Bare function names and integer `**` (2026-12-22)

- **`HirModule.functions` holds methods too, under their bare name.** A lookup by
  a bare name must skip entries with `is_method` or `is_static`; a method is
  found by receiver (`method_by_key`) or symbol id. The interpreter and the JIT
  interpreter got this wrong in eight places. Spec:
  `test/01_unit/compiler/backend/interpreter_free_fn_method_name_collision_spec.spl`.
  Open: `doc/08_tracking/bug/jit_interpreter_keys_compiled_code_by_bare_name_2026-12-22.md`.
- **LLVM integer `**` calls a body inside the module**, `simple.ipow.<s|u>.<type>`
  (`llvm_int_pow_body_v1`). Do not call `__simple_pow`: only the hosted C runtime
  has it, and it answers 0 for a negative exponent. A new callee in `MirToLlvm`
  must be entered in `unknown_func_decls`, because the preamble in
  `llvm_backend.spl` is not used on this path. Spec:
  `test/01_unit/compiler/backend/llvm_int_pow_local_body_spec.spl`.
- **Same-width `u8`/`u16`/`u32` operands of `+ - * **` reach every backend narrow.**
  A backend that calls an `i64` helper must widen them and narrow the answer.
  The llvm-lib plugin does this in `llvm_lib_int_pow`. Spec:
  `test/01_unit/compiler/backend/llvm_lib_int_pow_width_spec.spl`.

## Simple interpreter: program arguments and exit (2026-12-25)

- `rt_exit`, `rt_cli_exit` and a bare `exit(code)` never call the runtime: that would end the process that hosts the
  interpreter. They unwind as a `ControlFlow` error named `exit` up to `interpret_pipeline`, which returns the status.
  Code that handles an `Err` from evaluating a program must pass it on (`interpreter_program_exit_status`).
- `CompileResult.Success(Some(status))` can now come back from any interpreted run. Do not read `Success(_)` as 0.
- `rt_cli_get_args` and `sys_get_args` are one vector: the script path, then the words.
- `src/app` calls 267 externs without a binding; the list is in
  `doc/08_tracking/bug/interpreter_program_args_and_exit_unbound_2026-12-25.md`.
