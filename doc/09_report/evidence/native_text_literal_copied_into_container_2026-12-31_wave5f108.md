# Wave 5F108 Evidence: Native Text Container Boxing Copy Elimination (`native_text_literal_copied_into_container_2026-12-31`)

- **Bug ID**: `native_text_literal_copied_into_container_2026-12-31`
- **Branch**: `work/fix-native-text-container-box-copy-wave5f108-20261231`
- **Base (`origin/release/1.0.0`)**: `529f6d5b9150b2b8dda51ac9273c2dc8a4f42d69`
- **Code Commit SHAs**:
  - Round 1 implementation: `23216350ddc439b5ca7b99ec963a999668c3f242`
  - Round 2 adversarial review hardening (all 8 findings from `ac3e714f` + deep-free source & mixed-cycle grounding): `0a199879461b89636a4dc97574c7d6fcc58bbf87`
- **Environment**: `linux-x86_64`, LLVM `-O2`, `SIMPLE_MEM_HARDEN=1 MALLOC_PERTURB_=165`, no free quarantine
- **Seed binary sha256**: `ce16b73b857f02443b63caf7b4c96ea62c346f1f28e536a907b05ecbe4ba32a1`
- **Stage-2 pre-fix compiler sha256**: `970cac46e3870774fe6b69be11c50df26cb298dad2046173b39dc462d5b06fe1`
- **Status**: `verification_pending` (awaits Stage-2 compiler rebuild verification of `src/compiler/50.mir/array_move/text_literal_box_v1.spl`)

## Root Causes Identified

1. **RC=3 entry zero-initializers broke literal elimination completely**:
   `native_text_rc_v1` inserts entry-block `Const(Zero)` initializers for `Opaque("str")` locals (including `p = rt_interp_cstr(lit)`), raising `defs[p]` from 1 to 2. The original `text_literal_box_v1` required `defs[bytes] == 1`, so literal boxing elimination skipped every literal site under `SIMPLE_NATIVE_TEXT_RC=3`.
2. **Copied and conditional literals lowered through the `box_str_valid` diamond**:
   `local_is_const_str_v1` in `box_runtime_value` only recognized same-block direct `Const(Str)`. Any copied literal (`val k = "lit"; xs.push(k)`), cross-block literal, or conditional literal (`val k = if flag: "a" else: "b"`) emitted the `box_str_invalid_nil / box_str_valid / box_str_merge` diamond, which the original pass missed.
3. **Whole-function deep-free bailout**:
   Any function containing `rt_array_free_deep`, `rt_dict_free_deep`, or `rt_free_deep` (including `MirCallOrigin.Foreign` `extern fn` declarations) bailed out completely, leaking literals pushed into unrelated surviving containers in the same function.
4. **Non-literal and dynamic texts were copied unconditionally**:
   Fresh runtime texts and dynamic `text` values (user call returns such as `json_escape_string` or `_json_serialize_number`, parameters, struct fields) always ran `rt_interp_cstr -> rt_strlen -> rt_string_new`, leaking the duplicate copy in default mode and also leaking unrooted diamond copies under `RC=3`.

## Fix Summary (`src/compiler/50.mir/array_move/text_literal_box_v1.spl`)

Implemented three fail-closed tiers in `text_literal_box_v1` (running last in `function_lowering.spl`, after every free and RC pass):

- **Tier 1 (Proven boxed literals, RC=0 and RC=3)**:
  Tracks `non_zero_defs` (ignoring entry `Const(Zero)` initializers), iteratively grounded `always_lit` and `nonnull_lit` sets through `Copy`/`Move`/`Cast`/`Bitcast` chains and conditional joins (rejecting both pure and mixed ungrounded copy cycles), both straight-line and `box_str_valid` diamond forms (folding the dead null branch in RC=0), and bidirectional per-container deep-free taint closure across both `Runtime` and `Foreign` free calls, container copies/slices/concats, aggregates, loads, stores, and fields.
- **Tier 2a (Statically proven boxed non-literal runtime texts, RC=0 and RC=3)**:
  Reuses proven tagged runtime string results (`TLB_ALWAYS_FRESH_NONNULL_FNS`, `TLB_VALID_FRESH_FNS`, `TLB_VALID_MAYBE_RECEIVER_FNS` including `rt_to_string`, text `rt_slice_text_bytes`, and proven-receiver `rt_string_replace`) when neither `src_id` nor `dest.id` is in `explicitly_freed` (closed bidirectionally across maybe-receiver/identity/extractor calls), `src_id` is not in `deep_free_tainted`, `src_id` does not escape to M6-owned wrappers (`Aggregate`/`SetField`/`Store`/`rt_enum_new`), no scope/session hazard (`transient_scope_*`, `rt_session_heap_begin`/`end`) is present, strict same-block single-def single-read sole-owner move holds if stored into an element-freed container, and exact-multiplicity 1-for-1 `rt_rc_retain_value` credit pairing (with zero leftover credit and no alias-producing consumer) holds under RC=3.
- **Tier 2b (Dynamic `text` in `box_str_valid`, RC=0 and RC=3)**:
  For non-freed `text`-typed locals (`Opaque("str")` or `(Ptr(U8), U64)` fat-pointer tuples) stored into non-element-freed containers (with exact-multiplicity 1-for-1 `rt_rc_retain_value` credit pairing under RC=3, `dest.id` non-freed, and full source provenance checks across all non-fresh Runtime/Source call arguments, fields, loads, and freed/deep-freed containers), splits `box_str_valid` with a zero-call Core-C tagged-string guard:
  `((t_word & 7) == 1) & ((t_word + 15) == p_word)`
  A live Core-C `RtCoreString*` (`t = s | 1`, `p = s->data = s + 16 = t + 15`) takes `tlb_reuse_tagged` (zero `rt_strlen`, zero `rt_string_new`); raw `.rodata` pointers, unit wrappers, and non-Core-C runtimes take `tlb_copy_raw`.

## Round 2 Adversarial Soundness Fixes (`ac3e714f` Findings)

All 8 findings from exact-SHA adversarial review `ac3e714f` (P0=4, P1=2, P2=2) plus 2 additional edge-case tightenings were fixed and covered by 12 new MIR unit regression tests in `test/01_unit/compiler/50.mir/text_literal_box_spec.spl`:

1. **P0-1**: Removed `rt_to_string` from `TLB_ALWAYS_FRESH_NONNULL_FNS`; moved into `TLB_VALID_MAYBE_RECEIVER_FNS`.
2. **P0-2**: Added bidirectional `tlb_close_value_alias_sym` across maybe-receiver/identity/extractor calls (`TLB_MAYBE_ALIAS_CALL_FNS`) for `explicitly_freed`, `tlb_escapes_to_m6_owned_wrapper`, `tlb_dynamic_source_safe`, and `tlb_can_reuse_non_literal_rc`; updated `tlb_dynamic_source_safe` to inspect all arguments of every non-fresh `Runtime` call and fail closed on `Foreign`/`CallIndirect`/`Intrinsic`.
3. **P0-3**: Added `not explicitly_freed.contains(dest.id)` to Tier 2a and Tier 2b, and checked `explicitly_freed`/`rt_rc_share_fresh_value`/`rt_rc_release_value` over the full value-alias closure in `tlb_can_reuse_non_literal_rc`.
4. **P0-4**: Closed `tlb_close_container_taint` bidirectionally across non-scalar calls (`rt_array_copy`, `rt_array_concat`, `rt_slice`, `rt_enum_new`, unknown/user/foreign/indirect/intrinsic calls), `Aggregate`, `Load`, `Store`, `GetField`, `SetField`, `GetElementPtr`, and `rt_tuple_set`; seeded `elem_free_seed` from `rt_array_remove`, `rt_array_pop`, `rt_dict_remove`, `rt_tuple_get`, and `Load`; guarded Tier 2a/2b sources against `deep_free_tainted` / `elem_freed_containers`.
5. **P1-1**: Updated `tlb_can_reuse_non_literal_rc` to count exact read multiplicity `n_reads` in `shape.reads` and `rcs_term_reads`, require `credit == 0` at redefinition and block end, and reject alias-producing consumers (`Copy`/`Move`/`Cast`/`Bitcast`).
6. **P1-2**: Added `rt_session_heap_begin` and `rt_session_heap_end` to `TLB_SCOPE_HAZARD_FNS`.
7. **P2-1**: Tightened `tlb_type_is_text` to require `MirTypeKind.U64` on 2-tuple length elements.
8. **P2-2**: Added iterative least-fixed-point grounding from concrete base definitions in `tlb_build_lit_and_boxed_sets` so both pure (`x = Copy(x)`) and mixed (`x = "lit"; x = Copy(y); y = Copy(y)`) ungrounded copy cycles fail closed.

## Native LLVM `-O2` Before / After Benchmarks

Measured on `linux-x86_64`, LLVM `-O2`, `SIMPLE_MEM_HARDEN=1 MALLOC_PERTURB_=165`, no free quarantine, identical program and iteration counts (2M literals across direct/copied/conditional/unrelated-deep-free; 2M non-literal stores across param/call/escaped/dict; 20,000 160-byte JSON tokenize+serialize roundtrips; adversarial UAF/double-free stress suite):

### Default Mode (`SIMPLE_NATIVE_TEXT_RC=0`)

| Workload | Before (`529f6d5b91`) | After Round 2 | Improvement |
|---|---:|---:|---:|
| `rt_string_new` MIR sites | 51 | 45 | -6 redundant sites |
| 2M Literals RSS / Time | 173,772 KiB / 308 ms | 148 KiB / 119 ms | -99.91% RSS, 2.59x faster |
| 2M Non-Literals RSS / Time | 324,860 KiB / 969 ms | 103,308 KiB / 295 ms | -68.2% RSS, 3.28x faster |
| 20k JSON 160B RSS / Time | 99,372 KiB / 305 ms | 86,888 KiB / 202 ms | -12.6% RSS, 1.51x faster |
| Adversarial UAF checks (`bad`) | 0 | 0 | Clean (0 failures) |

### Stage-3 RC Mode (`SIMPLE_NATIVE_TEXT_RC=3`)

| Workload | Before (`529f6d5b91`) | After Round 2 | Improvement |
|---|---:|---:|---:|
| `rt_string_new` MIR sites | 66 | 45 | -21 redundant sites |
| 2M Literals RSS / Time | 127,120 KiB / 1094 ms | 144 KiB / 422 ms | -99.89% RSS, 2.59x faster |
| 2M Non-Literals RSS / Time | 142,132 KiB / 1285 ms | 87,980 KiB / 942 ms | -38.1% RSS, 1.36x faster |
| 20k JSON 160B RSS / Time | 84,080 KiB / 523 ms | 71,576 KiB / 1512 ms | -14.9% RSS (active cascade free) |
| Adversarial UAF / RC=3 checks (`bad`) | 0 | 0 | Clean (0 failures) |

## Spec Verification Results (`MemoryMax=5G`, `SIMPLE_FILE_WORKERS=1 SIMPLE_MEM_HARDEN=1 MALLOC_PERTURB_=165`)

1. `test/01_unit/compiler/50.mir/text_literal_box_spec.spl`: PASS 25/25
2. `test/01_unit/compiler/50.mir/native_text_container_box_copy_prevention_spec.spl`: PASS 2/2 (RC=0: `bad=0 lit_kib=144 param_kib=4`, RC=3: `bad=0 lit_kib=144 param_kib=4`)
3. `test/01_unit/compiler/mir/native_text_literal_in_list_spec.spl`: PASS 3/3
4. `test/01_unit/compiler/mir/text_accum_release_spec.spl`: PASS 15/15
5. `test/01_unit/compiler/50.mir/native_text_same_or_fresh_spec.spl`: PASS 1/1
6. `test/01_unit/compiler/50.mir/rc_stage3_four_forms_no_extra_bytes_spec.spl`: PASS 2/2

Total: 6/6 spec files, 48/48 examples passed, 0 failed.
