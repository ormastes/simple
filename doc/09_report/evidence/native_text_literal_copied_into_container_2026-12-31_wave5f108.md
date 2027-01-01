# Wave 5F108 Evidence: Native Text Container Boxing Copy Elimination (`native_text_literal_copied_into_container_2026-12-31`)

- **Bug ID**: `native_text_literal_copied_into_container_2026-12-31`
- **Branch**: `work/fix-native-text-container-box-copy-wave5f108-20261231`
- **Base (`origin/release/1.0.0`)**: `529f6d5b9150b2b8dda51ac9273c2dc8a4f42d69`
- **Code Commit SHA**: `23216350ddc439b5ca7b99ec963a999668c3f242`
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
  Tracks `non_zero_defs` (ignoring entry `Const(Zero)` initializers), fixed-point `always_lit` and `nonnull_lit` sets through `Copy`/`Move`/`Cast`/`Bitcast` chains and conditional joins, both straight-line and `box_str_valid` diamond forms (folding the dead null branch in RC=0), and per-container deep-free taint closure across both `Runtime` and `Foreign` free calls.
- **Tier 2a (Statically proven boxed non-literal runtime texts, RC=0 and RC=3)**:
  Reuses proven tagged runtime string results (`TLB_ALWAYS_FRESH_NONNULL_FNS`, `TLB_VALID_FRESH_FNS`, `TLB_VALID_MAYBE_RECEIVER_FNS`, text `rt_slice_text_bytes`, and proven-receiver `rt_string_replace`) when not in `explicitly_freed`, not escaping to M6-owned wrappers (`Aggregate`/`SetField`/`Store`/`rt_enum_new`), satisfying strict same-block single-def single-read sole-owner move if stored into an element-freed container, and satisfying 1-for-1 `rt_rc_retain_value` credit pairing under RC=3.
- **Tier 2b (Dynamic `text` in `box_str_valid`, RC=0 and RC=3)**:
  For non-freed `text`-typed locals stored into non-element-freed containers (with 1-for-1 `rt_rc_retain_value` credit pairing under RC=3 and source provenance checks), splits `box_str_valid` with a zero-call Core-C tagged-string guard:
  `((t_word & 7) == 1) & ((t_word + 15) == p_word)`
  A live Core-C `RtCoreString*` (`t = s | 1`, `p = s->data = s + 16 = t + 15`) takes `tlb_reuse_tagged` (zero `rt_strlen`, zero `rt_string_new`); raw `.rodata` pointers, unit wrappers, and non-Core-C runtimes take `tlb_copy_raw`.

## Native LLVM `-O2` Before / After Benchmarks

Measured on `linux-x86_64`, LLVM `-O2`, `SIMPLE_MEM_HARDEN=1 MALLOC_PERTURB_=165`, no free quarantine, identical program and iteration counts (2M literals across direct/copied/conditional/unrelated-deep-free; 2M non-literal stores across param/call/escaped/dict; 20,000 160-byte JSON tokenize+serialize roundtrips; adversarial UAF/double-free stress suite):

### Default Mode (`SIMPLE_NATIVE_TEXT_RC=0`)

| Workload | Before | After | Improvement |
|---|---:|---:|---:|
| 2M Literals RSS / Time | 173,772 KiB / 308 ms | 144 KiB / 132 ms | -99.92% RSS, 2.33x faster |
| 2M Non-Literals RSS / Time | 324,860 KiB / 969 ms | 103,308 KiB / 334 ms | -68.2% RSS, 2.90x faster |
| 20k JSON 160B RSS / Time | 99,372 KiB / 305 ms | 86,888 KiB / 232 ms | -12.6% RSS, 1.31x faster |
| Adversarial UAF checks (`bad`) | 0 | 0 | Clean (0 failures) |

### Stage-3 RC Mode (`SIMPLE_NATIVE_TEXT_RC=3`)

| Workload | Before | After | Improvement |
|---|---:|---:|---:|
| 2M Literals RSS / Time | 127,120 KiB / 1094 ms | 152 KiB / 452 ms | -99.88% RSS, 2.42x faster |
| 2M Non-Literals RSS / Time | 142,132 KiB / 1285 ms | 87,972 KiB / 975 ms | -38.1% RSS, 1.32x faster |
| 20k JSON 160B RSS / Time | 84,080 KiB / 523 ms | 71,576 KiB / 1416 ms | -14.9% RSS (active cascade free) |
| Adversarial UAF / RC=3 checks (`bad`) | 0 | 0 | Clean (0 failures) |

## Spec Verification Results (`MemoryMax=5G`, `SIMPLE_FILE_WORKERS=1 SIMPLE_MEM_HARDEN=1 MALLOC_PERTURB_=165`)

1. `test/01_unit/compiler/50.mir/text_literal_box_spec.spl`: PASS 13/13
2. `test/01_unit/compiler/50.mir/native_text_container_box_copy_prevention_spec.spl`: PASS 2/2 (RC=0 and RC=3 native LLVM `-O2` + adversarial checks)
3. `test/01_unit/compiler/mir/native_text_literal_in_list_spec.spl`: PASS 3/3
4. `test/01_unit/compiler/mir/text_accum_release_spec.spl`: PASS 15/15
5. `test/01_unit/compiler/50.mir/native_text_same_or_fresh_spec.spl`: PASS 1/1
6. `test/01_unit/compiler/50.mir/rc_stage3_four_forms_no_extra_bytes_spec.spl`: PASS 2/2

Total: 6/6 spec files, 36/36 examples passed, 0 failed.
