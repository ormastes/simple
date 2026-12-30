# LLVM backend: aggregate slot layout on 32-bit targets

- Status: **backend implemented, 2026-12-23.** The boundary conversion for the
  ARM32 and x86_32 context code (section 11) belongs to `ormastes/simple-os`.
  The frozen copy in `src/os` still has the old context files; section 12 says
  why the backend does not wait for them. The Cosmos image (section 6, step 6)
  stays blocked and is tracked separately. Sections 1 to 9 are the design as
  written before the work; section 11 lists where the result differs.
- Bug: [64-bit struct fields do not fit on 32-bit targets](../../../08_tracking/bug/llvm_32bit_target_i64_struct_field_one_word_2026-12-23.md).
- Release context: item 7 of the
  [remaining SimpleOS 1.0.0 qualification design](../../os/simpleos/simpleos_rel100_remaining_qualification.md).
- Base: `release/1.0.0` at `04f3923a714`. Paths below are under
  `src/compiler/`; `B/` is `70.backend/backend/`, `A` is
  `B/_MirToLlvm/aggregate_intrinsics.spl`.
- `[R]` = lines read while writing this. `[S]` = reported by a survey pass and
  not re-read. Nothing was built or run.

## 1. Current state

A struct or tuple value in the LLVM backend is a pointer to a block of N
words, one per field, addressed by the field's index. The word is the target's
native integer:

| What | Where | Code |
|---|---|---|
| Native word | `B/_MirToLlvm/class_def.spl:469` `[R]` | `val nit = if target.is_32bit(): "i32" else: "i64"` |
| 32-bit targets | `B/backend_types.spl:163-166`, `CodegenTarget.is_32bit` `[R]` | `X86`, `Arm`, `Riscv32`, `Wasm32` (the `target` at `class_def.spl:469` is a `CodegenTarget`; `B/llvm_target.spl:387` is a different, name-based predicate) |
| Struct construct | `A:200-229`, `llvm_emit_aggregate_impl`, `Struct` arm `[R]` | `alloc_bytes = n * word_bytes`; `rt_alloc` or `rt_alloc_ptrmap`; `getelementptr inbounds {nit}, ptr {agg}, i32 {i}`; `emit_store(nit, …)` |
| Tuple construct | `A:232-275`, same function `[S]` | same shape with `tup_nit` |
| Field read | `A:581-650`, `llvm_get_field_impl` `[R]` | `getelementptr inbounds {nit}, ptr {base}, i32 {field}`; load `nit`; if the destination type differs, `trunc {nit} … to {dest_ty}` |
| Field write | `A:652-666`, `llvm_set_field_impl` `[R]` | same address; value converted to `nit`; `emit_store(nit, …)` |
| Value → word | `A:726-767`, `store_field_bits_verbatim`, `store_field_bits` `[R]` | integers converted to `nit`; pointers `ptrtoint … to {nit}`; floats `bitcast` to the same-size integer, then converted to `nit` |
| Word → float | `A:769-783`, `load_field_bits` `[R]` | load `nit`, convert `nit` to the float's integer width, `bitcast` |
| Tuple element by index | `A:117-141`, `llvm_gep_impl`; element type from `A:102-115`, `llvm_gep_element_type` `[R]` | GEP over a remembered element type; with none recorded it falls back to the operand's LLVM type, which for a tuple is `ptr` (`class_def.spl:382`) `[R]`, a 4-byte stride on a 32-bit target |
| Tagged base | `A:667-682`, `untag_aggregate_base_ptr` `[R]` | field read and write strip a heap tag: if the low three bits are 1, `and … -8` |
| Pointer map | `A:300-340`, `remember_struct_scalar_word_masks`, `struct_alloc_ptrmap` `[R/S]` | one bit per field; disabled unless `native_int() == "i64"` `[S]` |

Read and write take only a base pointer and an index. They do not know the
struct's type.

Tuples have a second access path. Indexing a tuple, and writing back through a
tuple index, is lowered to a raw GEP plus load or store, not to a field
instruction: `50.mir/_MirLoweringExpr/expr_dispatch.spl:2486,7392`,
`50.mir/mir_lowering_stmts.spl:4222,4358`,
`50.mir/_MirLoweringExpr/method_calls_literals.spl:4990,7612` `[R]`. Its
stride is whatever `llvm_gep_element_type` returns.

The allocator's result may be tagged. The ARM32 SimpleOS runtime returns
`ENCODE_PTR(p)`, the pointer with the heap tag in bit 0
(`examples/09_embedded/simple_os/arch/arm32/boot/baremetal_stubs.c:100,184-191`)
`[R]`. Struct construct stores through the `rt_alloc` result without
untagging (`A:219-227`) `[R]`, while reads and writes untag. Untagging clears
three bits, so it is only correct for blocks aligned to 8.

**Effect on a 32-bit target.**

- An `i64`/`u64` field is cut to 32 bits when stored. The read emits `trunc
  i32 … to i64`, which is invalid IR, so the build stops (the bug report).
- An `f64` field is `bitcast` to `i64`, cut to `i32` on store, and widened
  back on read. That path produces valid IR, so it would **build and return
  wrong values**. This follows from reading `store_field_bits` and
  `load_field_bits`; it was not executed. The bug report's statement that no
  wrong code is produced today does not hold for `f64` fields if this reading
  is right.
- The four LLVM 32-bit specs that exist contain no struct with a 64-bit field
  `[S]`, so nothing tests this.

## 2. Every place that computes a field offset, size or slot

**LLVM backend (the fix is here).**

| Site | Computes | Changes? |
|---|---|---|
| `A:206-207` struct allocation size `[R]` | `n * natural_alignment(nit)` | yes |
| `A:225` struct construct slot address `[R]` | `nit` × index | yes |
| `A:264`, `A:270` tuple size and slot address `[S]` | same | yes |
| `A:596` field read address, `A:619-650` load and narrowing `[R]` | `nit` × index; "narrower than the word" assumed | yes |
| `A:665` field write address and store `[R]` | `nit` × index | yes |
| `A:726-767` value-to-word conversion `[R]` | target width `nit` | yes (called with the slot type) |
| `A:769-783` float read `[R]` | `nit` | yes |
| `A:300-340` pointer map `[S]` | bit per field, 64-bit only | no: slot index still equals field index |
| `A:178-179` array literal `[R]` | elements are already `i64` on every target | no |
| `A:276-298` other aggregates (`case _`) `[S]` | typed `alloca` with a two-index GEP | not word-based; to confirm in step 1 |
| `A:102-141` `llvm_gep_element_type`, `llvm_gep_impl` `[R]` | stride of a tuple index access; falls back to `ptr` | yes: a tuple base uses the slot stride |
| `A:219-227` use of the `rt_alloc` result, `A:667-682` untag `[R]` | base address of the block | yes on 32-bit: untag after allocation |
| `A:1235-1257` `llvm_ref_impl` `[R]` | copies the base pointer | no |
| `B/llvm_ir_builder.spl:296-304` `emit_load`/`emit_store` `[R]` | alignment = `natural_alignment(type)` | yes: see section 3, alignment |
| `B/llvm_type_mapper.spl:257,292` `size_of`/`align_of` `[S]` | struct = pointer size; called only from `cuda_backend.spl` | no |

**MIR (field index producers; the design leaves them unchanged).**

- `50.mir/mir_data.spl:1851,1958` `emit_get_field`/`emit_set_field`: carry the
  index `[S]`. There are 37 call sites in ten files under `50.mir/` `[R:
  counted]`.
- Declared-field accesses resolve the index through
  `50.mir/_MirLowering/function_lowering.spl:2890` `resolve_field_index` `[R:
  definition located]`.
- Tuple index reads and write-backs through `emit_gep`: the six sites listed
  in section 1 `[R]`.
- Raw slot reads that have no struct type: trait objects and their tables
  (`_MirLowering/native_trait_dispatch.spl:56-60` `[R]`,
  `native_trait_conversion.spl:643-645,716-720` `[R]`), which are themselves
  built with `emit_aggregate(Tuple)` (`native_trait_conversion.spl:495-497`
  `[R]`); and, reported but not read: `returned_struct_free_v1.spl:5661,5670`,
  `function_lowering.spl:1909,1924`, `expr_dispatch.spl:2688,2703,7377,8223,8285`,
  `enum_constructor_payload.spl:1515`, `switch_operators_calls.spl:4505,6419`
  `[S]`.

**Layout modules that exist but that the LLVM backend does not use.**

- `30.types/_TypeLayout/layout_core.spl:265` `compute_struct_layout`, and
  `_TypeLayout/arch_and_verify.spl:390` `compute_struct_layout_for_target`
  `[S]`.
- `50.mir/mir_target_hir_layout.spl:87` `mir_target_aware_struct_layout`
  selects the target-aware layout for x86, arm and riscv32 `[R]`, and MIR type
  definitions carry byte offsets (`MirFieldDef.offset`,
  `50.mir/mir_types.spl:164` `[R]`). No file in `_MirToLlvm/` reads those
  offsets `[S]`. `@repr(C)` and packed layouts therefore have no effect in the
  LLVM lane today; this design does not change that.

**Other backends (same assumption, not changed here).**

- Cranelift: `B/cranelift_codegen_adapter.spl:1280,1291` and
  `70.backend/codegen.spl:388`, `field * 8` `[S]`.
- Native instruction selectors: `B/native/isel_x86_64.spl:1297,1305`,
  `isel_aarch64.spl:771,780`, `isel_riscv64.spl:725,742` use `field * 8`;
  `isel_riscv32.spl:532,550` uses `field * RV32_WORD_SIZE` `[S]`. The RISC-V 32
  selector has the same class of defect and gets its own bug record.

**Runtime.** The hosted C runtime works in 64-bit slots:
`src/runtime/rt_ptrmap.h:22` "one bit per 8-byte word",
`src/runtime/runtime_native.c` `rt_tuple_get(int64_t, int64_t)`,
`rt_array_push(SplArray*, int64_t)` `[S]`. The 32-bit freestanding runtime
`src/lib/nogc_async_mut_noalloc/baremetal/freestanding/bm_rt32.spl` exports
scalar `rt_*` functions; no struct-stride code was found in it `[R: header and
a search for word arithmetic]`. The kernel runtimes for the 32-bit
architectures were not read: `src/os/kernel/arch/arm32/`
(`runtime_value_shims.spl`, `runtime_array_shims.spl`, `text_runtime_shims.spl`,
`kernel_shims.spl`), `src/os/kernel/arch/riscv32/` (`core_runtime.spl`,
`core_runtime_layout.spl`) and `src/os/kernel/arch/x86_32/`. The ARM32 shims
state that a runtime value is a 64-bit word on every architecture and that
arrays hold inline 8-byte words (`runtime_value_shims.spl:10-11`,
`runtime_array_shims.spl:13-17`) `[R]`, which agrees with the chosen slot
width; each still needs the census of section 8.

**Tests that pin today's layout and must change with it.**
`test/01_unit/compiler/backend/llvm_tagged_aggregate_field_spec.spl:59-61`
expects `inttoptr i32` and `getelementptr inbounds i32` `[R]`;
`test/01_unit/compiler/backend/llvm_struct_word_store_width_spec.spl:22-28`
expects `store_field_bits_verbatim(…, "i64", "i32")` to emit `trunc i64 … to
i32` and `store i32` `[R]`.

**Not opened.** `50.mir/mir_bitfield.spl`, `70.backend/bitfield.spl`,
`50.mir/_MirLoweringExpr/lambda_abi.spl` (a search found no aggregate or field
calls in it), `wasm_codegen_adapter.spl`, the C text backend's field access,
the interpreter, and the Rust seed's LLVM path. Enum payload layout beyond
`rt_enum_new(i32, i32, i64)` and array-of-struct stride were not traced.

## 3. Chosen design: every aggregate slot is 64 bits, on every target

In the LLVM backend, a struct or tuple block is N slots of 64 bits. The slot
type is a constant `i64`; it stops following the native integer.

- **Construct.** Allocation size is `n * 8`. Each operand is converted to
  `i64` (integers extended by their signedness, pointers `ptrtoint` then
  zero-extended, floats `bitcast` to their integer and extended) and stored to
  `getelementptr inbounds i64, ptr {agg}, i32 {i}`.
- **Read.** Load the `i64` slot. Destination `i64`: use it. Narrower integer:
  `trunc`. Pointer: `trunc` to the native integer if needed, then `inttoptr`.
  `f64`: `bitcast`. `f32`: `trunc` to `i32`, `bitcast`.
- **Write.** The mirror of construct.
- **Tuple index access.** `llvm_gep_element_type` returns the slot type `i64`
  for a base whose MIR type is a tuple, instead of falling through to `ptr`,
  so the raw GEP path and the field path use the same stride. Where the base's
  type is not known to be a tuple the fallback is unchanged, and the census
  (step 1) must show that no tuple block reaches it.
- **Untag after allocation.** On a 32-bit target the `rt_alloc` result is
  passed through `untag_aggregate_base_ptr` before the constructor stores
  through it. On 64-bit targets the emitted IR stays as it is today.
- **Alignment.** Blocks must be aligned to 8: the untag mask requires it, and
  `emit_load`/`emit_store` use the natural alignment of `i64`, which is 8.
  Lowering the access alignment to 4 would not make untagging correct, so it
  is not used. Each 32-bit runtime's allocator must be shown to return
  8-aligned blocks (step 1); a runtime that does not is fixed or the target
  stays unsupported for aggregates.
- **Native integer.** `native_int()` keeps its meaning for everything else
  (indices, pointer casts, runtime call arguments).

**Why this one.**

1. *Slot index equals field index, whatever the types are.* Construct and
   field access cannot disagree, and the 37 MIR call sites, the raw slot
   readers and the pointer map need no change. The one path that does carry a
   stride of its own, tuple indexing, is handled above.
2. *64-bit targets emit the same IR as today,* because there the native
   integer already is `i64`. Release targets x86_64, ARM64 and RISC-V 64 are
   untouched; step 2 checks this by comparing IR.
3. *It is the convention the other backends and the hosted runtime already
   use* (`field * 8`, "one bit per 8-byte word").
4. The change is confined to the functions listed in the first table of
   section 2.

**Precondition: no struct crosses to C by pointer.** Today a 32-bit struct of
`u32` fields has a 4-byte stride, which happens to match a C struct. With
64-bit slots it would not. In the Cosmos directory no `*_policy.h` header
contains a `struct` and the policy exports read so far take and return scalars
(`cosmos_nfc_policy.spl:116-126`) `[R]`; the bridge `.c` files and other 32-bit
products were not searched. Step 1 must confirm this for every 32-bit product
before the change.

**Cost.** On 32-bit targets every struct with pointer or 32-bit fields doubles
in size. That affects all four 32-bit code-generation targets (`X86`, `Arm`,
`Riscv32`, `Wasm32`), not only ARM32.

**This departs from the bug report,** which asks for "a field layout with two
words for 64-bit fields". That is the rejected alternative below.

## 4. Rejected: type-directed layout (two words only for wide fields)

Each field would take one or two native words by its declared type; the slot
of field *i* is the sum of the widths before it. It keeps 32-bit structs
small, and it is the direction a C-compatible layout needs.

Rejected for 1.0.0 because the slot then depends on knowing the struct type at
every access, and that knowledge is not reliable where it is needed:

- the backend's read and write have no type, only an index;
- moving the computation into MIR puts it behind `resolve_field_index`, whose
  own comments record repeated cases where it "silently fell back to index 0"
  (for example `50.mir/mir_lowering_types.spl:225`,
  `_MirLowering/module_lowering.spl:2340`) `[R: comment lines]`;
- the raw slot readers listed in section 2 have no struct type at all.

A disagreement between the constructor and a reader would be silent memory
corruption, on targets with almost no test coverage. The uniform slot cannot
fail that way. The type-directed layout can be revisited with `@repr(C)`
support, using the byte offsets MIR already computes.

## 5. Second blocker: `rt_panic` and 64-bit division in the Cosmos image

**Facts.**

- `50.mir/_MirLowering/global_initializer_guard.spl:59-68` `[R]` emits a call
  to `rt_panic(ptr, i64)` with the text "cyclic module-global initialization:
  …" inside the guard of each module's dynamic initializer
  (`_MirLowering/module_lowering.spl:4812-4821` `[R]`). The backend declares it
  as `declare void @rt_panic(ptr, i64) noreturn`
  (`B/_MirToLlvm/asm_constraints_helpers.spl:189`) `[R]`.
- The Cosmos build admits a policy object only when its undefined-symbol set
  equals a listed set exactly, and rejects any defined `rt_*`, `main` or
  `_start` and any allocator name
  (`src/os/kernel/arch/arm32/cosmos/build.shs:391-401`) `[R]`. The lists are
  empty for the NFC, FTL, NVMe and PCIe policies `[S]`.
- `cosmos_runtime.c` defines the 32-bit `__aeabi_uidivmod` (`:166` `[R]`) and
  no `rt_panic` and no `__aeabi_uldivmod` `[R: search of the directory]`. It does define
  other `rt_*` names (`rt_memcpy`, `rt_memmove`, … at `:62-78`) `[R]`; the
  build's ban on defining `rt_*` applies to the pure-Simple objects
  (`build.shs:646-652`) `[R]`, not to this C file.
- Why `cosmos_nvme_media_policy.spl` needs a 64-bit divide is **not
  explained**: the divisions found in its source are on `u32` values
  (`:161,319,321`) `[R]`. A widening of 32-bit unsigned division inside the
  compiler is a guess.

**Chosen design.** Keep the compiler's guard as it is. In the Cosmos C
runtime, which already owns traps and the EABI helper names
(`doc/04_architecture/cosmos_openssd_production_hal.md`, "Residual
Freestanding Runtime Boundary"), define `rt_panic` as a trap that does not
return, with the C prototype `void rt_panic(const char *, long long)` so that
clang applies the ARM calling convention for the 64-bit argument. Add
`rt_panic` to the allowed undefined set of exactly those policy objects that
have a dynamic initializer. Do the same for the division helper only if step
6 shows the divide cannot be removed at the source.

The allowed list is shared by the host and the ARM object of each policy:
`cosmos_validate_policy_object` is called with the same `$_cp_undefined` for
both (`build.shs:430-431,443-444`) `[R]`. The host objects therefore reference
`rt_panic` too, and the host link needs a definition of it. The NFC ECC and
PCIe objects are checked by their own inline gates, which require an empty
undefined set (`build.shs:902-910,967-975`) `[R]`; they need separate edits.

This changes the documented "empty undefined closure" admission of the policy
objects, and it is a change in simple-os with a frozen-copy backport. It needs
the owner's agreement (OD-11 in the release design).

**Rejected.** A compiler mode that emits a trap instruction instead of
`rt_panic` on bare-metal targets. It would keep the closures empty, but it is
a new code-generation mode for every freestanding target, to solve a
one-symbol link problem in one build.

**Do not reuse** the `rt_panic` in `bm_rt32.spl`. It takes three 32-bit
arguments in consecutive registers, as measured on RISC-V 32; the ARM calling
convention aligns a 64-bit argument to an even register, so the layouts
differ. Not verified by disassembly.

## 6. An open question that decides whether section 3 unblocks Cosmos

The three policies named in the bug report fail on structs that hold
decision-coverage counters, for example
`cosmos_nfc_ecc.spl:16-25` `[R]`:

    struct CosmosNfcEccDecisionCount:
        decision_id: text
        true_count: i64
        false_count: i64

These structs also hold `text` and an array. Building them calls `rt_alloc`
(section 1) and the array runtime, and the policy gate allows no such
undefined symbol. So either the functions that use them are meant to be absent
from the board object and the current compiler now emits them, or the board
object has never contained a constructed struct. **Not verified.** If the
first holds, the layout fix removes the invalid IR and the build then stops at
the symbol gate instead. Step 1 answers this before any code is written.

## 7. Evidence, and what does not count

Closes the compiler item (the Cosmos image is not part of it):

- a differential value test on a 32-bit target: structs and tuples with
  `i64`, `u64`, `f64`, pointer and narrow fields in every position, values
  with a non-zero upper half; tuple access by a non-literal index and tuple
  write-back; a block obtained from a tagging allocator. Compiled for
  `armv7-unknown-none-eabi` and one other 32-bit target, **executed** and
  compared with the same program on a 64-bit host. The harness has to be an
  existing 32-bit QEMU lane; the candidate is
  `scripts/check/check-arm32-qemu-real-exec-markers.shs` (located, not read),
  and step 2 names the one actually used;
- unchanged LLVM IR for a fixed corpus on a 64-bit target, before and after.

Tracked separately, under item 8 of the release design: the Cosmos image
builds with every symbol gate passing (H0). The layout defect is a known
blocker of that build; section 6 explains why fixing it may not be enough.

Does not count: a 32-bit object that only compiles; a test that reads back the
low half; a QEMU run of the Cosmos image as board evidence.

**Failure behaviour.** No ARM32 execution environment: the value test reports
blocked, and the item stays open. Until the fix lands the compiler keeps
failing the build for wide integer fields; it must not be patched to emit an
extension instead of the invalid truncation (the bug report explains why).

## 8. Steps

| Step | Check |
|---|---|
| 1. Census. `llvm_get_field_impl` serves every field read, so list every *producer* of a block it can be applied to (struct and tuple construct, the typed-`alloca` arm, enum payloads, objects returned by a runtime) and every reader outside the backend (C code, other runtimes), for each 32-bit product. Read the unread sites in section 2. Build one Cosmos policy and list which functions are emitted (section 6). | A table with one line per producer and reader and its stride; the section 6 answer. If any block reaching a field read is not built by the struct or tuple arm, or any outside reader uses a 4-byte stride, stop and revisit section 4. |
| 1a. For each 32-bit runtime (ARM32, RISC-V 32 and x86-32 kernel runtimes, `bm_rt32`, Cosmos), record what `rt_alloc` returns (raw or tagged) and its block alignment. | One line per runtime. A runtime with blocks not aligned to 8 is fixed first or excluded. |
| 2. Choose the 32-bit execution harness; write the differential value test and the IR-identity corpus first. | The value test fails or cannot build today; the corpus is recorded. |
| 3. Introduce the slot type and change construct, read and write for structs and tuples; the tuple stride in `llvm_gep_element_type`; untag after allocation on 32-bit. Update the two specs that pin the old layout. | Value test passes on both 32-bit targets, including non-literal tuple indexes, tuple write-back and a tagged block; IR identical on the 64-bit target. |
| 4. Add an `f64`-field case explicitly. | Passes; it is the silent-wrong-value path of section 1. |
| 5. File the RISC-V 32 instruction-selector defect. | Bug record exists. |
| 6. Cosmos (tracked separately): find the source of the 64-bit divide; apply section 5 after the owner decides, including the host link and the two inline gates. | `build.shs` passes, or stops at a named gate; the changed lists are reviewed in simple-os. |
| 7. Re-run the existing 32-bit LLVM specs and the bootstrap sanity stages. | No regression. |

## 9. Not verified

- Neighbouring documents `LLVM_BACKEND_ARCHITECTURE.md` and
  `rv32_multi_backend_boot.md` were searched for statements about word or slot
  layout and none was found; they were not read in full.

- Every `[S]` citation.
- That `f64` fields build and return wrong values on 32-bit targets today.
- Outside readers, allocator conventions, tuple base types and the section 6
  question: answered in section 10. Two of the design's assumptions were wrong
  (outside readers exist; by reading, some tuple bases carry no tuple MIR type).
- The cause of the 64-bit divide.
- Bitfields, the wasm and C text backends, the
  interpreter and the Rust seed.

## 10. Census result (steps 1 and 1a, 2026-12-23): the gate stopped the change

Read at `6dcc4d6560d`. `X/` is `examples/09_embedded/simple_os/arch/`, `K/` is
`src/os/kernel/arch/`. "Built" lines used the self-hosted compiler with SHA-256
`c977f89e6f12…`, LLVM 23.1.0.

**Result: stop.** C and assembly in two 32-bit products read and write a Simple
struct block at a 4-byte stride. Under section 8, step 1, the backend was not
changed and steps 2 to 7 were not started.

**Readers and writers outside the compiler**

| Block | Outside code | Stride |
|---|---|---|
| `Arm32Context`, passed as `(&ctx) as u32` (`K/arm32/context.spl:127,134,145`) | `X/arm32/boot/baremetal_stubs.c:1659-1706`: `Arm32SavedContext`, 18 `uint32_t`; save **writes** it. `X/arm32/boot/enter_user_first.s:70-92`: `ldmia r3, {r0-r11}`, SP at `#52`, PC at `#60`, CPSR at `#64` | **4** |
| `X86Context`, same way (`K/x86_32/context.spl:99,114,124`) | `X/x86_32/boot/baremetal_stubs.c:2707-2772`: `movl` at offsets 0 to 52; `:2818-2834` reads `fpu_state` at 56 | **4** |
| `Riscv32Context` (`K/riscv32/context.spl:101,111,123`) | no provider found in the tree | none |
| `IdtPointer32` for `lidt` (`K/x86_32/interrupt.spl:183-187`) | the CPU reads a packed 2+4 byte record; the word layout is already wrong for it today | packed |
| `rt_rv32_sbi_call -> (u32, u32)` (`K/riscv32/sbi.spl:30`) | would be a tuple built outside; no RISC-V 32 provider found | none |
| Cosmos and Cortex-M33 policy headers | no `struct`; scalars and raw byte pointers | none |

- Built for `armv7-unknown-none-eabi`: a struct of three `u32` calls
  `rt_alloc(12)` and stores at offsets 0, 4 and 8. That matches the C layout
  today. With 64-bit slots field *i* moves to offset 8*i*, and the ARM restore
  path would load SP and PC (offsets 52 and 60) from the upper halves of
  fields 6 and 7, which are zero.
- **Reachability.** This compiler rejects `K/arm32/context.spl` with plain
  `native-build` flags: the borrow checker refuses `switch`, `save_current` and
  `restore` ("call argument requires a checked non-retaining short contract").
  `K/x86_32/context.spl` was not compiled (its 526-file build was stopped in
  the parse phase); a small module with the same call, built for
  `i686-unknown-none`, is rejected with the same error. The check runs before
  code generation and is not specific to 32-bit targets. The kernel build's own
  flags were not tried.
- **Heap tag, by reading, not executed.** On ARM32 and x86_32 `rt_alloc` returns
  the address plus 1. The constructor stores through that value and publishes
  it, `llvm_ref_impl` passes it on, and the C code uses it without removing the
  tag. Field reads do remove the tag, so a constructor and a field read already
  disagree by one byte on these two runtimes, whatever the stride.

**Producers of a block that a field read or tuple index can reach**

| Producer | Where | Stride |
|---|---|---|
| Struct construct and copy | `50.mir/mir_lowering_stmts.spl:1281`, `switch_operators_calls.spl:8437`, `expr_dispatch.spl:3018,8297` | constructor |
| Tuple construct | `method_calls_literals.spl:9260`, `enum_constructor_payload.spl:1526` | constructor |
| Trait object and its table | `native_trait_conversion.spl:495,497,723` | constructor (tuple) |
| Runtime pair (`rt_tuple_new`) | `builtin_method_extras.spl:248-309` reads it with `rt_tuple_get` and rebuilds a tuple | constructor |
| Enum payload of two or more fields | `rt_tuple_new`/`rt_tuple_get` | runtime call, 8-byte elements |
| Closure captures | `rt_closure_*` calls | runtime call |
| Typed `alloca` arm (`case _`) | only `AggregateKind.Enum` can reach it; a search found no lowering that emits it, only two decoders that rebuild stored MIR | typed |
| Struct and tuple constants | `core_codegen.spl:3687-3689,3799-3804` emit `zeroinitializer`, not a block | none |
| Runtime tuples returned as `ptr` (`rt_process_run*_tuple`, `rt_cpuid_tuple_block`, `rt_process_owned_v3_poll_tuple`, `rt_host_wm_client_poll_event`) | no definition in the ARM32, x86_32 or RISC-V 32 runtimes | not traced in the hosted runtime |

**Tuple index stride.** The indexed read (`expr_dispatch.spl:6985-7010`) takes
"is a tuple" from the MIR type. The write-back sites use
`writeback_index_base_is_tuple` (`method_calls_literals.spl:7620`), which also
accepts a base known only by its HIR type, whose MIR type "was erased to the
Array(i64) default". By reading, such a base reaches the `ptr` fallback, so the rule in
section 3 ("a base whose MIR type is a tuple") does not cover it. Also, that
rule changes the text `getelementptr ptr` to `getelementptr i64` on 64-bit
targets; to keep their IR identical it must apply to 32-bit targets only.

**`rt_alloc` on each 32-bit runtime**

| Runtime | Returns | Alignment |
|---|---|---|
| ARM32 SimpleOS (`X/arm32/boot/baremetal_stubs.c:155-192`) | tagged, bit 0 | 16 |
| x86_32 SimpleOS (`X/x86_32/boot/baremetal_stubs.c`, `rt_alloc`) | tagged, bit 0 | 16 |
| RISC-V 32 (`K/riscv32/core_runtime.spl:180-203`, `core_runtime_layout.spl:28`) | raw; 0 on failure | 8 |
| RISC-V 32 C stubs, `bm_rt32.spl`, Cosmos, Cortex-M33 | no `rt_alloc` | aggregates cannot link |

ARM32 and x86_32 return the tag value 3 on failure, which untagging leaves
as an address.

**Section 6 answer.** Built `cosmos_nfc_ecc.spl` for ARM: the build stops at the
invalid cast, and the retained IR defines
`cosmos_nfc_ecc_policy_decision_manifest`, a `pub fn` that calls `rt_alloc` and
the array runtime, as does its helper `_ecc_decision_count`. So the coverage
structs are emitted into the board object. Fixing the
layout alone would move the failure to the empty undefined-symbol gate.
`cosmos_ftl_policy.spl` builds, with `rt_panic` as its only undefined symbol.

**Before the backend could change,** one of these was needed:

1. convert at the boundary: `context.spl` copies the fields with explicit
   32-bit stores to and loads from a raw C-layout buffer, and passes that. A
   `[u32]` array is not such a buffer: these runtimes keep 8-byte elements;
2. widen the C and assembly offsets to 8 bytes in the same landing;
3. a decision that these context paths are dead and may break.

Option 1 was taken. The agent coordinating this work chose it as an
**implementation choice; it is not an owner decision.** Section 11 records it.

## 11. Boundary conversion and remaining boundaries (2026-12-23)

The context files are changed in simple-os. This section describes them as they
are there, not the frozen copy in `src/os`.

**ARM32** (`K/arm32/context.spl`). A context crosses as 18 explicit 32-bit words
in one 72-byte raw area. `switch` saves, reads the area back into `from_ctx`,
then writes `to_ctx` and transfers with a null outgoing pointer, which makes
the C provider skip its own save. The read-back has to come first, because a
successful transfer does not return.

**x86_32** (`K/x86_32/context.spl`). `rt_x86_32_context_switch` returns only when
the outgoing context is resumed, so a read-back after the call is too late for
the code that resumes it. The outgoing context therefore keeps its own 60-byte
area until then: before the transfer its `eflags` is set to 0, which no real
EFLAGS image can be (bit 1 is always 1), and `esp` holds the area address. A
switch to such a context passes that area. After the resume the registers are
read back and the area is reused.

**`from_ctx` is now a `mut` parameter in both.** A plain struct parameter is a
value copy: a host-run program that wrote a field of one left the caller's
struct unchanged, and the same program with `mut` changed it. With the old
signature no read-back could have reached the caller.

Nothing in the tree calls either `switch`.

**System calls that pass `&struct` or `&array`.** No kernel handler uses a
4-byte slot stride, so none needs a conversion for this change:

| Call | Handler writes | Effect of 64-bit slots on a 32-bit target |
|---|---|---|
| 95 `MemInfoBuf` | `u64` at 0, 8, 16; `u32` at 24 and 28 | now matches; it did not before |
| 6 `TaskInfoBuf` | `u64` at 0 and 8, `u8` at 16 and 17, `u64` at 24 and 32, `u32` at 40 | the C layout differs from slots from field 3 on, on every target; not changed here |
| 80, 81 `DeviceInfoBuf` | bytes and `u16` at packed C offsets | same |
| 82 `DeviceGrant` | packed C offsets, 120 bytes | same |
| 77 `NetIfInfo` | nothing; the handler takes scalars and ignores the pointer | none |
| 84 `[u64; 2]` | `u64` at 0 and 8 | none; an array, not a struct block |

The three mismatches that exist on every target come from the handlers using
the C layout (`@repr(C)`) while the LLVM backend has no code for that
attribute. They are outside this change.

**Where the implementation differs from sections 3 and 7**

- On a 32-bit target the constructor untags the `rt_alloc` result **and yields
  the untagged address.** The raw tuple index path never removes a tag.
- The tuple stride is not selected by the MIR type. When a base has no recorded
  element type, `llvm_gep_element_type` returns `i64` instead of `ptr`, on 32-bit
  targets only. That covers tuple bases known only by their HIR type. It applies
  to every such untyped base; by reading, arrays and slices use runtime calls
  and declared pointers carry their element type, so only slot blocks reach it.
- `translate_load` had the same class of defect. The load of a `mut i64`
  parameter had no recorded type and was emitted as `load i32`, which lost the
  upper half. On 32-bit targets the pointer's recorded element type now decides.
  The value test found this; the compiler built before the fix failed 3 of 51
  checks on ARM32 and RISC-V 32.
- The harness is `test/fixtures/compiler/llvm_32bit_slots/run.shs`, not the
  script section 7 named as a candidate.

**Evidence** (self-hosted compiler SHA-256 `20251b0064eb...`, LLVM 23.1.0), as
recorded by the session that made the change. Section 13 says what a second
session repeated.

| Check | Result |
|---|---|
| Value test before the change (compiler `c977f89e6f12...`) | host 51/51; ARM32 and RISC-V 32 do not compile, `invalid cast opcode` |
| Value test after, executed on QEMU `virt` (Cortex-A15, RISC-V 32), with a raw and a tagging allocator | host, ARM32 and RISC-V 32: 51/51 each |
| ARM32 `context.spl` against C-layout providers, executed on QEMU, both allocators | 55/55 |
| x86_32 `context.spl` logic: a copy with its `x86` condition switched to `arm`, stand-in providers, executed on ARM32 QEMU; not committed | 27/27 |
| LLVM IR for `aarch64`, `x86_64` and `riscv64`, 9 fixtures each | 27 of 27 identical after replacing the source-snapshot hash in one debug path. A tenth fixture does not compile before or after. The two compilers come from different base commits |
| ARM32 `context.spl` with the kernel lane's flags | before: rejected by the borrow checker; after: builds |
| `cosmos_nfc_ecc.spl` for ARM | builds as an object; its undefined symbols still fail the board's gate |

x86_32 `context.spl` did not build with the kernel lane's flags before the change:
its 526-file closure stops on unresolved names in unrelated files
(`kernel/ipc/syscall_file.spl:167`, `syscall_ipc.spl:55`).

**Found and not changed.** A struct method named `create` is compiled without a
receiver parameter, but a call through an instance still passes the receiver, so
every argument shifts by one. `src/os/kernel/arch_adapt/x86_32/context.spl:16`
calls it that way. It is independent of slot width.

**Not executed:** the assembly context switch itself, any kernel boot, and the
order of the suspended mark against a real transfer on x86_32.

**Still not verified:** products outside this repository; the `[S]` citations
not listed above; hosted 32-bit targets and `Wasm32`, whose runtime was not read.

## 12. Who reaches the old context files (2026-12-23)

Searched: `ormastes/simple` at `3b44dd8cf2f` (`src/os`, `examples/09_embedded`,
`src/runtime`, `src/lib/nogc_async_mut_noalloc`, `src/app`, `src/compiler`,
`test`; Simple, C and assembly) and `ormastes/simple-os` main at `0cbe745`. This
is a search of the text, not a run.

| Code | Reached from |
|---|---|
| `Arm32ContextSwitch.switch`, `save_current`, `restore` | nothing. The type is a field of `Arm32Hal`; nothing calls `create_arm32_hal` |
| `X86_32ContextSwitch.switch`, `save_fpu`, `restore_fpu` | `arch_adapt/x86_32/context.spl`, which nothing imports, and the hosted case in `x86_32_context_spec.spl`, where `switch` does nothing. `x86_32/user_entry.spl` imports the type and does not use it |
| `rt_x86_32_context_switch` | besides the above, `rt_x86_32_context_roundtrip_probe` in C, which `initrd_fs_exec_probe_entry.spl` calls. It passes its own C structs |
| `rt_arm32_context_roundtrip_probe` | `arm32/fs_exec_entry.spl`. It passes its own C struct |
| `Rv32ContextSwitch` | nothing, and its three providers do not exist |
| Struct or tuple by value in an `extern` | only functions written in Simple, or with no provider on a 32-bit target (`rt_rv32_sbi_call`) |

So no kernel in either repository gives C or assembly a Simple context struct
today, and the slot width changes no running kernel. A kernel that starts to use
the frozen `context.spl` files with this backend would be wrong: SP and PC would
be read from the upper halves of other fields.

## 13. Repeated by a second session (2026-12-23)

Host: linux_aarch64. "Without" is Stage 2 `c977f89e6f12...`, which lacks the
change. "With" is `20251b0064eb...`. Neither compiler was admitted. The second one
was built with the Rust seed from `76dfb979703` plus the then uncommitted edits;
its compiler sources are taken to be those of `24f59a03b31`, because none of them
is newer than the link. The commit that lands has not been built as a compiler.
The two differ in more than this change.

| Check | Without | With |
|---|---|---|
| Value test (`run.shs`), host | 51/51 | 51/51 |
| Value test, ARM32 and RISC-V 32, raw and tagging allocator | does not compile | 51/51 in each of 4 runs |
| LLVM IR for `aarch64`, `x86_64`, `riscv64`, 7 modules each | | 21 of 21 identical, with hashes and snapshot names replaced |
| SimpleOS text and code point kernels, ARM32 and x86_32, `-kernel` boot | 4/4 | 4/4 |
| `llvm_gep_element_width_spec.spl`, seed | 12/13 | 13/13 |
| `llvm_struct_word_store_width_spec.spl`, seed | 4/5 | 5/5 |
| `llvm_tagged_aggregate_field_spec.spl`, seed | 1/2 | 2/2 |

For the specs, "without" is the merged branch with the two backend files of
release/1.0.0. The case that fails in each is the one for a 32-bit target.

The kernels show no regression; they also pass without the change, so they do not
prove it. Not repeated: the ARM32 and x86_32 context cases, the kernel lane build
of `context.spl` and the Cosmos build.

**The 51 checks missed a case.** None of them had an arithmetic field followed by a
nested struct. The nested struct is checked for nil, which splits the constructor
into several blocks, so the computed field gets a stack slot. The temporary behind
a slot has no declared type, and `translate_binop` then used the native integer:
on a 32-bit target `p.k + extra` was computed on `i32` and sign-extended into the
slot. The same happened without a struct, as in `(a - b) + (if c > 5: 1 else: 2)`;
release/1.0.0 has that fault too. `remember_slot_temps` now gives the temporary
of an `i64` slot its type when the native integer is narrower. `slot_cases.spl` has
seven more checks (500 to 506), 58 in total.

Run on 2026-12-23 without building a compiler: the Rust seed interpreted the compiler
sources of each tree and wrote the LLVM IR of `slot_cases.spl`; clang 23 compiled it
with `slot_harness.c`. "With" is this branch with release/1.0.0 `614c1c3b490` merged
in; "before" is the branch without this last change; "release" is `614c1c3b490`.

| Check | Release | Before | With |
|---|---|---|---|
| 58 checks, 64-bit host | 58/58 | 58/58 | 58/58 |
| 58 checks, ARM32 on QEMU, raw and tagging allocator | does not compile | 53/58, wrong values | 58/58 |
| 58 checks, RISC-V 32 on QEMU, raw and tagging allocator | does not compile | 53/58, wrong values | 58/58 |
| LLVM IR for `x86_64`, `aarch64` and `riscv64` | same as "with", byte for byte | see below | |
| `llvm_struct_word_store_width_spec.spl`, seed | | 5/6 | 6/6 |

The failing checks are 500 and 503 to 506. "Before" was taken from an older release
merge, so its 64-bit IR was compared with the branch at that point, and is the same
too. `run.shs` itself, which needs a self-hosted compiler, did not run with the new
checks.
