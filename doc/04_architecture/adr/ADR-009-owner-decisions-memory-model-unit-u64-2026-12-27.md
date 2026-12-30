# ADR-009: Memory Model (`OD1–OD11`), Transparent Unit/Newtype, Boxed `u64` in `any`, and Unified Runtime Header Kinds

**Date:** 2026-12-27
**Status:** Accepted — Carbon Robustness & Perf Review **`PASS_WITH_SAFEGUARDS`** (`2026-12-27`, audited at `5c5393a6f6c7`)

## Context

On `release/1.0.0`, the remaining essential `P1` compiler/runtime blockers collapsed to three cross-cutting design decisions (plus the structural follow-up to `ADR-007` for duplicate co-compiled symbols):

1. **D1 (Memory Model & M6 Ownership):** Five `P1` bugs (`native_dropped_array_never_freed_rc78_2026-12-23`, `native_array_store_shares_source_2026-12-23`, `native_returned_struct_is_not_copied_2026-12-26`, `native_record_element_binding_shares_2026-12-23`, `native_returned_array_param_aliases_caller_2026-12-23`) depend on finalizing `doc/03_plan/compiler/memory_model/unified_memory_model_plan.md` Rules 1–12 and `OD1–OD11`.
2. **D2 (Unit/Newtype Representation):** Under Decision 48, `unit`/`newtype` values were lowered as untagged 1-field heap records, causing untyped `as` casts (`fn raw(x) -> i64: x as i64`) to leak a raw heap pointer (`native_untyped_param_cast_of_unit_gives_address_2026-12-25`).
3. **D3 (`u64` in Dynamic `any`):** Packed `[u64]` and `rt_array_concat` are repaired, but `u64` values escaping into dynamic `any`/`RuntimeValue` (especially `>= 2^61`) lack an unsigned tagged representation across C, Simple Core, and Rust seed runtimes (`native_declared_list_of_u64_prints_address_2026-12-24`).
4. **Unified Header Kinds (`todo #1221`):** `dict_struct_key_identity_keyed_copied_key_misses_2026-09-13` and the three `seed_*` struct-copy `P1` bugs require distinguishing `struct` (value hash/eq) from `class` (identity hash/eq) in the runtime header.

A comparative research review against **Rust** (primary) and **CRuby / YJIT** (secondary) is recorded in [memory_model_unit_u64_rust_ruby_comparison_2026-12-27.md](../../01_research/domain/memory_model_unit_u64_rust_ruby_comparison_2026-12-27.md).

## Decision

1. **D1 — Adopt `unified_memory_model_plan.md` Rules 1–12 & `OD1–OD11`:**
   - **Mutable value kinds** (`struct`, `array`, `dict`, `tuple`, `enum`, `Option` payloads) have independent value semantics on every engine.
   - **Classes** are counted, thread-confined, shared mutable references (explicit opt-in via the `class` keyword); `&C` is the opt-in unique form.
   - **Parameters** of value kinds default to read-only short borrows (zero copy); mutation requires `mut` (exclusive borrow).
   - **Returns** transfer ownership to the caller (callee copies a returned borrowed parameter unless moved).
   - **Deterministic release** runs once at owner death (scope exit, overwrite, container removal). No tracing or moving GC is used; `memory.md`'s "GC Domain (Default)" is marked **Not Implemented**.
   - **No CRuby-style `RARRAY_SHARED_ROOT` CoW write barriers** on mutable value arrays (no hidden per-write refcount/branch overhead or fork-CoW churn).
   - **No hidden copy without paired drop:** never emit a new implicit copy without its paired deterministic release.
   - **`@noalloc` and remote-payload profiles** remain strictly free of hidden heap allocations and runtime calls.

2. **D2(B) — Transparent Unboxed Typed `unit`/`newtype`, Tagged Only on `any` Escape:**
   - Following Rust `#[repr(transparent)]`, statically typed `unit`/`newtype` values keep identical size, alignment, and register/FFI ABI as their single inner field (zero heap allocation, zero tag check on typed hot paths).
   - Only when escaping into dynamic `any` / untyped `RuntimeValue` is the value wrapped with the `BOXED_UNIT` runtime header kind so untyped `as` casts, equality, hashing, and printing never return a raw heap pointer.
   - Preserves `test/01_unit/compiler/mir/optional_scalar_static_some_spec.spl`.

3. **D3(A) — Unboxed Typed `u64` / Packed `[u64]`, Reuse `RT_VALUE_HEAP_UINT` on `any` Escape:**
   - Statically typed `u64` and packed `[u64]` remain raw 64-bit unsigned values with zero boxing overhead.
   - Following CRuby's `Fixnum` → `Bignum` promotion pattern, small `u64 < 2^60` use `TAG_INT` immediate (`rt_value_u64_compact`, matching `spl_core_slot_value`, zero heap alloc); `u64 >= 2^60` escaping into dynamic `any` / `RuntimeValue` reuse the **already-implemented** `RT_VALUE_HEAP_UINT = 0x55494E54U` (`"UINT"`, Rust `HeapObjectType::UInt = 0x1D`).
   - All 4 engines (C `runtime_native.c`/`runtime_any_ops.c`, Simple Core `core_values.spl`, Rust `tagged_add_tests.rs`, and pure-Simple `OperatorValue::UInt(u64)`) must enforce **one** consistent mixed-sign / overflow policy for `u64 >= 2^63` (never silently reinterpreting `u64 >= 2^63` as negative `int64_t`).

4. **Unified Runtime Representation Reality (3 Layers — Do NOT Assume In-Band `RBasic` on `STRUCT`/`CLASS`):**
   - **Layer 1 (`RuntimeValue` low 3-bit tags, `runtime_native.c:294-302`):** `TAG_INT=0x0`, `TAG_HEAP=0x1`, `TAG_FLOAT=0x2` (legacy decode-only), `TAG_SPECIAL=0x3`. Erased native paths pass raw odd `i64 >= 4096` words matching `TAG_HEAP`; **never dereference `ptr = raw & ~7` before proving registry or slab membership**.
   - **Layer 2 (Registered `RtCore*` in-band headers):** Leaf boxes (`STR1`, `FLT1`, `INT1`, existing `UINT = 0x55494E54U`, and new `RT_VALUE_HEAP_UNIT = 0x554E5431U` / `"UNT1"` carrying `{ kind, transient_scope_id, unit_type_id, inner_tagged_val }` so `Dist(5) != Len(5)` and `Dist(5) != 5`) plus container/sync kinds (`ARRAY`, `DICT`, `ENUM`, `CLOSURE`, `MUTEX`, `RWLOCK`).
   - **Layer 3 (Headerless raw `STRUCT`/`CLASS` allocations):** Offset `+0` is user `field_0` (or `vtable_ptr`), **not** a header word. Encode `STRUCT` vs `CLASS` **out-of-band** in `RtStructTypeEntry` (`struct_type_registry_impl.h`) on both construction and copy (propagating `type_id` via `rt_struct_type_id(src)` even when the struct type is not imported locally).

5. **Symbol Collision Roadmap (`ADR-007` Follow-Up):**
   - Retain `ADR-007` single-owner consolidation (pure contracts in `src/lib/common/`, single canonical runtime owner, compatibility re-exports, zero removed public symbols) for `1.0.0`.
   - Use an **injective length-prefixed or escaped mangling grammar** (NOT unescaped `module_path__symbol`, which collides with underscores and `"{Type}__{method}"`), exempting `extern "C"`, `@no_mangle`, `rt_*`, and `__simple_runtime_*`, resolving `export use` chains to defining owners, and bumping the `.smf` header version when activated.

## Rationale

- **Rust alignment:** Zero-cost typed abstractions (`#[repr(transparent)]`, unboxed `u64`, move-by-default, read-only borrows, deterministic `Drop`) avoid hidden `O(n)` copies, double-frees, and GC pauses.
- **CRuby alignment:** Tagging only at the dynamic heap-box boundary (`Fixnum`→`Bignum`, `RBasic.flags`) gives 100% dynamic safety with O(1) dispatch while keeping statically typed hot paths completely unboxed.
- **CoW rejection:** Static borrow + move-when-dead outperforms `RARRAY_SHARED_ROOT` CoW write barriers on native mutation loops and SimpleOS/embedded targets.

## Alternatives Considered

| Option | Pros | Cons |
|---|---|---|
| Tracing / moving GC | Simple aliasing story | No stack maps in any engine; breaks `@noalloc`, FFI, SimpleOS, JTAG remote payloads |
| CRuby `RARRAY_SHARED_ROOT` CoW arrays | Cheap lazy slices | Per-write branch + refcount overhead, late copy spikes, fork-CoW churn |
| Untagged heap `unit` (old Decision 48) | Uniform 1-field record lowering | Heap alloc on typed hot paths; untyped `as` returns raw heap pointer |
| Refuse dynamic `any` arithmetic on `u64` (`D3(B)`) | Smaller runtime surface | Breaks dynamic printing/containers mixing `u64` with `any` |
| **Chosen: `D1 (OD1–OD11)` + `D2(B)` + `D3(A)` + `RBasic.flags`-style kinds** | Zero typed hot-path overhead; deterministic drop; full 64-bit `u64`; zero pointer-as-int leaks | Requires coordinated header flags across C runtime, Rust seed, and pure-Simple backends |

## Consequences

**Positive:**
- Eliminates silent pointer-as-integer leaks, signed `i61` truncation of `u64 >= 2^61`, and unboxed-vs-boxed parity drift across interpreter, JIT, and native backends.
- Preserves zero-cost typed performance for `unit`, `u64`, read-only value parameters, and `for` loops.
- Unblocks all 5 M6 ownership/drop bugs, `todo #1221` + 3 `seed_*` struct-copy bugs, `native_declared_list_of_u64`, and `native_untyped_param_cast_of_unit`.

**Negative / Trade-offs:**
- Requires coordinated runtime header kind constants across `src/runtime/runtime_native.c`, `src/compiler_rust`, and pure-Simple backends.
- Rule 4 (`mut` on mutated value params) migration size must be measured by lint before converting to a hard compile error.

**Carbon Robustness & Perf Safeguards (Audited `PASS_WITH_SAFEGUARDS`, 2026-12-27 @ `5c5393a6f6c7`):**
- **`[S1]` Deep-clone before buffer drop:** Never pair shallow `memcpy` struct copies with deterministic `rt_array_free` / nested-buffer drop; guard self-assignment (`old_ptr != new_ptr`); drop in reverse declaration order after `defer` on early exits.
- **`[S2]` Unregister on every free:** Atomically remove `ptr` from open transient/session scopes and `rt_struct_types`/`rt_struct_allocs` before `free(ptr)` (`SIMPLE_ARRAY_FREE_QUARANTINE=1` clean).
- **`[S3]` Zero-copy read-only borrows:** `GetField` reads (`s.arr[i]`, `s.arr.len()`, `for x in s.arr`, non-`mut` args) stay `O(1)` borrows; `for_loop_struct_copy_elision_spec.spl` must remain passing; Stage-2 wall-clock & peak RSS `<= +5%`.
- **`[S4]` Post-MIR `@noalloc` & baremetal gate:** `50.mir`/`70.backend` must suppress or reject emitting `rt_alloc*`, `rt_struct_alloc_typed`, `rt_array_copy/free`, `rt_value_*`, and `rt_rc_*` in `@noalloc` / freestanding / SimpleOS / JTAG remote-payload functions.
- **`[S5]` Inline non-atomic RC + `-C` weak cycle breaker:** Document `-C` (`Weak<C>` → `C?`) for plain counted `class` types; elide `rt_rc_retain_value` on `Move`/borrow; replace global `rt_core_heap_lifecycle_lock` + `rt_core_rc_table` hash probe with inline non-atomic `uint32_t` (`UINT32_MAX` for immortal literals) before enabling default `class`/`text` RC roots.
- **`[S6]`–`[S8]` `UNT1` & `rt_value_as_int`:** `RT_VALUE_HEAP_UNIT = 0x554E5431U` stores `(unit_type_id, inner_tagged_val)`; `Unit?` uses `STATIC` `rt_enum_new` (`optional_scalar_static_some_spec.spl`); `rt_value_as_int` decodes `UNT1`/`FLT1`/`TRUE`/`FALSE` and traps on other *registered* heap handles (keeping `value >> 3` strictly for unregistered raw ints).
- **`[S9]`–`[S10]` `UINT` fast-path & unified mixed-sign arithmetic:** Reuse `RT_VALUE_HEAP_UINT = 0x55494E54U`, fast-path `u64 < 2^60` via `TAG_INT`, and enforce one cross-engine mixed-sign / overflow contract across C, Simple Core, Rust seed, and `OperatorValue::UInt(u64)`.
- **`[S12]`–`[S13]` Out-of-band `STRUCT`/`CLASS` + structural field walk:** Never write headers at `[ptr + 0]`; zero-init struct allocations and walk registered field kinds (skipping `vtable_ptr`, handling `f64` `-0.0 == +0.0`, nested structs/text/arrays/enums) rather than raw `memcmp`.
- **`[S15]` Injective symbol mangling:** Length-prefixed/escaped encoding (not unescaped `module_path__symbol`) + `.smf` header version bump + `extern "C"`/`@no_mangle`/`rt_*` exemptions.

## References

- [memory_model_unit_u64_rust_ruby_comparison_2026-12-27.md](../../01_research/domain/memory_model_unit_u64_rust_ruby_comparison_2026-12-27.md)
- [unified_memory_model_plan.md](../../03_plan/compiler/memory_model/unified_memory_model_plan.md)
- [memory.md](../../05_design/language/misc/memory.md)
- [ADR-007-owner-decisions-2026-11-09.md](ADR-007-owner-decisions-2026-11-09.md)
- [w3_join_u64print_unitcast_p1_2026-12-27.md](../../08_tracking/evidence/w3_join_u64print_unitcast_p1_2026-12-27.md)
