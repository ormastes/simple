# ADR-009: Memory Model (`OD1–OD11`), Transparent Unit/Newtype, Boxed `u64` in `any`, and Unified Runtime Header Kinds

**Date:** 2026-12-27
**Status:** Accepted (2026-12-27; owner-approved subject to independent Carbon Robustness & Perf re-review)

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

3. **D3(A) — Unboxed Typed `u64` / Packed `[u64]`, Boxed `BOXED_U64` (`VAL_U64`) on `any` Escape:**
   - Statically typed `u64` and packed `[u64]` remain raw 64-bit unsigned values with zero boxing overhead.
   - Following CRuby's `Fixnum` → `Bignum` promotion pattern, when a `u64` escapes into dynamic `any` / `RuntimeValue` (including values `>= 2^61`), it is boxed with the `BOXED_U64` header kind so full 64-bit unsigned range is preserved across `rt_tagged_add`, comparisons, and printing without signed `i61` truncation.

4. **Unified Compact Runtime Header Kinds (`todo #1221` + `D2(B)` + `D3(A)`):**
   - Following CRuby `RBasic.flags`, reserve a single compact, non-overlapping header kind space in `src/runtime/runtime_native.c` enabling O(1) bitmask dispatch with zero fast-path overhead on scalar/class operations:
     - `CLASS` — reference identity hash/eq
     - `STRUCT` — structural value hash/eq (`todo #1221`)
     - `BOXED_UNIT` — boxed `unit`/`newtype` on `any` escape (`D2(B)`)
     - `BOXED_U64` — boxed full-width `u64` on `any` escape (`D3(A)`)

5. **Symbol Collision Roadmap (`ADR-007` Follow-Up):**
   - Retain `ADR-007` single-owner consolidation (pure contracts in `src/lib/common/`, single canonical runtime owner, compatibility re-exports, zero removed public symbols) for `1.0.0`.
   - Record Rust `v0`-style module-qualified symbol mangling (`module_path__symbol`) for non-`extern "C"` JIT/native symbols as the permanent structural safeguard eliminating flat-table symbol collisions.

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

**Carbon Robustness & Perf Safeguards (Mandatory Verification):**
- Zero extra heap allocation or tag check on statically typed `i64`/`f64`/`u64`/`unit` hot paths.
- Zero copy-without-paired-drop leaks; zero double-free/UAF (`rc78_array_repro_main.spl` + quarantine mode where available).
- `test/01_unit/compiler/mir/for_loop_struct_copy_elision_spec.spl` and `test/01_unit/compiler/mir/optional_scalar_static_some_spec.spl` must remain passing.
- `@noalloc` / remote-payload compile-link checks must emit zero hidden runtime calls.
- **Status gate:** An independent `Gemini Carbon (High)` robustness & perf review will record its verdict receipt against this ADR once a subagent slot opens from the active 9-lane fleet.

## References

- [memory_model_unit_u64_rust_ruby_comparison_2026-12-27.md](../../01_research/domain/memory_model_unit_u64_rust_ruby_comparison_2026-12-27.md)
- [unified_memory_model_plan.md](../../03_plan/compiler/memory_model/unified_memory_model_plan.md)
- [memory.md](../../05_design/language/misc/memory.md)
- [ADR-007-owner-decisions-2026-11-09.md](ADR-007-owner-decisions-2026-11-09.md)
- [w3_join_u64print_unitcast_p1_2026-12-27.md](../../08_tracking/evidence/w3_join_u64print_unitcast_p1_2026-12-27.md)
