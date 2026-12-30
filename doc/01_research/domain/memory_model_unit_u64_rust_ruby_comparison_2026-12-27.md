# Domain Research: Memory Model, Unit/Newtype, `u64`, and Symbol Mangling — Rust & CRuby Comparison

- **Date:** `2026-12-27`
- **Baseline SHA:** `e80f9d00b97d4268f4c0b7b234ab0438d0afa170` (`origin/release/1.0.0`)
- **Decision Target:** [ADR-009](../../04_architecture/adr/ADR-009-owner-decisions-memory-model-unit-u64-2026-12-27.md)
- **Governing Plan:** [unified_memory_model_plan.md](../../03_plan/compiler/memory_model/unified_memory_model_plan.md)
- **Evidence Context:** [w3_join_u64print_unitcast_p1_2026-12-27.md](../../08_tracking/evidence/w3_join_u64print_unitcast_p1_2026-12-27.md)

---

## 1. Purpose

Evaluate the three remaining owner decisions for Simple `1.0.0` (`D1` memory model & M6, `D2(B)` unit/newtype runtime representation, `D3(A)` `u64` in dynamic `any`) plus the structural follow-up to `ADR-007` (symbol collisions) against **Rust** (primary systems/safety/perf reference) and **CRuby / YJIT** (secondary tagged-value/runtime-header reference).

---

## 2. Rust Comparison (Primary Reference)

### 2.1 `#[repr(transparent)]` Newtypes & Zero-Cost ABI Guarantees
- In Rust, a single-field struct or single-variant enum marked `#[repr(transparent)]` (one non-ZST field plus any number of 1-aligned ZSTs) is **guaranteed to share identical size, alignment, and calling-convention ABI** with its inner field across x86_64, ARM64, and `extern "C"` FFI.
- By contrast, untagged 1-field heap records (Simple's pre-ADR-009 Decision 48 lowering) pay an unnecessary heap allocation and indirection **and** lose type identity when crossing into untyped `any` / `RuntimeValue`, causing `fn raw(x) -> i64: x as i64` on a unit value to return a raw heap pointer.
- **Simple Mapping (`D2(B)`):** Keep typed `unit`/`newtype` 100% transparent/unboxed on typed hot paths and FFI boundaries; box with a compact `BOXED_UNIT` runtime header tag **only** when escaping into dynamic `any` / untyped `RuntimeValue`.

### 2.2 Ownership, Move, `Copy` vs. `Clone`, and `Drop`
- Rust assigns every value a single owner; assignment/call of non-`Copy` types is a **shallow bitwise move** (invalidating the source with zero heap allocation).
- Implicit deep copies are rejected because they violate performance transparency ("no hidden `O(n)` traps") and, when mixed with `Drop`, risk double-free bugs.
- Types cannot implement both `Copy` and `Drop`. Explicit `.clone()` marks potentially expensive duplication; `Drop` frees deterministically at scope exit / overwrite with zero tracing GC pauses.
- **Simple Mapping (`D1`, `OD1–OD11`):**
  - Value parameters default to **read-only short borrows** (Rule 4 — zero copy on calls; mutation requires `mut`).
  - Mutable value kinds (`struct`, `array`, `dict`, `tuple`, `enum`) use **move when dead, copy + paired deterministic drop only when both live** (Rule 1 + §6).
  - Returning ownership transfers to caller (callee copies borrowed param unless moved, Rule 5).
  - **Hard safeguard:** Never emit a new implicit copy without its paired deterministic release; preserve `for_loop_struct_copy_elision_spec.spl` and `@noalloc` / remote-payload invariants.

### 2.3 Dynamic Escape (`dyn Any`) & `v0` Symbol Mangling
- Rust keeps static values unboxed and uses explicit type-id / vtable metadata only at the `Any` / trait-object boundary.
- Rust's `v0` symbol mangling encodes the full crate/module path into every non-`extern "C"` linker/JIT symbol, structurally eliminating flat-table collisions.
- **Simple Mapping:** Keep `ADR-007` single-owner consolidation + re-exports for `1.0.0`, and adopt module-qualified symbol mangling (`module_path__symbol`) for non-`extern "C"` JIT/native symbols as the permanent structural fix.

---

## 3. CRuby / YJIT Comparison (Secondary Reference)

### 3.1 `VALUE` Pointer Tagging & `Fixnum` → `Bignum` Promotion
- CRuby represents every dynamic value as a `VALUE` word. Small immediates (`Fixnum`, `true`, `false`, `nil`) use low tag bits with zero heap allocation; integers exceeding the immediate bit width promote automatically to a heap-allocated `Bignum` with a runtime type tag.
- **Simple Mapping (`D3(A)`):** Simple's typed `u64` and packed `[u64]` remain raw 64-bit unsigned values with zero overhead. Only when a `u64` escapes into dynamic `any` / `RuntimeValue` (including values `>= 2^61` that overflow signed `i61` immediates) does it box as `BOXED_U64` (`VAL_U64`), preserving full 64-bit unsigned precision across `rt_tagged_add`, comparisons, and printing.

### 3.2 `RBasic.flags` Unified Compact Object Header
- Every CRuby heap object starts with `RBasic { VALUE flags; VALUE klass; }`, where `flags` encodes the object kind (`T_OBJECT`, `T_STRUCT`, `T_DATA`, `T_BIGNUM`, etc.) enabling O(1) bitmask dispatch without separate vtable indirections or per-type runtime registries.
- Ruby 3.2's `Data.define` also explicitly distinguishes immutable value objects from mutable reference/struct objects for cleaner equality (`==`/`eql?`) and hashing.
- **Simple Mapping (`todo #1221` + `D2(B)` + `D3(A)`):** Reserve a single compact, non-overlapping header kind space in `src/runtime/runtime_native.c`:
  1. `CLASS` (reference identity hash/eq)
  2. `STRUCT` (structural value hash/eq per `todo #1221`)
  3. `BOXED_UNIT` (unboxed in typed code; tagged on `any` escape per `D2(B)`)
  4. `BOXED_U64` (unboxed in typed code; tagged on `any` escape per `D3(A)`)

### 3.3 Why Simple Rejects CRuby-Style Array CoW (`RARRAY_SHARED_ROOT`)
- CRuby arrays share backing buffers via `shared_root` reference counts and intercept every mutating write (`push`, `[]=`, etc.) to copy lazily.
- Under native execution and multi-process servers, `shared_root` adds:
  - Per-write branch + refcount inspection overhead on hot mutation loops.
  - Extra metadata pointers and delayed latency/memory spikes when a write breaks CoW.
  - OS fork-CoW page dirtying under concurrent workers (compounding JIT code-cache RSS like YJIT's).
- **Simple Mapping (`D1`):** Do **not** add `RARRAY_SHARED_ROOT`-style CoW write barriers to mutable value arrays. Static borrow-by-default + move-when-dead + deterministic drop achieves higher steady-state throughput, predictable latency, and `@noalloc` / SimpleOS compatibility.

---

## 4. Synthesis Matrix

| Decision | Rust Primary Lesson | CRuby Secondary Lesson | Chosen Simple Rule |
|---|---|---|---|
| `D1` (`OD1–OD11`) | Move-by-default, borrow params, RAII `Drop`, no hidden copies | Reject `RARRAY_SHARED_ROOT` CoW write barriers on mutable arrays | Borrow params, move when dead, copy + paired drop only when both live; `class` = counted shared ref |
| `D2(B)` (`unit`/`newtype`) | `#[repr(transparent)]` zero-cost ABI | Tag only on heap-boxed escape (`RBasic.flags`) | Unboxed in typed code; `BOXED_UNIT` only on `any`/untyped escape |
| `D3(A)` (`u64` in `any`) | Unboxed raw `u64` / packed `[u64]` | `Fixnum` → `Bignum` promotion on overflow | Unboxed in typed code; `BOXED_U64` (`VAL_U64`) on `any` escape (full 64-bit unsigned) |
| `todo #1221` Header | Zero overhead on statically typed ops | `RBasic.flags` single O(1) bitmask kind | Non-overlapping `CLASS`, `STRUCT`, `BOXED_UNIT`, `BOXED_U64` header kinds |
| Symbol Collisions | `v0` module-qualified mangling | — | `ADR-007` single-owner dedup for `1.0.0` + module-qualified mangling roadmap |

---

## 5. References

- *The Rust Reference* — `#[repr(transparent)]` layout and ABI guarantees
- *The Rustonomicon* — Type layout, ownership, `Copy`, `Clone`, and `Drop`
- CRuby internals — `VALUE` tagged pointers, `RBasic.flags`, `T_STRUCT`/`T_DATA`, `Data.define`, `RARRAY_SHARED_ROOT`, and YJIT memory trade-offs
- [unified_memory_model_plan.md](../../03_plan/compiler/memory_model/unified_memory_model_plan.md)
- [ADR-007-owner-decisions-2026-11-09.md](../../04_architecture/adr/ADR-007-owner-decisions-2026-11-09.md)
- [ADR-009-owner-decisions-memory-model-unit-u64-2026-12-27.md](../../04_architecture/adr/ADR-009-owner-decisions-memory-model-unit-u64-2026-12-27.md)
