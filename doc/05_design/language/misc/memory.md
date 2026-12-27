# Memory Design: GC + Manual Cooperation

> **Version:** 2.1
> **Last Updated:** 2026-12-27
> **Related:** `doc/03_plan/manual_memory_safety_plan.md`, `doc/03_plan/compiler/memory_model/unified_memory_model_plan.md`, `doc/04_architecture/adr/ADR-009-owner-decisions-memory-model-unit-u64-2026-12-27.md`

## Overview

Simple uses a **no-GC ownership model by default** across all engines (see [ADR-009](../../../04_architecture/adr/ADR-009-owner-decisions-memory-model-unit-u64-2026-12-27.md) and [unified_memory_model_plan.md](../../../03_plan/compiler/memory_model/unified_memory_model_plan.md)):
1. **Value kinds (`struct`, `array`, `dict`, `tuple`, `enum`, `Option` payloads)** — independent value semantics; parameters default to read-only short borrows (mutation requires `mut`); move when source is dead, copy + paired deterministic drop only when both live; no CoW write barriers on mutable value arrays.
2. **Classes (`class`)** — counted, thread-confined, shared mutable references (explicit opt-in via the `class` keyword); `&C` is the opt-in unique form.
3. **Explicit pointer sigils (Manual Domain)** — `&T`, `*T`, `@T`, `-T`, `+T` below retain their meanings.
4. **GC Domain (legacy doc section below)** — **Not Implemented** on any engine (see `OD1` in `ADR-009`).

---

## Pointer Types

| Syntax | Name | Domain | Ownership | Mutation | Thread-Safe |
|--------|------|--------|-----------|----------|-------------|
| `V` (`struct`/`array`/`dict`/`tuple`/`enum`) | Value | Default (no-GC) | Single owner (move-when-dead / copy+drop) | Via `mut` param borrow | Move or deep-copy |
| `C` (plain `class`) | Class Reference | Default (no-GC) | Counted, shared, thread-confined (`&C` unique) | Shared mutable (mutating calls reach instance) | No (`@C` across threads) |
| `T` | GC Reference *(Not Implemented)* | GC *(Not Implemented)* | Not implemented (see `ADR-009` `OD1`) | N/A | N/A |
| `&T` | Unique | Manual | Single owner | Via `mut` | N/A |
| `*T` | Shared (Rc) | Manual | Ref-counted | Read-only (COW) | No |
| `@T` | Atomic (Arc) | Manual | Atomic ref-counted | Read-only (COW) | **Yes** |
| `-T` | Weak | Manual | Non-owning | N/A | Depends |
| `+T` | Handle | Manual | Pool-managed | Via pool | N/A |

**Note:** `ADR-009` (`OD1`/`OD2`, 2026-12-27) supersedes the legacy GC-default wording below:
- **No tracing or moving GC is implemented in any engine.** No-GC ownership is the default everywhere.
- **Value kinds** (`struct`, `array`, `dict`, `tuple`, `enum`) default to read-only short borrows as parameters and independent ownership on share/return.
- **Plain `class` types** are counted, thread-confined, shared mutable references; `&C` selects unique ownership; `-C` (weak upgrading to `C?`) breaks reference cycles (`ADR-009` `[S5]`).
- **Typed `unit`/`newtype` and `u64`** remain unboxed (`#[repr(transparent)]`-equivalent); only dynamic `any` escapes carry `RT_VALUE_HEAP_UNIT` (`0x554E5431U`) / existing `RT_VALUE_HEAP_UINT` (`0x55494E54U`, with `u64 < 2^60` inline via `TAG_INT`; see `ADR-009` `[S6]`–`[S10]`).

**Reference Capabilities:**

| Keyword | Symbol | Name | Aliasing | Transferable |
|---------|--------|------|----------|--------------|
| (none) | `T` | Shared (Imm) | Multiple readers | Copy |
| `mut` | `mut T` | Exclusive (Mut) | Single writer | No |
| `iso` | `~T` | Isolated (Iso) | No aliasing | **Move** |

Capabilities can combine with pointer types:
- `~@Data` - Isolated atomic pointer (thread-safe + transferable)
- `mut *Data` - Mutable shared pointer (single writer to Rc)

---

## GC Domain (Default) — Not Implemented (`ADR-009` `OD1`)

> **Status (2026-12-27):** **Not Implemented.** No Simple engine implements a tracing or moving garbage collector (there are no stack maps, and tracing GC conflicts with `@noalloc`, FFI, SimpleOS, and JTAG remote payloads). This section is retained for historical reference only; see `ADR-009` and `doc/03_plan/compiler/memory_model/unified_memory_model_plan.md` for the implemented no-GC ownership contract.

```simple
# Default: GC-managed allocation
val player = Player { name: "Hero", hp: 100 }
val copy = player    # GC handles sharing
```

- Values allocated via `GcAllocator`
- Tracing via Abfall backend
- Non-deterministic finalization
- CLI: `--gc=on` (default)

---

## Manual Domain (Opt-in)

### Unique Pointer (`&T`)

```simple
# Single owner, RAII
val owner: &Data = new(&) Data(42)
val moved = move owner    # Explicit transfer
# owner is now invalid
```

- Exactly one owner at a time
- Move-only (no implicit copy)
- Freed deterministically at scope end

### Shared Pointer (`*T`)

```simple
# Reference counted, read-only
val shared1: *Data = new* Data(42)
val shared2 = shared1    # Refcount incremented

# Mutation via COW pattern
val updated = shared1.with_value(100)
```

- Multiple owners via refcount
- Read-only in safe code
- COW for updates (returns new `*T`)

### Weak Pointer (`-T`)

```simple
# Non-owning, breaks cycles
val shared: *Node = new* Node(1)
val weak: -Node = weak_of(shared)

match weak.upgrade():
    case Some(strong): use(strong)
    case None: log "Node freed"
```

- Does not keep object alive
- Must upgrade before use
- Returns `Option<*T>`

### Handle Pointer (`+T`)

```simple
# Pool-managed, slot + generation
handle_pool Enemy:
    capacity: 1024

val h: +Enemy = new+ Enemy(hp: 100)
match Enemy.handle_get_mut(h):
    case Some(e): e.hp -= 10
    case None: log "Invalid handle"
```

- Lightweight ID into global pool
- Generation validates stale handles
- Ideal for entity systems

---

## Domain Interop

**Explicit conversions required:**

```simple
# GC -> Manual
val gc_val: Data = Data(42)
val unique: &Data = clone_unique(gc_val)
val shared: *Data = clone_shared(gc_val)

# Manual -> GC
val manual: &Data = new(&) Data(42)
val gc_val: Data = into_gc(move manual)
```

- No implicit mixing between domains
- Compiler enforces explicit conversions
- Type checker validates pointer kinds

---

## Safety Rules

### Rule 1: No Shared Mutation

```simple
val shared: *Data = new* Data(0)
# shared.value = 10        # Error: shared mutation
val updated = shared.with_value(10)  # OK: COW
```

### Rule 2: No Implicit Unique Copy

```simple
val unique: &Box = new(&) Box(42)
# val copy = unique        # Error: implicit copy
val moved = move unique    # OK: explicit move
val cloned = unique.clone()  # OK: explicit clone
```

### Rule 3: No Escaping Borrows

```simple
fn bad() -> &Data:
    val local: &Data = new(&) Data(42)
    return local           # Error: escapes scope

fn good() -> Data:
    val local: &Data = new(&) Data(42)
    return move local      # OK: ownership transfer
```

### Rule 4: Mut Requires Exclusive Access

```simple
fn update(data: mut Data):   # Exclusive access
    data.value = 10          # OK

fn read(data: Data):         # Shared access
    # data.value = 10        # Error: no mut
```

### Rule 5: Isolated Requires No Aliases

```simple
fn bad(data: ~Data):
    val copy = data        # Error: iso can't be aliased
    pass

fn good(data: ~Data):
    val moved = move data  # OK: ownership transfer
    pass
```

---

## Implementation

### Layout/ABI

- **`common::gc`**: `GcAllocator`, `GcHandle<T>`, `GcRoot`
- **`common::manual`**: `Unique<T>`, `Shared<T>`, `WeakPtr<T>`, `HandlePool`, `Handle<T>`
- **`runtime::memory`**: `gc` (Abfall), `no_gc` (boxed, no collection)

### Compiler Lowering

| Type | Lowering |
|------|----------|
| `T` | `GcAllocator::alloc_bytes` |
| `&T` | Stack/heap malloc + RAII drop |
| `*T` | `Rc<T>` (refcounted struct) |
| `@T` | `Arc<T>` (atomic refcount, thread-safe) |
| `~T` | Capability marker (compile-time, erased) |
| `-T` | Weak refcount |
| `+T` | Pool slot + generation |

---

## Migration (Phased)

See `doc/03_plan/manual_memory_safety_plan.md` for details.

| Phase | Goal | Status |
|-------|------|--------|
| 1. Warnings | Identify violations | In Progress |
| 2. Refactor | Fix all warnings | Planned |
| 3. Strict | Default strict mode | Planned |
| 4. Legacy | Deprecated escape | Planned |

---

## Testing

```bash
# GC logs
simple run --gc-log script.spl

# Memory warnings
simple check --memory-warnings src/

# Debug lifecycle
simple run --debug-lifecycle script.spl

# Debug refcount
simple run --debug-rc script.spl
```

---

## Related Documents

- **Plan:** `doc/03_plan/manual_memory_safety_plan.md`
- **Architecture:** `doc/04_architecture/language/memory_model_implementation.md`
- **Spec:** `doc/06_spec/feature/language/memory_spec.md`
- **Tests:** `simple/std_lib/test/features/types/memory_safety_spec.spl`

---

## Lean Verification (TODO)

### Isolated Capability Verification

- [ ] **Aliasing Invariant**: Prove `iso T` values have exactly one owner
- [ ] **Transfer Safety**: Prove `move` transfers preserve isolation
- [ ] **Downgrade Correctness**: Prove `iso -> mut -> imm` preserves safety
- [ ] **Actor Message Safety**: Prove actor messages with `iso` are data-race free
- [ ] **No Upgrade**: Prove `imm -> iso` and `mut -> iso` are impossible

### Arc Verification

- [ ] **Atomic Refcount**: Prove refcount operations are atomic
- [ ] **Thread Safety**: Prove `@T` can be safely shared across threads
- [ ] **Weak Upgrade**: Prove weak upgrade is atomic and safe

See `doc/todo/lean_iso_verification.md` for detailed proof obligations.
