# Pointer Layouts (`array_ptr` / `hash_ptr`): Stable-Handle Design

Status: design report, 2026-12-03. **Nothing in this document is implemented.**
Answers the owner question "why can't pointer layouts work? what needs to be
designed". Companion to `node_tree_storage.md` (placements) and
`doc/03_plan/compiler/container/container_attr_profile_collection_status_2026-11-29.md`
(which lists "Pointer layouts: language-blocked on stable element handle across
growth/rehash", line 34).

## 1. The precise problem

The node attribute store (`src/compiler/00.common/data/attribute_schema_v1.spl`)
supports four working placements: `direct` (owner delegate), `column` (dense
array indexed by node id), `array_index` (node holds an `i64` slot into a compact
side array) and `sparse_hash` (`Dict<i64, T?>` keyed by node id). Two more tokens,
`array_ptr` and `hash_ptr`, mean "the node holds a *pointer* to the array slot /
hash entry". They parse (`attr_placement_from_token_v1`, lines 86-89) but every
constructor rejects them (`attr_store_for_token_v1` :265-266,
`attr_store_detached_v1` :291-292, `attr_i64_store_v1` :318-319, and `set` :220)
via `attr_pointer_unsupported_v1` (:111-114, `TODO(node-attr-pointer-layouts)`).

Why a raw reference into the side storage is unsound in safe Simple:

- **Array growth reallocates.** `array_index` grows with
  `self.slots = self.slots.push(Some(value))` (store `set`, ArrayIndex arm). A
  push past capacity copies the buffer; any address taken into the old buffer now
  dangles (no-GC: use-after-free; GC: points at a stale copy that later writes
  never reach, i.e. a silent lost update).
- **Hash rehash moves entries.** `Dict` insert can resize and re-place every
  entry (open addressing moves values; even chained/node maps move bucket
  arrays). A pointer to an entry is invalid after any insert that triggers a
  resize, and after `remove` with backward-shift deletion.
- **Slot reuse (ABA).** `array_index` already recycles retired slots through
  `free` (store `retire` pushes the slot; `set` pops it). A copied slot number or
  pointer that outlives `retire` silently aliases the next occupant. Today this
  is harmless only because the node's index cell is cleared on retire and is the
  sole holder; a pointer layout makes copies the point.
- **GC variant.** Safe Simple has no first-class interior reference type to an
  array element or dict value. Even if the collector never moves objects, an
  interior pointer must keep the whole backing buffer alive and be traced as such;
  nothing in the runtime traces interior pointers today. If any GC lane compacts,
  the pointer must also be updated. **No-GC variant:** the buffer is freed on
  growth, so the pointer is a dangling raw address.
- **Value semantics / snapshots.** Readers share frozen snapshots of a store
  (phase_cell model, header of attribute_schema_v1.spl:13-16). A pointer captured
  from a writer's live buffer must not be observable through a frozen snapshot
  whose buffer is a different (copied) array, and vice versa.
- **Erased-generic native codegen.** `AttributeStoreV1<i64>` already fails on the
  Cranelift native lane (bug `native_erased_generic_optional_return_2026-11-15`,
  node_tree_storage.md:151). Any pointer-typed element would hit the same erased
  `T?` path.

### What `*_ptr` buys over `array_index` / `sparse_hash`

`array_index` already works: node -> `i64` slot -> `slots[slot]`. A pointer
layout would save:

1. **One indirection.** `node.ptr -> value` instead of `node.slot -> slots.base +
   slot*size -> value` (the base load is usually hot, so this is ~1 dependent load
   on a miss).
2. **The bounds check** on `slots[slot]` (and the `Option` presence check if the
   pointer is non-null by construction).
3. **Locality**: for `hash_ptr`, no hashing and probing on every read
   (`sparse_hash` costs a hash + probe per `get`; `Dict` point op is 16-29 ns/op
   in the P2/P7 measurements, status doc line 20).
4. **Independence from the container**: a pointer is usable without passing the
   store object along.

Gains 1-2 are small for `array_ptr` (a few ns, mostly already hidden by the
cache); gain 3 is the real one, and only for `hash_ptr`.

## 2. Design options

| | (a) Generational handle | (b) Stable-address chunked storage | (c) Phase-scoped borrow | (d) Unsafe raw pointer + capability | (e) Alias to array_index / sparse_hash |
|---|---|---|---|---|---|
| Soundness | Sound: stale handle detected (gen mismatch -> `None`) | Sound for growth/rehash; still needs gen or ownership for ABA on reuse | Sound if checker proves no growth while borrow lives | Unsound by construction; trusted boundary | Trivially sound |
| Cost per access | idx bounds check + gen compare + load (~= array_index + 1 compare) | chunk = idx>>k, off = idx&mask: 2 loads; pointer form: 1 load | 1 load, no check (after proof) | 1 load, no check | same as today |
| Memory | +4-8 B gen per slot; handle 8-16 B | chunk directory + tail slack per chunk (<= 1 chunk) | none | none (8 B pointer per node) | none |
| Frozen snapshots / one writer | Fits: handle is a value; snapshot shares slots+gens frozen; writer bumps gens only in its own (phase, module) | Fits if chunks are immutable once frozen (copy-on-write per chunk) | Fits best: borrows end at phase freeze; snapshot is read-only by construction | Breaks unless pointer is invalidated at freeze; must not cross threads | Fits (already used) |
| Native / Cranelift / LLVM | Plain struct of two ints; no new codegen. Needs erased-generic `T?` bug fixed | Pure library; pointer form needs stable-address alloc in runtime | Needs reference type lowering (address-of element) in MIR + all 3 backends | Needs raw element address op (`rt_ptr_*` exists for i64 only) | none |
| Interpreter | Works today (`GenArena` runs interpreted) | Works (library) for index form; pointer form has no interpreter address | Interpreter must model references (no addresses) | Interpreter cannot provide real addresses; emulate as (container, idx) | works |
| Effort | S-M (library exists) | M | XL (language feature) | M, high risk | XS |

### (a) Generational handles into a slab
Node holds `GenHandle{idx, generation}`; the store is a `GenArena<T>`. This is a
**safer `array_index`**, not a faster one: it removes ABA, keeps growth safe
(index survives reallocation), and makes handle copies legitimate. Pieces already
exist: `src/lib/nogc_sync_mut/mem/gen_arena.spl` (`GenHandle` :46, `GenArena<T>`
:51, `alloc` :78, `get` :99, `set` :111, `free` :124) and the i64 pool
`src/lib/gc_async_mut/ptr/handle.spl` (`Handle` :14, `handle_alloc` :54,
`handle_deref` :89, `handle_is_valid` :100; global-state pools, so not usable
per-store under the one-writer rule as is). For hash: `hash_ptr` becomes
"hash stores a handle to a slab entry", so the node skips the probe on reads.

### (b) Stable-address arena / chunked storage
Segmented vector: fixed-size chunks, never moved; growth appends a chunk to a
directory. Hash variant: hash maps key -> slot in a stable node slab (like
`std::unordered_map` node storage or a slotmap-backed index). Gives real stable
addresses, which a pointer layout can then use. In pure Simple the "address" is
still (chunk, offset); a true machine pointer needs a runtime allocator that
promises non-moving chunks plus a raw element-address op. Similar pieces:
`src/lib/nogc_sync_mut/storage/arena.spl`, `src/lib/nogc_sync_mut/mission_critical/domain_arena_v2.spl`,
`src/compiler/20.hir/hir_column_arena_v1.spl` (columnar, index-based, no handles).

### (c) Borrow-checked references scoped to a phase
A `&T` into the store valid while the store is not structurally mutated in the
current phase; frozen at phase end (then the snapshot is immutable, so references
into it are valid for the snapshot's lifetime). Needs a reference type, region /
lifetime inference or an explicit "no structural mutation" effect on the store,
and lowering in MIR + every backend + the interpreter. This is the only option
that gives a zero-check pointer in **safe** code, and the most expensive.

### (d) Unsafe-only raw pointers behind a capability token
`array_ptr` allowed only inside an `unsafe` region, holding a capability
(`StoreRawCap`) minted by the store that is invalidated (epoch bump) on every
grow/rehash/freeze. Debug builds check the epoch; release builds do not. The repo
has a raw-pointer SFFI surface (`src/lib/nogc_sync_mut/ptr/raw.spl`:
`rt_alloc`, `rt_ptr_read_i64` etc.) and an epoch lease pattern
(`src/lib/nogc_sync_mut/ptr/lease.spl`, `LeaseView{view_id, epoch}`), but no
typed element address. Conflicts with "pure Simple first" and the compiler data
store is safe code; acceptable only as an opt-in perf experiment.

### (e) Define `*_ptr` as an alias and drop it
Make `array_ptr` == `array_index` and `hash_ptr` == `sparse_hash` (or remove the
tokens and the enum variants). Zero cost, honest: no measured workload today
shows the indirection matters (status doc: off-path vs sparse_hash parse within
noise, node_tree_storage.md:631-649).

## 3. Problems to solve

Numbered; each must be closed before any pointer layout ships.

1. **Language: no element reference type.** Safe Simple has no `&T` / interior
   reference to an array element or dict value; only values, `Option`, and i64
   raw addresses through SFFI. Bites: attribute_schema_v1.spl:10-12, :111-114.
2. **Language: ABA on slot reuse.** `array_index` recycles slots via `free`
   without a generation (store `set`/`retire`, attribute_schema_v1.spl ~:205-247).
   Any layout where the reference is copied needs a generation or ownership rule.
3. **Language/library: growth reallocates.** `self.slots = self.slots.push(...)`
   copies on growth; no non-moving growable container in std. Bites: store `set`
   (Column / ArrayIndex arms).
4. **Library: rehash moves `Dict` entries.** No stable-node hash map; `hash_ptr`
   has nothing to point into. Bites: `hash: Dict<i64, T?>` field, store class
   (attribute_schema_v1.spl ~:62-70).
5. **Type checker: no lifetime / structural-mutation effect.** Option (c) needs a
   rule "no `push`/insert on store S while a borrow of S is live", and a freeze
   point that ends all borrows. Nothing exists.
6. **Type checker: `unsafe` + capability typing** for option (d): a capability
   type that cannot be forged or escape the unsafe region. No such checker rule.
7. **Runtime / GC: interior pointers are not traced.** A pointer into a buffer
   must keep the buffer alive (GC) and must not dangle (no-GC). No interior-pointer
   root support; behaviour if any collector compacts is undefined for this use.
8. **Runtime: no stable-address allocator API** for chunks that never move (needed
   for a machine-pointer form of (b)/(d)).
9. **Codegen (native, Cranelift): erased generic `T?` return is broken**
   (bug `native_erased_generic_optional_return_2026-11-15`,
   node_tree_storage.md:151). `AttributeStoreV1<i64>` falls back to `direct` on
   native; any handle/pointer store inherits this.
10. **Codegen (LLVM, Cranelift, JIT): no address-of-element lowering** in MIR for
    (c)/(d); every backend needs it plus a bounds/epoch check in debug.
11. **Interpreter:** has no machine addresses; a reference must be emulated as
    (container, index, generation). The emulation must match native semantics
    exactly (stale -> `None`, never a stale read).
12. **Concurrency: frozen snapshot vs live writer.** A handle/pointer minted by the
    writer must be either valid in the snapshot (same frozen buffer/chunk) or
    rejected; a pointer into a writer buffer must never be read concurrently. One
    writer per (phase, module) must own generation bumps / epoch bumps.
13. **Concurrency: global handle pools violate one-writer.**
    `src/lib/gc_async_mut/ptr/handle.spl` keeps `g_pool_*` module globals; a
    per-store slab is required.
14. **Native-lane gap:** the arena promote for P2/P7 is proven on the interpreter
    and the native harness (`check-native-collection-arena-proof.shs`, status doc
    lines 14-20), but selection stays experiments-only; pointer layouts have no
    native lane at all (status doc line 44).
15. **Tests:** need stale-handle specs (retire then reuse -> `None`), growth-across
    -handle specs, rehash-across-handle specs, snapshot-isolation specs, parity
    with `array_index`/`sparse_hash` (byte-identical MIR/parse output, as in the
    P5 oracle), on interpreter + Cranelift + LLVM.
16. **Perf:** must show a win over `array_index` / `sparse_hash` on a real compiler
    attribute (parse_ms / peak MB, like node_tree_storage.md:631-686); otherwise
    option (e) wins by default. Native collection point ops are currently
    742-15082 ns/op vs `Dict` 16-29 ns/op (status doc line 20), so a slow slab would
    regress.

## 4. What each option needs

| Option | New types / syntax | Checker rules | Runtime | Tests |
|---|---|---|---|---|
| (a) | `AttrPlacementV1` arms backed by a per-store `GenArena<T>`; `AttrHandleCellsV1` (node -> `GenHandle`), no syntax | none (library) | none; fix erased `T?` native bug (#9) | P15 set + stale-handle |
| (b) | `ChunkedVec<T>`, `StableSlotMap<K,V>` in std (common or nogc_sync_mut collections) | none for index form | non-moving chunk alloc for pointer form (#8) | growth/rehash across handle |
| (c) | `&T` / `&mut T` reference type, region syntax or inferred phase region | lifetime / structural-mutation effect, freeze ends borrows (#5) | interior-pointer tracing (#7) | borrow-rejection negative specs, all backends |
| (d) | `unsafe` region use + `StoreRawCap` token; typed `rt_elem_addr` | capability non-forgeable / non-escaping (#6) | element-address op, epoch invalidation, debug check | epoch-invalidation specs, ASan-style debug lane |
| (e) | remove or alias two tokens/enum arms | none | none | token-alias spec |

## 5. Recommendation

1. **Now (smallest step): option (e) for the token meaning, plus (a) as the
   real thing behind a new name.** Change `array_ptr` / `hash_ptr` to resolve to
   a *handle* placement (`array_handle`, slab + generation, backed by
   `GenArena<T>` per store), and keep `hash_ptr` as "hash maps node -> handle
   into the same slab". Remove the fail-fast only when the store is backed by the
   slab. This needs no language change, works on the interpreter today, and
   removes the ABA hazard in `array_index` too. First PR: library-only, per-store
   slab, specs from problem 15 on the interpreter.
2. **Next:** fix the erased-generic `T?` native bug (#9), then measure (#16). If a
   handle placement does not beat `array_index` on a real attribute, stop there
   and make (e) permanent.
3. **Only if measurement demands a zero-check pointer:** (b) for stable storage,
   then (c) as a language feature. Do not do (d) in compiler code.

### Owner decisions required

- D1: Keep the `array_ptr` / `hash_ptr` tokens (re-mean them as handles) or
  delete them (option e)?
- D2: Is a generation counter per slot (+4-8 B) acceptable memory for
  compiler attribute stores?
- D3: Does Simple want a safe reference type (`&T`, option c) at all, and is the
  compiler data layer the driver for it?
- D4: Is an unsafe raw-pointer layout (d) ever allowed in compiler code, or only
  in std/runtime experiments?
- D5: Perf bar for shipping: what win over `array_index` / `sparse_hash` (parse
  ms / peak MB) justifies a new placement?

## 6. Effort estimate (rough)

| Option | Effort | Notes |
|---|---|---|
| (a) generational handles | 3-5 days | library + specs; native blocked on #9 |
| (b) chunked / stable slab | 1-2 weeks | index form library-only; pointer form needs runtime alloc |
| (c) phase-scoped borrows | 2-3 months | type system + MIR + 3 backends + interpreter |
| (d) unsafe pointer + capability | 2-4 weeks | plus ongoing soundness risk |
| (e) alias / drop | < 1 day | token + enum + spec |

## 7. Current status (2026-12-03)

**Exists now**
- Tokens `array_ptr` / `hash_ptr` and enum arms `ArrayPointer` / `HashPointer`
  resolve (attribute_schema_v1.spl:10-12, :86-89) and fail fast at every
  constructor (:265-266, :291-292, :318-319) and in `set` (:220) with
  `attr_pointer_unsupported_v1` (:111-114, `TODO(node-attr-pointer-layouts)`).
- `array_index` and `sparse_hash` work (interpreter; `AttributeStoreV1<text>`
  natively byte-identical on Windows; `AttributeStoreV1<i64>` falls back to
  `direct` on native, node_tree_storage.md:151).
- Handle / arena pieces: `GenArena<T>` + `GenHandle`
  (`src/lib/nogc_sync_mut/mem/gen_arena.spl`); global i64 handle pool
  (`src/lib/gc_async_mut/ptr/handle.spl`); epoch lease views
  (`src/lib/nogc_sync_mut/ptr/lease.spl`); raw SFFI pointer ops
  (`src/lib/nogc_sync_mut/ptr/raw.spl`); columnar HIR arena
  (`src/compiler/20.hir/hir_column_arena_v1.spl`); collection arena promote
  proven on interpreter + native harness (#13566, #13626), experiments-only.

**Blocked**
- Option (a) native lane: on the erased-generic `T?` bug (problem 9).
- Choice of option: on D1-D5.
- Options (c)/(d): on language design (D3/D4) and problems 5-8, 10.

**Implemented: nothing.** No pointer or handle placement is wired; this document
is design only.
