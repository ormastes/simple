# A Dict keyed by a struct is keyed by object identity, so a copied key silently misses
## Open 2026-09-16 — needs owner triage; re-confirmed LIVE 2026-11-11 (lane ne6) — per-lane measurement in the addendum below

Reviewed in the 2026-09-16 bug-ledger normalization pass; no resolution
evidence found in the body. This is bookkeeping, not verification.

- Status: FIXED (2026-12-27: todo #1221 CRuby RBasic.flags-style out-of-band value-struct marker + field-layout descriptor landed across C runtime, seed Cranelift/LLVM, and pure-Simple LLVM/Cranelift; rt_dict_struct_key_hash_selfcheck.c 13/13 PASS including asserted G1-G6 while preserving class identity C1-C4)
- Status before 2026-12-27: open (2026-12-23: a copied struct key still misses in the C runtime; native `compile` now refuses a multi-field struct key; see the shard)
- Status before 2026-12-23: wait-verify (2026-12-08: interpreter `dict_struct_key_structural_identity_spec.spl` 6/6 + `dict_native_shape_differential_spec.spl` 6/6 PASS, `ClassInstance` arm verified in `value_impl.rs`; native/JIT layout registration decision pending)
- Found: bootstrap lane BOOT-8 while measuring site 8
  (`stage2_stage3_route_segv_mir_json_shadow_witness_2026-09-13.md`), which this defect caused.
- Severity: silent wrong answer. A lookup with a structurally-identical key returns nil, and
  callers that do not guard nil dereference it — site 8 was a SEGV in a Stage-2 compiler.

## The defect

For a heap key that is not a string, a boxed float or a boxed uint — i.e. for a **struct** —
the C bootstrap runtime hashes the RAW POINTER and compares by identity:

- `rt_core_dict_canon_key` returns the value verbatim (`src/runtime/runtime_native.c:9216`,
  `if (rt_core_is_heap(k)) return k;`).
- `rt_core_dict_hash` mixes `(uint64_t)k`, the pointer (`runtime_native.c:9232-9239`).
- `rt_native_eq` returns 0 for two distinct struct allocations: after the string / uint /
  float / special arms it requires a registered array or enum, and a struct is neither
  (`runtime_native.c:4030-4034`).

Hash and equality therefore AGREE — the dict is consistently identity-keyed for struct keys.
The defect is the interaction with struct **value semantics**: binding a struct to a local
copies it. Under native codegen the copy is explicit — the callee prologue is
`rt_alloc(<size>)` followed by a field-by-field copy, taken only when the incoming value
carries `TAG_HEAP` and a non-null pointer (see the site-8 record's disassembly). So

```
val k = keys[i]      # fresh allocation
d[k]                 # nil, even though keys[i] came out of d.keys()
```

is a miss, and nothing in the language or the runtime says so.

## Measured, one variable per run

Shared Rust seed `/home/yoon/dev/simple/bin/release/aarch64-unknown-linux-gnu/simple`,
sha256 `3d120a6f9ab5704b...`. Probes under
`scratchpad/boot8/probe/{dictkey.spl,dictkey2.spl,dictkey3.spl,iso.spl,real_sort.spl}`.

| probe | result |
|---|---|
| `d[a]` with the inserted object | `direct=10` |
| `d[b]` where `b` is a structurally identical fresh struct | `copied=nil` |
| `val t = keys[0]; d[t]` | `viakeys=nil` |
| `for k in d.keys(): d[k]` (loop binding, no copy) | `for_keys_hits=2 of 2` |
| the same keys through a bubble sort that binds `val temporary = result[i]` | `sorted_hits=1 of 2` |
| swap via a one-element holder array (no struct local) | `a_hits=3 of 3` |
| sort an int permutation, rebuild with `result.push(keys[index])` | `b_hits=3 of 3`, order `2,5,9` |

**Lane caveat, stated rather than papered over.** The copy is lane-dependent. The SAME bubble
sort resolves 1 of 2 / 2 of 3 when it is a local function in a `simple run` script (JIT/native
codegen), and 20 of 20 when the identical algorithm is called through the
`compiler.driver.driver_types` import in the interpreter (`real_sort.spl`), which never
allocates the copy. A spec that asserts the miss therefore flips verdict with the lane it
runs in, which is why site 8's spec asserts the product's structure instead.

## Not fixed here, and why

Making struct keys structural would mean a deep hash plus a deep `rt_native_eq` arm in BOTH
runtimes (`src/runtime/runtime_native.c` and `src/compiler_rust/runtime/src/value/`), on the
hot path of every dict operation, and it would change the observable identity of every
existing struct-keyed dict. That is out of a bootstrap lane's budget and needs a decision on
which semantics the language wants. Site 8 was fixed at its call site instead: the sort no
longer copies its keys.

## Audit of the same shape elsewhere (2026-09-13, `src/**.spl`)

5,406 `val x = arr[i]` bindings exist, but the shape is only dangerous when the element is a
struct that is later used as a dict key. Filtering the files that sort with a struct
temporary AND mention a `[SymbolId]`/`[LocalId]`/`[HirSymbol]`/`[BlockId]` array leaves two:

- `src/compiler/80.driver/driver_types.spl` — the site-8 defect. FIXED.
- `src/compiler/50.mir/verification_ir.spl:200-206` — sorts the dict's VALUES
  (`functions.push(module.functions[symbol])`) and never re-looks-up by a copied key. Safe.

Every other struct-temporary sort found sorts `text` or ints (`driver_types.spl:356` sorts
`function.type_bindings.keys()`, which are text, and text keys hash structurally).

**That audit is narrower than the defect, and the gap is stated rather than implied.** It
covers only the SORT shape. A struct-typed **field read** copies too: the same candidate
binary shows an 8-word nil-guarded copy at `0x3677588`-`0x36775ec` whose result is re-tagged
`orr x9, x0, #1`, i.e. reading a struct field out of a struct hands back a fresh object. So

```
val k = func.symbol      # fresh allocation, not the object stored in the dict
module.functions[k]      # nil
```

misses natively for exactly the same reason, and that shape is **unaudited** — it is the most
likely form of a next site. Any audit that closes this bug has to cover struct field reads,
struct returns and struct arguments, not just array-element sorts.

## How to close this

Either give struct keys structural hashing + equality in both runtimes, or refuse them: make
a struct-keyed `Dict` a compile-time error unless the type opts in. Until then the language
guide needs the rule "never bind a struct dict key to a local before looking it up".


---

## Addendum 2026-11-11 (lane ne6, batch p3-ne6)

**Verdict: LIVE** — the copied/twin key still misses, per-lane state below.
The language-level decision this doc demands (structural hash+eq in both
runtimes, or compile-time refusal, or guide rule) has not landed; the defect
cannot be closed by a P3 traverse lane.

Measured on the refreshed seed (v1.0.0-rc.1, build-commit 0791c2b7f4a7),
`build/p3-ne6-probes/dictkey_probe*.spl`, `--mode=interpreter` (seed-smoke):

- `d[a]=10` with `a = Point(1,2)`, then `d[b]` for a separately constructed
  `Point(1,2)` → **nil** (`copied=nil`).
- Inserting both twins → `len=2`: the two structurally identical keys land in
  distinct buckets (identity-keyed).
- `d[keys()[0]]` (the bundled original object) → hits; `d[Point(1,2)]` inline
  fresh → nil.
- Text-form probes `d["Point{x=1,y=2}"]` / `d["Point{x=1, y=2}"]` both miss.

Per-lane source state at tip:

- **C runtime (`src/runtime/runtime_native.c:13252-13330`): UNCHANGED.**
  `rt_core_dict_canon_key` still returns a heap key verbatim (`:13275`), and
  `rt_core_dict_hash` still falls through to hashing the raw pointer for a heap
  non-float/non-uint (`:13316`). (Float and uint-box keys got value-hashing
  since this doc; structs did not.)
- **Rust native twin (`src/compiler_rust/runtime/src/value/dict.rs`): FIXED in
  source.** `hash_value` delegates to `sffi::equality::value_hash` and
  `keys_equal` to `rt_value_eq` (canonical structural hash/eq shared with
  `==`), with `dict_composite_key_tests::struct_key_via_variable_*` pinning it.
  The fix predates the seed build commit, so the JIT/native Rust-runtime lane
  carries it.
- **Seed interpreter: identity-keyed at runtime despite structural-looking tip
  source.** `compiler/src/value_impl.rs` `to_key_string()` has the canonical
  sorted-field `Value::Object` arm at tip (and at the seed's build commit), yet
  the running binary buckets struct twins separately. That is a
  seed-vs-source discrepancy on the interpreter lane — flagged here for the
  seedfix lanes; not root-caused further in this lane.

The "copied key silently misses" hazard is therefore still live on the
interpreter lane of the current seed and in the C runtime; the unaudited
shapes called out in this doc (struct field reads, struct returns/arguments as
lookup keys) remain unaudited.


---

## 2026-11-13 triage (live-P3 lane l1, work/live-p3-l1-20261113, base f790f7f266e)

**LIVE (confirmed)** — Language-level decision still unlanded. At this base: C runtime identity-keying UNCHANGED (`rt_core_dict_canon_key`/`rt_core_dict_hash` `src/runtime/runtime_native.c:13350` area, verified by grep); Rust native twin FIXED (`dict.rs` delegates to `value_hash`/`rt_value_eq`). Seed interpreter buckets struct twins separately despite canonical tip source (seed-vs-source build skew — seed-refresh grant). The unaudited shapes (struct field reads/returns/arguments as lookup keys) remain unaudited; the defect cannot be closed by a P3 traverse lane.

## Triage 2026-11-13 (P3 tools lane)
No code change this lane. The 2026-11-11 addendum (lane ne6) stands: the Rust
native twin is fixed in source; the live residue is the seed interpreter's
identity-keying (seed-vs-source discrepancy, flagged for seedfix) and the C
runtime (`runtime_native.c`, outside the P3 tools lane's src/app|src/lib .spl
scope). Hazard remains live on those two lanes.


## 2026-12-12 — by-value C fix attempted and WITHDRAWN; still open (P1)

Root cause on the C lane: `rt_core_dict_hash` ends with
`rt_core_dict_mix((uint64_t)k)` and `rt_core_dict_key_eq` compares raw
`rt_alloc` blocks by identity, so a field-by-field struct copy misses
(`d[copy]` -> nil) and `d[copy] = v` stores a duplicate key.

PR #16430's first commit hashed and compared raw TAG_HEAP blocks by value. An
independent review found that this broke classes. A class instance is allocated exactly like a struct (Cranelift adapter
`AggregateKind.Struct` -> `rt_alloc` + tag 1; seed `objects.rs` /
`closures_structs.rs` likewise), so two distinct field-equal class objects
merged into one entry and a mutated class key became unreachable. The runtime
records **no** struct-vs-class discriminator: `rt_struct_alloc_typed`'s id is
`struct_runtime_type_id(name)`, a name hash with no kind, emitted only when a
module uses struct type tests, and a struct copy is an untyped `rt_alloc`
block that carries no id at all. The by-value code was therefore reverted, and
the identity keying is now documented at the end of `rt_core_dict_hash`.

Backend note: the sanctioned bootstrap defaults to `--backend=llvm` for
Stage 2+. The pure-Simple LLVM lowering (`aggregate_intrinsics.spl`) yields an
UNTAGGED struct pointer, which a TAG_HEAP-gated fix would not have touched.
Nothing here claims to fix the Stage 2 SEGV class; that SEGV was addressed at
its call site (`seed_for_in_struct_copy_shallow_release_stage2_segv_2026-12-12.md`).

Guard: `src/runtime/test/rt_dict_struct_key_hash_selfcheck.c` asserts class
identity (two field-equal objects stay two entries; a mutated key stays
reachable) and REPORTS the struct-copy miss as a known gap (G1 miss, G2 len=2).
It passes on the base and on this branch, and gets 3 FAILs against the
withdrawn by-value commit. Closing the bug needs todo 1221: a codegen-recorded
struct-only marker. Caveats to carry into that design: a struct key mutated
after insert becomes unreachable (the same as array keys), and a NaN field
never compares equal under `rt_native_eq`.

## 2026-12-18 Verification Addendum (`carb2-L3`, thor linux-aarch64, `03f158655a4`)

- **Verdict: `verification_pending` (NOT closed)** — native/C struct-key value semantics remain unimplemented (pending todo 1221 codegen struct-only marker).
- `SEED` (`7822808a`) `test/01_unit/lib/common/dict_struct_key_structural_identity_spec.spl`: `6 total, 6 passed, 0 failed`.
- `SEED` (`7822808a`) `test/01_unit/lib/common/dict_native_shape_differential_spec.spl`: `6 total, 6 passed, 0 failed`.
- C runtime selfcheck (`src/runtime/test/rt_dict_struct_key_hash_selfcheck.c` built with `clang-23` against `src/runtime/runtime_native.c`, sha256 `b1c565cf`): `P0 PASS`, `C1 PASS`, `C2 PASS`, `C3 PASS`, `G1 struct copy lookup (known gap, not asserted): miss`, `G2 insert via struct copy (known gap, not asserted): len=2` (`RESULT: PASS (0 failure(s))`).
- `STAGE2` (`519d0a72`) interpreter probe (`dict_struct_probe.spl`): fails at runtime with `Interpret error: dict key must be text or int at :0:0` (`exit 1`).

## 2026-12-23: what is still wrong

No language route tested on this date misses silently. Stage 2 `run` (built
from `eefba6a212f`) finds a copied struct key, and Stage 2 `compile` refuses a
struct-keyed dict with `E-MIR-STRUCT-DICT-KEY`. The open fault is in the C
runtime: `runtime_native.c` keys a struct by address, so its selfcheck still
reports `G1 miss` and `G2 len=2`. A native route that supports struct keys
needs the marker from todo 1221 first.

## 2026-12-23, later: correction

"No language route tested misses silently" is wrong. Programs built by the seed miss, with the JIT and with `compile --native`.

| Key used for the lookup (seed, `compile --native`, Cranelift) | Result |
|---|---|
| the same local, a loop key from `keys()`, `keys()[i]` used directly | found |
| a `val` copy, `val k = keys()[i]`, a parameter, a copied struct field, a new equal struct | not found |
| an equal tuple of integers | found |
| an equal tuple that holds a struct | not found |

A Stage 2 is built by the seed, so its own code has the fault. Its Dict calls go to the Rust runtime. That runtime can hash a
registered struct by value (`value_struct_layout.rs`), but only the JIT registers layouts. Known results on Stage 2
`12300caf1aed`: `compile --layout-optimize` doubled every function, and `@no_gc(strict)` programs are refused
(`test/fixtures/repro/bugclose_c1/strict_two_functions.spl`; the site is from reading).

Code that this Stage 2 generates is right: a struct with exactly one 64-bit integer field is keyed by value (Cranelift and
`run`). `compile` refuses other struct keys. The sites in the compiler are listed in
`doc/08_tracking/evidence/bugclose_c1c_2026-12-23.md`.

## 2026-12-27 Closure Addendum (`t1-l6`, linux-x86_64)

- **Verdict: `FIXED` (`todo #1221` landed across C runtime, Rust seed Cranelift/LLVM, and pure-Simple LLVM/Cranelift)**
- Out-of-band CRuby `RBasic.flags`-style 64-bit header flags (`RT_BASIC_STRUCT_HEADER = 0x9100000000000000ULL | fnv1a56(name)`) and packed 42-bit field-layout descriptor (`RT_STRUCT_SIZE_HAS_LAYOUT_BIT`, skipping any `vtable_ptr` slot 0 and distinguishing `RAW64`/`BOOL`/`F64`/`F32`/`AUTO` without writing in-band tags at `[ptr + 0]` or running raw `memcmp`) are now recorded on both struct construction and struct copy (`AggregateCopy`, propagating `rt_struct_type_id(src)` when nominal type is unimported/erased).
- `rt_core_dict_hash`, `rt_core_dict_key_eq`, and `rt_native_eq` in `src/runtime/runtime_native.c` (plus `src/runtime/runtime_memory.c`, `src/runtime/simple_core/core_{memory,string}.spl`, and Rust `src/compiler_rust/runtime/src/value/{value_struct_layout,sffi/equality}.rs`) hash and compare marked value structs structurally by field while keeping `CLASS` strictly pointer-identity keyed.
- `src/runtime/test/rt_dict_struct_key_hash_selfcheck.c`: **13/13 PASS** in both standalone and `-DSIMPLE_RUNTIME_MEMORY_OWNER=1` composed modes (`H1`-`H2`, `P0`, `C1`-`C4`, and asserted `G1`-`G6`).
- Seed Cranelift + LLVM integration suite `src/compiler_rust/compiler/tests/seed_struct_copy_and_dict_key_marker.rs`: **3/3 PASS**, unblocking and landing together with `seed_native_struct_copy_lost_when_type_not_imported_2026-12-25`, `seed_returned_struct_field_is_not_copied_2026-12-25`, and `seed_struct_in_list_tuple_or_optional_is_not_copied_2026-12-25`.
