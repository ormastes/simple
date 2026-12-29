# Native: storing a typed array in a `list` field loses memory twice

**Status:** verification_pending (awaiting Stage-3a self-hosted compiler rebuild)
**Severity:** P2, memory and time
**Found:** 2026-12-24, review 143 of 4ed7cd8437c, native LLVM

```
struct H:
    l: list
fn mk(n: i64) -> [i64]      # n fresh numbers
h.l = mk(1000)              # 20,000 times
```

Measured with the release pass off (`free_returned_structs`), which a native build turns on:

| Version | Time | Peak memory | Lost per round |
|---|---|---|---|
| a36bddec0b3 | 0.59 s | 163 MB | about 8 KB |
| 4ed7cd8437c | 1.69 s | 321 MB | about 16 KB |

1. The replaced list is not released. That was so before.
2. Since 4ed7cd8437c a typed array is copied to tagged words when it becomes a `list` field
   (`list_of_typed_array_v1`, `src/compiler/50.mir/mir_lowering_stmts.spl`). When the source is a
   fresh result, nothing else holds it, and it is not released either.

## Repaired: the source of the copy

When the source is a call of a function that is proven to return a fresh array
(`rsf_prim_array_call_link_v1`), its handle becomes the list; packed storage is freed after the
copy. The proof exists only with the release pass on, as in a native build; the numbers above were
measured with it off. With it on, peak memory of the loop, repaired and at a36bddec0b3:

| Source | Repaired | a36bddec0b3 |
|---|---|---|
| `[i64]`, `[text]`, `[u64]` | 159 to 163 MB | 163 MB |
| `[f64]` | 472 MB | 163 MB |
| `[u8]` | 159 MB | 23 MB |

## Repaired: replaced list boxed numeric elements (2026-12-29, Wave 5D-6)

After `native_array_field_store_leaks_replaced_array_2026-12-24` landed shallow `rt_array_free` on
replaced array fields, `[i64]` (small inline), `[u8]`, `[u64]` (small inline), and `[text]` stayed
bounded around ~2.3 MiB, while `[f64]`, wide `[i64]` (`>= 2^61`), and wide `[u64]` (`>= 2^62`)
still leaked hundreds of MiB because `list_of_typed_array_v1` boxes each element into a heap leaf
(`RtCoreFloat`, `RtCoreWideInt`, `RtCoreUInt`) that shallow `rt_array_free` stranded.

Fix:
- Added a dedicated opt-in `rt_array_free_deep_numbers` primitive in `src/runtime/runtime_native.c`
  (and Rust parity in `src/compiler_rust/runtime/src/value/collections.rs`, `heap.rs`, `core.rs`,
  plus backend & SMF host symbol table wiring), leaving existing `rt_array_free_deep` and
  `rt_dict_free_deep` unchanged (continuing to refuse boxed numeric leaves so M6 shallow-copied
  containers never UAF). `rt_array_free_deep_numbers` reclaims only the root array + non-scoped
  (`transient_scope_id == 0`), non-RC-rooted (`!core_rc_is_rooted`) boxed numeric leaves
  (`RT_VALUE_HEAP_FLOAT` slab+malloc, `RT_VALUE_HEAP_INT`, `RT_VALUE_HEAP_UINT`) via
  `rt_boxed_number_release_fresh`, refusing strings, nested arrays, dicts, duplicates, RC roots,
  and transient scopes all-or-nothing.
- Added strict freshly-constructed scalar-primitive producer analysis and MIR per-field deep
  ownership tracking in `src/compiler/50.mir/_MirLowering/returned_struct_free_arrays_v1.spl`
  (initialized via `returned_struct_free_v1.spl`): emits `rt_array_free_deep_numbers` with shallow
  `rt_array_free` fallback only when no element read (`h.l[i]`, `first`, `last`, `get`), element
  mutation (`push`, `h.l[i] = v`), or M6 place-copy overwrite can alias, resets `deep_slot = false`
  on any early-return/revocation path, and rejects M6 callee-copy `Var`/`Field`/`Index` returns.

Measured 20,000 iterations x 1,000 elements into `l: list` (native LLVM via `native_program_run`):

| Source | Before (`VmHWM`) | After (`VmHWM`) |
|---|---:|---:|
| `[i64]` (small inline) | 2,240 KiB | 2,296 KiB |
| `[i64]` (wide `>= 2^61`) | 892,196 KiB | 2,512 KiB |
| `[f64]` | 315,120 KiB | 2,280 KiB |
| `[u8]` | 2,308 KiB | 2,348 KiB |
| `[u64]` (small inline) | 2,272 KiB | 2,260 KiB |
| `[u64]` (wide `>= 2^62`) | 889,680 KiB | 2,468 KiB |
| `[text]` | 2,236 KiB | 2,292 KiB |

Pinned by `test/01_unit/compiler/mir/native_list_field_store_release_repro_spec.spl`,
`test/01_unit/compiler/mir/native_list_field_store_release_prevention_spec.spl`, and
`src/runtime/test/rt_array_free_deep_selfcheck.c` (ASan + UBSan, slab and malloc float modes).
