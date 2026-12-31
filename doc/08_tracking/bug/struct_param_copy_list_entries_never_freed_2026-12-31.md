# The structs in the copied lists of a struct parameter are never freed

- **Id:** struct_param_copy_list_entries_never_freed_2026-12-31
- **Severity:** P2: memory grows with every call
- **Status:** verification_pending
- **Found:** 2026-12-31, while testing `struct_param_deep_copied_per_call_when_entry_stored_2026-12-31`

Where a by-value struct parameter is copied on entry, each struct in its lists is copied too. After the return those
structs stay allocated.

## Measured, 3986cfd56af1, linux_aarch64, native, default mode

| Program | Largest memory |
|---|---|
| below: 8,000 calls of two functions that write their own parameter, 200 entries | 392 MB |
| the same, built with a trial change that frees them | 1.5 MB |
| 5,000 calls of a reader that calls a method, 1,000 entries | 429 MB, also with the trial change |

The trial change freed them only in a function whose callees are proven to write nothing outside, because a callee
could keep one of them. It was not merged.

```simple
struct Q:
    num: i64
    name: text
struct P:
    ints: [i64]
    qs: [Q]
    more: [Q]
    n: i64

fn one(p: P, k: i64) -> i64:
    p.ints[0] = k
    p.ints[0] + p.qs[2].num
fn two(p: P, k: i64) -> i64:
    p.qs[1].num = k
    if k == 5: return p.more[0].num
    p.qs[1].num + p.more.len() + p.n

fn main() -> i64:
    var p = P(ints: [1, 2], qs: [], more: [Q(num: 7, name: "m")], n: 1)
    for i in 0..200: p.qs.push(Q(num: i, name: "n"))
    var t = 0
    for i in 0..8000: t = t + one(p, i) + two(p, i)
    print "{t} {p.ints[0]} {p.qs[1].num}"
    0
```

## Fix and Verification (Wave B Lane 2, 2026-12-31, linux-x86_64)

- Extended `rsf_param_cloned_containers_can_free_on_exit_v1` in `src/compiler/50.mir/_MirLowering/struct_param_read_only_v1.spl` to admit in-place immutable-field writes on entry-copied struct parameters and their cloned container struct elements (`p.qs[1].num = k`, `p.n = k`, `p.qs[i].xs[0] = k`) and proven-harmless calls/methods, while rejecting slot replacements (`p.qs[i] = ...`), `push`/`pop`/`clear` on struct lists, container reassignments, and escaping callees/returns.
- Extended `m6_emit_copied_struct_container_field_frees_v1` in `src/compiler/50.mir/_MirLowering/function_lowering.spl` (`m6_emit_copied_struct_elem_free_v1`, `m6_emit_copied_array_word_free_v1`, `m6_emit_copied_dict_word_free_v1`, `m6_emit_copied_struct_container_field_frees_depth_v1`) to walk cloned `[Struct]`, `[[Struct]]`, and `Dict<K, Struct>` fields (matching `m6_array_copy_depth < 2` and guarding against NULL, nil, non-pointer tags, and boxed Option/None handles) and free every cloned struct element before freeing the container buffers and outer struct across every `Ret` block (including early returns).
- Measured natively via LLVM (`SIMPLE_MEM_HARDEN=1 MALLOC_PERTURB_=165`, `/usr/bin/time -v`):
  - Exact reproducer (8,000 calls x 200 entries of `one` + `two`): stdout `64024000 1 1`, Max RSS **1,984 KB (~1.94 MB)** vs 392 MB before, 0.57 s, exit 0.
  - Reader calling a method (5,000 calls x 1,000 entries): stdout `2532500 1 1`, Max RSS **3,000 KB (~2.93 MB)** vs 429 MB before, 0.00 s, exit 0 (entry copy eliminated by Fix #1).
- Specs: `test/01_unit/compiler/mir/struct_param_copy_list_entries_freed_repro_spec.spl` (2/2 PASS) and `test/01_unit/compiler/mir/struct_param_copy_list_entries_freed_prevention_spec.spl` (2/2 PASS).
- Evidence: `doc/08_tracking/evidence/wB_lane2_struct_param_mir_2026-12-31.md`. Status moved `open -> verification_pending` awaiting rebuilt Stage-2 binary verification.
