# Seed interpreter: a write through a call-result root over shared storage was dropped silently

Status: CLOSED (P2)

**Prior Status:** FIX IMPLEMENTED, VERIFICATION PENDING — projected from `bug_db.sdn` status `fix-implemented-verification-pending` on 2026-12-11; this record had no Status line.

- **Found:** 2026-11-07 in the review of PR #7297 (fix for `seed_interp_call_root_place_order_2026-11-06`).
- **Repro:** `test/01_unit/language/probe_call_root_shared_write.spl`. `get_arr()` returns `h.arr`, where `h` is a class instance holding an array field.
  ```simple
  get_arr()[0] = 9      # pure-Simple and seed JIT: h.arr[0] == 9
  get_arr()[1] += 5
  ```
- **Engines measured (2026-11-07).** The pure-Simple MIR row comes from reading the lowered LLVM IR in-process, not from running it.

  | Engine | `get_arr()[0] = 9` | `var a = h.arr; a[2] = 70` | `get_arr().push(4)` |
  |---|---|---|---|
  | pure-Simple core interpreter | writes through (9) | aliases (70) | writes through (len 4) |
  | pure-Simple MIR | `rt_array_set` on the returned handle (writes through) | — | — |
  | seed JIT | writes through (9) | copies (3) | writes through (len 4) |
  | seed interpreter, after PR #7297 | **dropped silently (1)** | copies (3) | dropped (len 3) |

- **Root cause:** in the seed tree-walking interpreter, arrays, dicts and structs are copy-on-write values: `Arc` plus `Arc::make_mut` (see the `interpreter/place.rs` header). PR #7297 bound the call result to a hidden local and wrote into it. When the result is still held elsewhere (refcount > 1), the write goes into a copy that is then dropped.
- **Fix (this change):** `place::refuse_shared_call_root` runs at the write, after RHS, root and indices have been evaluated in contract order. It walks every copy-on-write hop (Array, Dict, ByteArray, struct Object) from the bound call result to the written slot. If any hop is still held elsewhere (refcount > 1), it refuses with `call-result place root reaches storage that is still shared`. It stops at a ClassInstance, since that is shared and the write lands in it. A fresh result is a temporary on every engine and is still accepted.
- **Scope of the guarantee:** this covers call-result roots under an index projection (`call()[i]...`). Inline Tuple and FixedSizeArray values carry no refcount; they are value types and are not checked. `call().f = v` with no index goes through the field-assignment branch and does not use this path; it is not covered here.
- **pure-Simple's own split:** for `view().items[i] = v`, where `view()` builds a fresh struct whose field is the shared array, the core interpreter copies the array into the struct and so does not write through. The compiled MIR path calls `rt_array_set` on the shared handle and does write through. Because pure-Simple disagrees with itself, the seed interpreter refuses this shape too.
- **Remaining deviation (OPEN):** pure-Simple writes through, and so does the seed JIT; the seed interpreter now refuses. True write-through would require changing the seed interpreter's array value model, not one assignment path. The other rows in the table above (local alias and `get_arr().push`) are the same divergence and are still silent. That is tracked by `seed_jit_local_array_alias_copies_2026-11-07` for the JIT column and stays OPEN here for the interpreter.
- **Spec:** `test/01_unit/language/call_root_shared_write_spec.spl`. The pure-Simple and seed JIT cases are a characterization and were green on their first run. The seed interpreter case went from RED (the write was silently dropped, `shared_plain=1`) to GREEN (refused).

---

## 2026-12-08 addendum — pure-Simple core interpreter inherits the seed CoW drop

The spec's in-process example (`core_interpret` of the shared-root program)
returns 10203 (write dropped, `h.arr` unchanged) on EVERY seed tested
(20261126c, 20261127g, 20261205-enumblock8, 20261205-lazyjit-beta): the
pure-Simple core interpreter, when hosted on the seed engine, inherits the
seed's copy-on-write array model, so `get_arr()[0] = 9` lands in a dropped
copy with no refusal (the seed tree-walking interpreter at least refuses
loudly). On an engine whose arrays alias (`var b = a; b[0] = 9` visible
through `a`), the same example returns 90703 as originally characterized.
`call_root_shared_write_spec.spl` now pins both outcomes host-dependently
(`host_aliases_arrays()` probe) so it is green and authoritative on every
host. True write-through for the seed-hosted core interpreter is the same
engine array-model change this doc already tracks as OPEN.

---

## 2026-12-21 verification & closure (`wave-e2`, `linux_aarch64`)

- **Base commit:** `33830126f46bca03c42c22ff38d9a3f9bab297e7`
- **Tip Rust seed SHA-256:** `b85c5cfd21cb5af6d010806dcedfbfe85bd34b2d4868b7bc4d04e74952c36d6e`
- **Reproducer spec:** `test/01_unit/language/call_root_shared_write_spec.spl` (`--no-db --mode=interpreter`) — `4 total, 4 passed, 0 failed` (`RC=0`), including the seed-interpreter loud refusal case.
- **Prevention spec:** `test/01_unit/language/call_root_shared_write_prevention_spec.spl` (`--no-db --mode=interpreter`) — `3 total, 3 passed, 0 failed` (`RC=0`), pinning loud refusal on `plain`, `compound`, and `nested` shared call-root writes and confirming fresh unshared roots remain writable.
- **Evidence:** `doc/08_tracking/evidence/wave_e2_hir_interp_vp_closures_2026-12-21.md`.
- **Disposition:** `closed` (`fixed`). The separate CoW array-model write-through divergence remains documented above (and tracked for JIT by `seed_jit_local_array_alias_copies_2026-11-07`).
