# Lane W2-SEED-MISC-P2 — Seed Changed-Struct Free, Mixed-Link Byte Readers & Param-List-Replace Audit (2026-12-27)

- **Branch:** `release/1.0.0`
- **Host:** `linux_x86_64`
- **Tracker Discipline:** Single-writer rule preserved (`doc/08_tracking/bug/bug_db.sdn` and `doc/08_tracking/bug/db/*.sdn` untouched).

---

## 1. `seed_changed_struct_copy_never_freed_2026-12-26` — Recommended: `MOVE TO VP`

- **Root Cause:** `compute_struct_return_releases` (`src/compiler_rust/compiler/src/mir/lower/returned_struct_free.rs`) only tracked `bind_param` (`val x = m` of a non-`mut` parameter) in `bind_locals`, omitting mutated place copies (`var q = h.p; q.x = 7`, `var q = a[i]; q.x = 7`, `var q = g; q.x = 7`, `var q = other; q.x = 7`), so the `AggregateCopy` emitted by the `Let` binding was never freed on function exit or loop exit.
- **Fix:**
  - `src/compiler_rust/compiler/src/mir/lower/returned_struct_free.rs`: extended `bind_locals` via `bind_changed_place` (field/index/global/non-param-local copies of `literal_value_struct` locals mutated in the remaining block, excluding module-init) and included `bind_changed_place` in `collect_loop_exits`.
  - `src/compiler_rust/compiler/src/mir/lower/lowering_stmt.rs`: confirmed via `vreg != pre_copy_vreg && pre_copy_vreg == raw_vreg` (`struct_release_ready`) that an actual `AggregateCopy` was emitted before arming release, keeping copy-elided bindings safe.
  - `src/compiler_rust/compiler/tests/returned_struct_free.rs`: added 179 lines of regression tests covering changed field/index/local struct copies and loop exits.
- **Verification (`linux_x86_64`):**
  - `cargo test -p simple-compiler --test returned_struct_free`: **17/17 PASS** (`0 failed`).
- **Why `MOVE TO VP`:** Awaits rebuilt release seed binary running the 100k-call native leak probe (`seed_changed_struct_copy_never_freed_2026-12-26.md`).

---

## 2. `mixed_link_byte_array_readers_left_2026-12-24` — Recommended: `MOVE TO VP`

- **Root Cause & Fixes:**
  1. **u64-packed C-runtime arrays & owner query (`src/compiler_rust/runtime/src/value/collections.rs`):** Added `registered_array_ptr_packed` (recognizing both `TAG_HEAP` and untagged C `SplArray*` when the external heap checker is installed, without unpacking packed arrays) and updated `byte_array_bytes` + `runtime_byte_array_to_vec` to handle byte-packed, u64-packed, boxed, and C-owned arrays via `rt_array_bytes_basis_len` / `rt_array_bytes_basis_ptr` / `rt_array_bytes_validate`.
  2. **Mixed-link readers (`src/compiler_rust/runtime/src/value/net_udp.rs`, `src/compiler_rust/runtime/src/monoio_runtime.rs`):** Routed `runtime_packed_bytes` and `extract_buffer_bytes` through owner-aware byte/string accessors instead of Rust-registry-only header reads.
  3. **AES secret wiping (`src/compiler_rust/runtime/src/value/aes.rs`):** Zeroized temporary copies of AES keys, plaintext, and buffers before returning.
  4. **Mixed-link C selfcheck (`src/runtime/test/mixed_link_packed_bytes_selfcheck.c`, `test/01_unit/runtime/mixed_link_packed_bytes_test.shs`):** Added live C-runtime `aes-128-ecb u64-packed key` check (`8/8` checks).
- **Verification (`linux_x86_64`):**
  - `cargo test -p simple-runtime --lib -- value::collections value::aes value::net_udp --test-threads=1`: **372/372 PASS** (`0 failed`, `11 ignored`).
  - `sh test/01_unit/runtime/mixed_link_packed_bytes_test.shs <libsimple_runtime.a>`: **PASS (8/8 mixed-link checks**, including `aes-128-ecb u64-packed key: ok (16 bytes)`).
- **Why `MOVE TO VP`:** Items 1, 2, and 5 of the bug are fixed and verified; remaining items 3 (CI lane wiring for `mixed_link_packed_bytes_test.shs`) and 4 (audit of non-byte `inline(never)` accessors under `--release`) stay tracked before full closure.

---

## 3. `seed_jit_list_stored_through_parameter_never_frees_old_list_2026-12-25` — Recommended: `STAYS BLOCKED`

- **Audit:** As noted in the canonical shard (`doc/08_tracking/bug/db/seed_jit_list_stored_through_parameter_never_frees_old_list_2026-12-25.sdn`), a `mut`/`&mut` parameter may share its previous list with another holder in the caller, so freeing the overwritten list without caller alias proof or runtime reference counting (`unified_memory_model_plan.md` M6) risks use-after-free. Held intentionally without speculative edits.
