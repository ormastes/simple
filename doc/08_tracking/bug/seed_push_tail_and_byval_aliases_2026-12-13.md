# Seed: pushed arrays stay shared with kept copies and by-value callees

**Filed:** 2026-12-13 (lane sub4-s2-alias, Fable review ruling)
Status: OPEN (P2) — 2026-12-19 w2b-reconcile: moved from blocked (no missing physical HW)

## 2026-12-16 Wave 3 (`rel100-closeout4-w3`, `440f06928e84`)

- Deferred under bootstrap-seed-only policy (`src/compiler_rust/compiler/tests/stored_array_values.rs:168` pins legacy non-`mut` write-back; Stage 2 owns value semantics).
- Verified `test/01_unit/compiler/backend/seed_push_tail_and_byval_aliases_reproducer_spec.spl` (2/2 PASS) and `test/01_unit/compiler/backend/seed_push_tail_and_byval_aliases_prevention_spec.spl` (2/2 PASS) on `rc-1.0.0-rc.71`.
**Area:** Rust seed interpreter (`bin/local/simple`), array value semantics
**Related:** `seed_shares_stored_arrays_value_semantics_2026-12-13` (kept
separate because another lane is editing that record)

Probe `f1_tailif.spl` (copy in `~/.claude/handover/sub4-20261213/`). The seed
keeps sharing one array between a binding and every copy taken from it, so a
later push or index store shows through the copy. The fixed Stage 2
(`work/sub4-s2-alias-20261213`) gives value semantics for these shapes.

| shape | seed | Stage 2 803eb19 (expected) |
|---|---|---|
| `keep(grow_if(true))` where `grow_if` ends in an if whose branches push onto global `g`; then `g[0] = 99; g.push(7)` | `saved0=[99, 2, 3, 4, 7]` | `saved0=[1, 2, 3, 4]` |
| same, nested if (`grow_nested`); then `h[0] = 99` | `saved1=[99, 2, 3, 4]` | `saved1=[1, 2, 3, 4]` |
| loop `last = c; c.push(i)` x3, then `c[0] = 42` | `last=[42, 0, 1, 2]` | `last=[1, 0, 1]` |
| while `kept.push(e)` then a push onto `e` in an if, x2, then `e[0] = 5` | `kept=[[5, 10, 20], [5, 10, 20]]` | `kept=[[1], [1, 10]]` |
| `outer(mut xs)` calls `byval(xs: [i64])`, whose `xs.push(77)` must stay local | `xs=[0, 1, 77, 2]` | `xs=[0, 1, 2]` |

Probe `rv_probe.spl` (Fable review, 2026-12-14): an argument read before a
later argument grows it.

| shape | seed | Stage 2 f2686b8 (expected) |
|---|---|---|
| `show(a, bump(a))`, `bump(mut x)` pushes 99 | `got=5` | `got=4` |
| `show2(c, c.push(5))` returns `x.len()*100 + y.len()` | `got=505` | `got=405` |

Raw outputs: `f1_seed.txt` and `f1_s2_803eb19.txt` in the handover directory.

## Blocker Sync (2026-12-18)
- Transitioned shard status `open` -> `blocked` matching active `bug_blockers` (`blk_seed_array_legacy_pin`; `policy`).

## 2026-12-20 Investigation (`rel100-cplan-rust-p2`, `13ee08d35ef97bb8a913d9701f674d0fd7fa990d`)

Live probe matrix on current Rust seed (`bin/local/simple` sha256 `8fa24ec3f70f7103e1b59f238edf6d55e88568f2faa5bcbda5d64ee35d58eb11`) across `SIMPLE_EXECUTION_MODE=interpreter` vs `SIMPLE_EXECUTION_MODE=jit`:
- `loop` (`last = c; c.push(i)`) and `while` (`kept.push(e)` + branch push): **already fixed on BOTH** seed interpreter and seed JIT (`last=[1, 0, 1]`, `kept=[[1], [1, 10]]`).
- `tailif` (`grow_if` on module global `g`), `nested` (`grow_nested` on module global `h`), and `rv_probe` (`show(a, bump(a))`, `show2(c, c.push(5))`): **already pass on seed tree-walk interpreter** (`saved0=[1, 2, 3, 4]`, `saved1=[1, 2, 3, 4]`, `got=4`, `got=405`), differing only on seed Cranelift JIT (`stored_array_copy.rs` explicitly leaves module globals on base behaviour).
- `byval(xs: [i64])` (`xs.push(77)` inside non-`mut` `[i64]` parameter): aliases caller on **both** seed interpreter and seed JIT (`xs=[0, 1, 77, 2]`).

Stopped cleanly without hacking non-`mut` array parameter semantics because changing non-`mut` `[T]` write-back/aliasing conflicts with core Rust seed invariants far beyond `stored_array_values.rs:168`:
1. **Core Bug #19 interpreter collection write-back invariant:** `function_exec.rs` (`write_back_mutable_arguments` line 4013 `param_is_mut || !is_value_type_struct(callee_val, classes)`, `write_back_method_identifier_arg` line 1742, `merge_shared_collection_fields` line 1631) and `lambda.rs` line 148 propagate all non-`mut` `Value::Array` / `ByteArray` / `Dict` / `Tuple` mutations and struct/enum shared collection handles back to callers.
2. **Multi-hop O(1) COW parking invariant (`seed_receiver_multi_hop_cow_clone_2026-08-22`):** `park_written_back_arguments` (`function_exec.rs:2810`) temporarily removes the caller's handle so `Arc::make_mut` stays O(1) across multi-hop calls (`hc_enc_*` HIR encoders: 0.57s vs 595s O(N^2) without parking), relying on `write_back_mutable_arguments` restoring the callee's mutated array.
3. **Eight compiled-lane / MIR contract tests:** seven Cranelift JIT tests in `stored_array_values.rs` (`:168` `by_value_writer_changes_the_argument_but_not_a_stored_snapshot`, `:252` `method_writing_its_parameter_keeps_a_stored_snapshot`, `:275` `method_writing_the_holder_slot_keeps_the_source`, `:305` `trait_receiver_method_write_keeps_a_stored_snapshot`, `:323` `generic_receiver_method_write_keeps_a_stored_snapshot`, `:341` `closure_value_write_keeps_a_stored_snapshot`, `:358` `extern_write_keeps_a_stored_snapshot`) plus `stored_array_copy_tests::argument_to_writing_callee_stays_an_alias` (`:178`).
4. **Engine-differential parity suite (`test/fixtures/engine_differential/packed_array_hardening.spl` & `native_untyped_packed_index_parity.rs:207`):** `fn set_at(data, i, v)` and `fn push_to(data, v)` declare non-`mut` parameters and assert caller mutation (`write u64=56,9 len=3 u8=56,200`) across interpreter, JIT, and native.
5. **SFFI runtime mutators & existing contract specs:** `extern fn rt_array_push<T>(array: [T], value: T) -> bool` / `rt_array_set` declare non-`mut` array parameters (`transient_owner_sffi.spl:98`), and `test/01_unit/compiler/backend/seed_push_tail_and_byval_aliases_{reproducer,prevention}_spec.spl` (4/4 PASS) explicitly pin these Rust seed sites while Stage 2 (`interpreter_calls.spl`) enforces strict `mut`-only parameter copy-out.

## 2026-12-22 Wave Q4 False-Close Audit (`linux_aarch64`, base `6cf648788ca05b658d01734fd5a251a34648fc90`)

- **Before edit (`tracking close --dry-run`):** `allowed_common_global` (`rc=0`) — **FALSE-CLOSE HOLE** because `3022c4be1ec` stripped `bug_blockers` while `bug_acceptance` listed only the two file-read string-pin specs.
- **Re-verified on `<frozen-wave-q-base-seed>` (`b971462491a23d668f82529274bed61f1fa738cad10d7ef8bcfbb326270668d5`):**
  - `test/01_unit/compiler/backend/seed_push_tail_and_byval_aliases_reproducer_spec.spl`: `2/2 PASS` (`1.04s`, `rc=0`)
  - `test/01_unit/compiler/backend/seed_push_tail_and_byval_aliases_prevention_spec.spl`: `2/2 PASS` (`1.81s`, `rc=0`)
- **Hole plugged:** Added unmet criterion `crit_seed_nonmut_writeback_policy` (`route_ref=seed`, `policy=specific_env`, matching `bug_scope_selectors` group `seed`), `not_run` receipt `rcpt_q4_seed_nonmut_policy_20261222`, and restored `bug_blockers` row `blk_seed_array_legacy_pin` covering the Rust seed non-`mut` array writeback invariant (`stored_array_values.rs:168`, `function_exec.rs`).
- **Status:** `Status: OPEN (P2)` — `tracking close --dry-run` now refuses closure.
