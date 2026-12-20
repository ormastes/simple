# Array.contains rejects exact highword i64 values retained by typed equality

- **ID:** `array_contains_highword_i64_identity_2026_11_30`
- **Status:** wait-verify (P2) — 2026-12-08 ARM64: interpreter repro/prevention specs PASS; seed rebuild + JIT verification pending. Previously: FIX-IMPLEMENTED-VERIFICATION-PENDING (P2)
- **Severity:** P2
- **Filed:** 2026-11-30
- **Updated:** 2026-11-30
- **Location:** `src/lib/nogc_sync_mut/test_runner/process_tracker.spl:36`
- **Reproducer:** `src/lib/nogc_sync_mut/test_runner/process_tracker.spl`

## Symptom and Notes

- P1 lazy5 build156d68b cycle4 actual owned token4611686018427387904: stored element equals incoming scalar, typed loop matches1, Array.contains false immediately after registration. Literal and reparsed i64 arrays preserve2^62 and2^62+1 distinctly; scalar equality and typed loops succeed while contains rejects both. Real --version child tree_reapedtrue exit0; membershipfalse prevents canonical untrack and retains admission slot. Receipt development-policy/pool-owner-representation/receipt.sdn and body-markers.log;5.01s; exact temporary-source restoration; no reset.
- Tracker workaround uses shared explicit typed i64 identity lookup for dedup and lifecycle membership, exact scalar identity for removal. Generic Array.contains remains OPEN; no broad language fix or native qualification claimed.

## Difficulty

- Level 3: Inspect runtime generic equality representation without truncating opaque owner tokens

## Fix & Verification Pending Seed Rebuild (2026-12-07)

- Root cause in Rust Cranelift JIT (`src/compiler_rust/compiler/src/codegen/instr/closures_structs.rs:3513`): `box_dict_key` (`rt_contains`, `rt_get`, `rt_index_get`, `rt_dict_remove`, `rt_collection_remove`) truncated `i64` keys/needles via `builder.ins().ishl_imm(raw, 3)`, corrupting every integer outside `[-2^60, 2^60 - 1]`. Replaced with `super::methods::wrap_value(ctx, builder, *arg, raw)` (`rt_value_int`), matching `rt_collection_set`.
- Verified via `cargo test -j 2 -p simple-compiler --test array_contains_highword_i64_jit` (both interpreter and newly compiled Cranelift JIT pass for `2^60`, `2^61`, `2^62 - 1`, `2^62`, `2^62 + 1`, `-2^62 - 1`, `Dict` keys, and inline/typed `contains`), plus Stage-3 `bin/simple native-build`, plus `SIMPLE_EXECUTION_MODE=interpret` on `test/01_unit/bugs/array_contains_highword_i64_identity_repro_spec.spl` (1/1) and `test/01_unit/bugs/array_contains_highword_i64_identity_prevention_spec.spl` (2/2).
- Remaining check: rebuild `/home/yoon/dev/simple/bin/local/simple` seed binary from `src/compiler_rust` and re-run `array_contains_highword_i64_identity_repro_spec.spl` under JIT mode.
