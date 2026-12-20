# Rust seed interpreter drops free `me` receiver writes after a `std.spec` import

- **Severity:** P3 (seed is bootstrap-only)
- **Found:** 2026-12-15 while fixing `backend_interp_free_me_fn_self_not_copied_back_2026-12-14`
- **Component:** `src/compiler_rust/compiler/src/interpreter_call/core/function_exec.rs`,
  `src/compiler_rust/compiler/src/hir/lower/module_lowering/function.rs`
- **Status:** CLOSED (fixed; verified on deployed canonical seed `380c1296513` — `seed_interpreter_free_me_receiver_writeback_spec` 8/8, `jit_free_me_receiver_writeback_spec` 3/3, `interpreter_free_me_receiver_copyback_direct_spec` 3/3)

## Reproduction

`test/01_unit/compiler/backend/interpreter_free_me_receiver_copyback_direct_spec.spl`
is 1/3 on the seed (`bin/local/simple`, sha256 `54d7f96f51a6733b`). Probes with
`me bump(self: L, v: i64)` via `simple run`:

| shape | engine | result |
|---|---|---|
| no import, script | not the interpreter write-back path | written back |
| `use std.spec`, no `main` | JIT bail -> interpreter | **lost** |
| `use std.spec`, `fn main` | JIT | written back (`self` only; `w` lost) |
| `describe`/`it` under `std.spec` | interpreter | **lost** |

## Root cause

The earlier "likely cause" was wrong: the Rust parser does mark a top-level `me`
(`parser/src/parser_impl/functions.rs:82` sets `is_me_method`; pinned by the unit test
`free_me_receiver_is_parameter_zero_whatever_its_name`).

The write was dropped in `write_back_mutable_arguments` (`function_exec.rs`). Its
aliasing pre-pass and its Ident, Field and Place arms decided write-back purely on
`p.mutability.is_mutable()`. A value-type struct receiver therefore took the by-value
lane, which merges only container handles back, so every scalar field store was lost.
The Field arm (`f(o.inner)`) additionally refused a full write-back for any value-type
struct, so a `mut` parameter passed as a one-level field lost even its container writes.

The seed JIT kept parameter 0 mutable only when it was named `self`
(`hir/lower/module_lowering/function.rs`, the `param_mutability` choice), so
`me f(w: T)` lost its write under a JIT-run `main`.

## Fix

- `param_writes_back` (`function_exec.rs`): a `mut` parameter, or parameter 0 of a
  non-static `me` function bound from the call's arguments (`SelfMode::IncludeSelf`).
  Used at the pre-pass and all three arms, and by `func_has_writeback_candidates`.
- The Field arm's full write-back now runs for `(field_param_is_mut || !value_type)`,
  mirroring the Ident arm, so `f(o.inner)` / `r_push(self.inner, v)` write back.
- HIR lowering makes parameter 0 of a free, non-static `me` function mutable whatever
  its name (Ruling A in `backend_interp_free_me_receiver_not_named_self_2026-12-15.md`).

Specs: `test/01_unit/compiler/backend/seed_interpreter_free_me_receiver_writeback_spec.spl`
(1/8 -> 8/8), `test/01_unit/compiler/95.interp/interpreter/jit_free_me_receiver_writeback_spec.spl`
(2/3 -> 3/3), `interpreter_free_me_receiver_copyback_direct_spec.spl` (1/3 -> 3/3).

## Follow-ups

- `seed_me_method_non_receiver_arg_written_back_2026-12-15`
- `seed_ufcs_free_me_receiver_write_dropped_2026-12-15`
- `free_me_receiver_reassignment_propagates_2026-12-15`
- `seed_plain_fn_receiver_hop_propagates_to_caller_2026-12-15`
