# Seed JIT drops whole-receiver reassignment in a `me` receiver

- **Severity:** P3
- **Found:** 2026-12-15, review of `work/seed-toplevel-me-20261215`
- **Component:** Rust seed JIT (HIR/MIR lowering of `me` receivers and `mut` parameters)
- **Status:** CLOSED (fixed; verified on deployed canonical seed `380c1296513` — `jit_me_writeback_followups_spec` 39/39, `seed_me_writeback_followups_spec` 39/39)

## Ruling (2026-12-15)

Rebinding a `me` receiver (`w = T(..)`) propagates to the caller. That is correct `me`
semantics and matches the release seed interpreter for a `mut` parameter (66) and for
`self = ...` in a `me` method (55). The branch seed interpreter now does the same for a
free `me` receiver (77).

## Defect

The seed JIT drops the reassignment in all three shapes:

```simple
struct PBox:
    n: i64
    items: [i64]

me free_reassign(w: PBox):
    w = PBox(n: 77, items: [1])          # JIT: caller keeps n=0, expected 77

fn mut_reassign(mut w: PBox):
    w = PBox(n: 66, items: [1])          # JIT: caller keeps n=0, expected 66

impl PBox:
    me reset():
        self = PBox(n: 55, items: [1])   # JIT: caller keeps n=0, expected 55
```

## Root cause

A `mut` parameter or `me` receiver of a value-type struct aliases the caller's storage in the JIT
(site J makes no entry copy for it, `mir/lower/lowering_core.rs` `site_j_keeps_entry_copy`), so
field stores reach the caller. A whole-local assignment `w = v` was lowered as a plain slot store
(`src/compiler_rust/compiler/src/mir/lower/lowering_stmt.rs:1762` before the fix,
`lower_lvalue` + `Store`), which rebinds the callee's slot to the new block and leaves the caller's
storage untouched.

## Fix (work/seed-me-followups-20261215)

`aliased_struct_params` (per function: `mut`/`me`-receiver params whose type copies as a value
struct) and `overwrite_aliased_struct_param` (`mir/lower/lowering_core.rs`): `w = v` to such a
parameter copies every field of the fully evaluated `v` into the storage `w` points at and keeps
the slot bound to it. A place RHS is already snapshotted by `copy_if_value_type`, so `w = other;
w.n = 1` leaves `other` unchanged; `w = T(n: w.n + 10, ..)` reads before writing. Class-typed and
scalar `mut` reassignments were probed and already agree (0 on both engines); left as is.

Limits: the overwrite is not applied inside a lambda body or to a local the array-release proof
tracks (`replaced_snapshots`); those keep the slot rebind. `native-build` could not be exercised:
the seed fails to lower `src/app/cli/native_build_main.spl` identically on the base and fixed seeds
(E-OPTION-ARG), so only the JIT lane is verified.

Specs (same cases, engine differential): `test/01_unit/compiler/backend/seed_me_writeback_followups_spec.spl` (interpreter) and `test/01_unit/compiler/95.interp/interpreter/jit_me_writeback_followups_spec.spl` (`@jit_spec_entry`, cranelift JIT).
Red on the base seed (JIT): 77/66/55 shapes all leave `n == 0`. Green: 77, 66, 55, copy 1/5,
conditional reassignment before an early return 7, on both engines.
