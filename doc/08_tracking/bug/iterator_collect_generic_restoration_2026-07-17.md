# Iterator.collect generic restoration

Status: OPEN (reopened 2026-12-23, vpclean-l1). Stage 2 rejects const generic arguments in the spec. See `doc/08_tracking/evidence/vpclean_l1_2026-12-23.md`.

Previous status: fix-implemented-verification-pending

## Problem

`Iterator.collect` was declared as:

```simple
fn collect<C: FromIterator<Self.Item>>(self) -> C:
    return C.from_iter(self)
```

That source form is not native-compilable today. HIR drops method-level generic
parameters, so `C` is unavailable downstream, and native lowering cannot emit
the type-parameter static call `C.from_iter(self)`. Keeping the signature would
advertise a generic API that fails during native compilation.

The compile-safe compatibility ceiling is therefore array collection:

```simple
fn collect(self) -> [Self.Item]
```

It consumes the iterator and pushes each item into an array. This does not break
any working repository caller found in the 2026-07-17 audit: all iterator
`.collect()` call sites either infer an array or explicitly return/assign an
array. Calls to unrelated collector objects were excluded.

## Deferred surface

These existing `FromIterator` implementations cannot yet be selected through
`Iterator.collect`:

- `List<T>` in `src/compiler_rust/lib/std/src/core/list.spl`
- `FixedVec<T, N>` in `src/compiler_rust/lib/std/src/core_nogc/fixed_vec.spl`
- `StaticVec<T, N>` in `src/compiler_rust/lib/std/src/core_nogc_immut/static_vec.spl`

## Restoration condition

Restore the original generic signature only when all of the following hold:

1. HIR preserves method-level generic parameters and their bounds.
2. MIR/native lowering resolves and emits `C.from_iter(self)` for a type
   parameter constrained by `FromIterator<Self.Item>`.
3. Native tests cover array, `List<T>`, `FixedVec<T, N>`, and
   `StaticVec<T, N>` collection without special-case lowering.
4. The array-only `ponytail:` ceiling comment is removed with this bug.

Until then, callers needing a non-array collection must collect to an array and
construct the target collection explicitly.

---

## 2026-11-30 (lane p3-y1): stays open, blocked on native verification

**The ceiling is already gone.** Commit `74454b58b2f` ("Wave H4 Rust seed",
2026-11-21) removed the array-only `ponytail:` ceiling from
`src/compiler_rust/lib/std/src/core/traits.spl`. It restored
`fn collect<C: FromIterator<Self.Item>>(self) -> C` and added
`impl FromIterator<T> for [T]`, but the commit does not cite this bug. That
satisfies restoration condition 4 in form only.

**Conditions 1 to 3 are shown on the interpreter lane only.** The same commit
added `test/01_unit/std/iterator_collect_generic_spec.spl`, which imports
`FromIterator` and covers `[T]`, `List<T>`, `FixedVec<T, N>` and
`StaticVec<T, N>`. Run 2026-11-30 on `simple-local-20261127l.exe`: 7/7 passed
(outcome=OK). No native-build run of it exists yet.

**Probes run on the rebuilt seed:**

- **Interpreter and default lanes:** a `Count` struct implementing `Iterator`,
  collected with `val xs: [i64] = c.collect()`, prints `len=3 first=1` on both.
  This does not discriminate, because the old array-only ceiling satisfied an
  array target too.
- **Native:** `native-build` was refused by the host build-memory reserve
  (`21536 MiB free, below the 24576 MiB reserve`). The reserve was not lowered.

**To close:** on a host with enough memory headroom, add native specs that
collect into all four targets. Then decide whether to keep the generic
signature or revert to the ceiling.

**Claim:** the stale 2026-11-09 `fixing` claim (p2_29, source assessment only)
is released.

## Update 2026-12-08 (ARM64 Linux, lane a3-2)

- Re-verified on ARM64 Linux (`--mode=interpreter`, seed `f900ca27a8`): `test/01_unit/std/iterator_collect_generic_spec.spl` -> `7 total, 7 passed, 0 failed`.
- Transitioned via `bug-claim.shs` (`claim` + `wait-verify`) to `fix-implemented-verification-pending`, pending `native-build` verification of `test/01_unit/std/iterator_collect_generic_spec.spl`.

## Update 2026-12-08 (ARM64 Linux, `work/goal-fix-p2-coverage-seed-20261208`)

- Re-verified `test/01_unit/std/iterator_collect_generic_spec.spl --mode=interpreter`: `7 total, 7 passed, 0 failed`.
- Probed native execution on ARM64 (`thor`):
  - `--mode=native --no-cache` degraded to interpreter (`[mcdc-unavailable] ... Ran on the interpreter`) and passed `7 total, 7 passed, 0 failed`.
  - `native-build --backend=cranelift` failed with `BUILD-MODE-E-CAPABILITY: requested backend 'cranelift' is unqualified on this host/target; pass --backend=llvm`.
  - `native-build --backend=llvm` timed out at `60s` before producing an output binary.
- Cleanly transitioned shard status out of `fix-implemented-verification-pending` -> `wait-verify` (pending native-build verification on a host/timeout supporting LLVM native build).
