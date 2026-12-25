# HIR rejects `return ()` in a `fn main():` that declares no return type

- **Date:** 2026-09-01
- **Status:** VERIFICATION PENDING (reopened 2026-12-24, see the end). Earlier note: CLOSED 2026-11-09 (stale) — FIXED by `8a4fe2ae2b3` (fix(hir):
  untyped fns infer return type from tail value, 2026-11-06, merged on
  release/1.0.0). The doc repro `fn main(): print("hello"); return ()` now
  lowers with zero HIR errors; guard spec
  `test/01_unit/compiler/hir/return_unit_in_untyped_main_spec.spl` 1/1 PASS on
  the seed interpreter at release/1.0.0 HEAD 2026-11-09.
- **Found by:** goal item 2, x86_64 WM host-Vulkan lane, while re-measuring
  `hir_register_imported_symbol_inner_self_bound_to_bool_2026-09-01.md`.

## Symptom

This entry fails phase 3 (HIR lowering):

```
fn main():
    print("hello")
    return ()
```

```
HIR lowering error in <entry>: untyped function returns a value:
function 'main' returns a value but declares no return type; add '-> T'
```

Deleting the `return ()` line makes the same entry lower, monomorphize and
reach codegen.

## Why this is a defect and not just a bad fixture

`return ()` returns UNIT, not "a value". An untyped `fn` already has unit
return type, so `return ()` is the explicit spelling of exactly what the
signature says. The diagnostic's own advice — "add `-> T`" — has no correct
`T` to suggest here.

The shape is **in the tree and load-bearing**, so this is not a hypothetical.
Four tracked files use `fn main():` with no declared return type and a bare
`return ()` in the body:

- `src/app/llm_caret/agent_manager_view.spl` (product code)
- `test/01_unit/compiler/mir/native_build_if_payload_spec.spl`
- `test/01_unit/compiler/mir/native_build_finally_stack_spec.spl`
- `test/01_unit/lib/db/dbfs_device_backed_write_spec.spl`

Note the second and third are **native-build MIR specs** — the very lane this
diagnostic fires on.

There is also a known counter-pressure making the form attractive: a `describe`
block directly in `fn main` exits 1 with a phantom failure, and the recorded
remedy for that is to end `main` with `return ()`. So the codebase has one rule
pushing authors toward `return ()` and HIR rejecting it.

## Cost it has already caused

The repro snippet published in
`hir_register_imported_symbol_inner_self_bound_to_bool_2026-09-01.md` uses this
exact shape. Every run of that documented repro therefore died on the FIXTURE,
not on the defect it was written to isolate — and because the phase-3 failure
branch discarded its diagnostics (fixed separately, see that document's
"Diagnostics-transport defect" section), the real message was invisible. Two
defects compounded into an eight-minute repro that measured nothing.

## Not yet determined

- Whether the reject is in the untyped-return check itself or in how `()` is
  classified upstream of it (is `()` reaching the check as a unit literal, or
  as a value-bearing expression?). The fix belongs wherever `()` stops being
  recognised as unit; do not "fix" this by relaxing the untyped-return check
  generally, which would let genuinely value-returning untyped functions
  through.
- Whether the four files above currently compile on any lane, or are simply
  never native-built.

## Addendum 2026-11-11 — P3 lane compiler3 verdict: SUPERSEDED

Triage on refreshed seed (build-commit 0791c2b7f4a7, bin/simple.exe 37577216 bytes)
at release/1.0.0 tip 7d4140c1a6b3 (work/p3-compiler3-20261111).

- Prior closure (2026-11-09, recorded above) cites fixing commit 8a4fe2ae2b3 and
  guard spec `test/01_unit/compiler/hir/return_unit_in_untyped_main_spec.spl`.
- Seed-smoke re-verification (2026-11-11):
  `SIMPLE_LIB=src SIMPLE_BINARY=$PWD/bin/simple.exe bin/simple.exe test test/01_unit/compiler/hir/return_unit_in_untyped_main_spec.spl --mode=interpreter --no-cache`
  → SPEC FILE VERDICT outcome=OK, declared>=1 executed=1 passed=1 failed=0.
- Verdict: SUPERSEDED. No code change.

---

## 2026-11-11 (lane p3fix-comp7-20261111) — re-verified FIXED, no header change needed

Independent re-verification of the compiler3 addendum on this lane's fresh
worktree (base `a64cda1ee32d`, tracked seed `bin/simple.exe`,
build-commit 46fe8f6b6def):

- Fixing commit present in this branch: `8a4fe2ae2b39` ("fix(hir): untyped fns
  infer return type from tail value; robust requires -> T").
- Guard spec `test/01_unit/compiler/hir/return_unit_in_untyped_main_spec.spl`
  (`--mode=interpreter --no-cache`) → `outcome=OK, executed=1 passed=1 failed=0`.

Disposition confirmed: FIXED by `8a4fe2ae2b3` (doc marked CLOSED 2026-11-09)
before this campaign; header already carried the CLOSED status, so no flip was
required. This row was already resolved going into the P3 pass.

## 2026-12-24: reopened, the close of 2026-11-09 was wrong

A compiled compiler (Phase 3, sha256 baba8370fa16, source 55ee3c4b00e) still rejects `return ()`: `simple run` of
`examples/09_embedded/simpleos_nvme_fw/fw/admin_transport_check.spl` stops with five of these errors. `8a4fe2ae2b3` covers a tail `()`,
not a `return ()`. The guard spec set `SIMPLE_BOOTSTRAP=1`, and that route never raises the diagnostic, so it could not fail.

Fix: the return scan treats `return ()` as a bare return (`ast_expr_is_unit_literal_v1`), in the statement and in the expression form.
The spec now runs without the variable and has an early return in a function and in a method, and one shape that must still be rejected.
Before the fix 2 of its 3 cases fail. Open: the same run with a compiler that contains the fix.

The scan no longer sees `return ()`, so `return ()` beside `return 5` now infers `i64`. MIR refuses `return ()` with E-SFFI-016 in a
function whose type cannot hold unit (`i64`, `i64?`, `text`); without that check the tuple pointer would leave as the declared value
(`test/01_unit/compiler/50.mir/bare_return_in_valued_fn_spec.spl`).
