# Method/field access on a `Result<T,E>` compiles and returns a garbage sentinel instead of a type error
## Open 2026-09-16 — needs owner triage

Reviewed in the 2026-09-16 bug-ledger normalization pass; no resolution
evidence found in the body. This is bookkeeping, not verification.

**Date:** 2026-09-06
**Status:** VERIFICATION PENDING — MIR refusal (`38ab75cfa8e`) applied; awaits Stage-3 native rebuild (`blk_c21f_native_rebuild_20261222`) and 157-file rescan
**Found by:** orchestrator, while re-running the caret_workbench RED-before
reproductions — a stale probe accessed `.content` on a `Result<MuxCapture,text>`
and produced two FALSE test failures that looked like live defects.
**Binary:** `src/compiler_rust/target/release/simple` (37,328,472 B, 2026-09-05
21:22), macOS arm64. Also reproduces on `target/bootstrap/simple`.

## Symptom

Calling a method (or reading a field) on a `Result` value — rather than on its
unwrapped payload — is accepted by the compiler and yields a garbage sentinel at
runtime. No error, no warning, no diagnostic.

## Reproduction

`build/nb/fixtures/probe_result_field.spl`:

```simple
fn mk(ok: bool) -> Result<i64, text>:
    if ok: Ok(42) else: Err("nope")

fn main():
    val r = mk(true)
    print("ok_case_len={r.len()}")
```

```
$ src/compiler_rust/target/release/simple run build/nb/fixtures/probe_result_field.spl
ok_case_len=<value:0xffffffffffffffff>
```

`i64` has no `.len()` either, so this is not payload auto-deref — the call is
resolving to nothing and the result is an uninitialised sentinel.

## Why this matters more than an ordinary type gap

It silently converts a **signature change into a false test failure**. When
`smux_capture` changed from returning `MuxCapture` to `Result<MuxCapture, text>`,
an older probe reading `cap.content` kept compiling and started producing wrong
values. Two of its six examples then failed, and those failures read exactly like
unfixed product defects — they cost a verification pass real time and nearly
produced a wrong conclusion that two shipped fixes had not landed.

The correct behaviour of both code paths was confirmed separately with proper
`match` handling:

```
H001 send_text_on_childless_pane_is_ok=false     # refused, not buffered
H001 capture content=<>  echoed=false            # no echo
H003 typed_error=unknown pane: no-such-pane      # not a fabricated row
```

So the product was right and the probe was wrong — but nothing in the toolchain
said so.

## Unblock condition

A method or field access on a `Result<T,E>` that is not a member of `Result`
itself must be a compile-time error naming the needed `match`/unwrap. Silently
accepting it and returning `<value:0xffffffffffffffff>` is the part that must not
survive.

Related family — silent-wrong-value defects found in the same session:
`doc/08_tracking/bug/nested_array_element_bound_to_var_copies_2026-09-05.md`
(binding a nested array element copies; writes vanish) and
`doc/08_tracking/bug/module_var_write_lost_when_rhs_method_reads_me_2026-09-05.md`
(module-level `var` write discarded when the RHS reads `me`). All three fail in
the same direction: the program keeps running and gives a plausible wrong answer.



## Addendum 2026-11-11 (lane ne15) — LIVE; garbage sentinel still reproduces on the fresh seed

**Verification actually run** (worktree simple-p3-ne15-20261111, tip
f7640d20a458, fresh seed 46fe8f6b6def, seed-smoke):

```sh
SIMPLE_LIB=src SIMPLE_BINARY=$PWD/bin/simple.exe ./bin/simple.exe run \
  build/p3-ne15/fixtures/probe_result_field.spl --mode=interpreter
# ok_case_len=<value:0xffffffffffffffff>
```

The doc's verbatim repro still compiles and still prints the garbage sentinel
on the fresh seed — no type error, no diagnostic. The unblock condition (a
compile-time error naming the needed `match`/unwrap) is NOT met. Status stays
OPEN.

**Fix path / grant needed:** the guard belongs in the seed's semantic phase —
a method/field access on a `Result<T,E>` receiver naming a member that is not
declared on `Result` itself must be a fatal diagnostic instead of resolving to
nothing — mirrored in the self-hosted compiler. This lane cannot rebuild the
seed (no cargo/rustc) and has no self-hosted binary, so no code change was
attempted. Grant for the fixing lane: rebuild the seed after the semantic
guard lands (`cd src/compiler_rust && cargo build --release`, or the repo's
seed-rebuild script), then re-run the repro above; expected output is a
compile-time type error, not `<value:0xffffffffffffffff>`.

## 2026-11-13 triage (P3 misc-a lane, work/p3-misc-a-20261113)

**LIVE (confirmed)** — ne15 re-verified verbatim on the fresh seed: still prints <value:0xffffffffffffffff>, no diagnostic. Fix belongs in the seed semantic phase (Result receiver member access must be a fatal error), mirrored self-hosted; seed-rebuild grant recorded.


## Addendum 2026-11-13 (lane work/live-p3-l3-20261113 (worktree lp3-wt, base f790f7f266e = origin/release/1.0.0 tip, seed binary build-commit 46fe8f6b6def))

Re-verified LIVE verbatim on this base: the doc's probe
(`build/nb/fixtures/probe_result_field.spl` shape, `r.len()` on a
`Result<i64, text>`) compiles with no diagnostic and prints
`ok_case_len=<value:0xffffffffffffffff>` under `run --mode=interpret` as well
as the default lane. The unblock condition (fatal compile-time error naming the
needed match/unwrap) is still unmet. Guard belongs in the seed semantic phase,
mirrored in the self-hosted compiler; no seed rebuild was performed in this lane.

## Addendum 2026-11-28 (lane p3-wb, work/p3-sweep1b-20261128)

**Still OPEN, LIVE.** Verbatim repro on seed `simple-local-20261127l.exe`: `ok_case_len=<value:0xffffffffffffffff>`, rc=0. Blocked: fix is a Rust-seed semantic guard plus seed rebuild (no cargo target dir in this lane; cold build exceeds the time box).

## Fix 2026-11-29 (p3, work/p3-result-sentinel-20261129)

Seed: `reject_unknown_result_method` in `hir/lower/expr/mod.rs` raises `LowerError::ResultMethodNotFound` (strict marker, not demotable to the interpreter) for a method that is not a Result member and is declared by no impl/trait/function. Self-hosted: `result_builtin_method_name` guard in `30.types/type_infer/inference_expr_calls.spl`. Pin: `unknown_method_on_result_is_rejected`. Status fix-implemented-verification-pending; the pure-Simple edit is unrun (no self-hosted binary here).

### Review follow-up 2026-11-29

- UFCS free functions (`fn describe(r: Result<..>)` called as `r.describe()`) are admitted: the seed check now also matches BARE names (`k == method`, `f.name == method`, `imported_fn_owners`, `fn_param_defaults`). Pin: `ufcs_free_function_on_result_is_not_rejected`. The pure-Simple guard sits behind `not has_resolved_method`, and UFCS free functions resolve as `FreeFunction`, so they already escape it.
- A Result type that came from a suffix-GUESSED method return is now tagged in `suffix_guessed_return_types` and never rejected.
- **Known limit:** the "declared anywhere" escape is loose. Any loaded module declaring a same-named method (e.g. `X.len`) re-admits `r.len()`, so the fix mostly fires in import-free programs and does not yet cover the full stdlib-loaded case. Tightening needs receiver-typed resolution (follow-up).

## 2026-12-08 ARM64 Linux verification (A3-V2)

- **Status:** `wait-verify` — seed `reject_unknown_result_method` verified live on `bin/local/simple` (`r.len()` exits 1 with HIR lowering error); pure-Simple `result_builtin_method_name` present in `inference_expr_calls.spl`; awaits self-hosted native verification and 2 distinct `_spec.spl` close evidence files.

## 2026-12-23 Lane C6 — MIR refusal applied (`VERIFICATION PENDING`)

- Applied `38ab75cfa8e` onto `release/1.0.0` @ `f26b02ef093` (after prerequisite `ad6b8f58453` landed): `src/compiler/50.mir/_MirLoweringExpr/method_calls_literals.spl`, `result_predicates.spl`, and `test/01_unit/compiler/mir/result_unknown_method_rejected_spec.spl`.
- Verified passing on `linux_aarch64` tip seed (`e834f73b619`, interpreter):
  - `test/01_unit/compiler/mir/result_unknown_method_rejected_spec.spl` — 4/4 PASS
  - `test/01_unit/compiler/interpreter/option_result_method_dispatch_spec.spl` — 7/7 PASS
  - `test/01_unit/compiler/mir/static_method_never_owns_foreign_receiver_spec.spl` — 5/5 PASS
- Still held `verification_pending`: `blk_c21f_native_rebuild_20261222` requires a rebuilt Stage-3 native binary refusing `result_push_rejected.spl` and `result_method_rejected.spl`, and the remaining 8 of 9 previously-affected files from the 157-file scan still need re-scanning.
