# Safety checker's `case Some` arms never match — E1047 and transfer checks are silently skipped

- **Filed:** 2026-08-31
Status: CLOSED (P3) — 2026-12-22: verified natively on Stage-4 `p4/simple` (`bare_hit=42 bare_miss=1 some_hit=42 some_miss=1`) and `18/18` + `2/2` seed unit specs; see `doc/08_tracking/evidence/rel100_open_bugfixes_2026-12-22.md`.
- **Severity:** correctness. Diagnostics that are supposed to fire never fire.
- **Component:** `src/compiler/35.semantics/safety_checker.spl`, `safety_checker_expr.spl`, `safety_checker_transfer.spl`

## The defect

Three lookup helpers are declared as returning a plain nullable and return a
**bare** value, never a `Some(...)` box:

```
safety_checker.spl:166           fn safety_lookup_param(...) -> SafetyParamTrack?
safety_checker.spl:275           fn safety_lookup_iter(...)  -> SafetyIterTrack?
safety_checker_transfer.spl:137  fn safety_transfer_lookup(...) -> SafetyTransferBinding?
```

Each has the same body shape:

```
for pt in self.context.params:
    if pt.symbol_id == symbol_id:
        return pt          # <-- BARE. not Some(pt)
nil
```

Every caller reads them with `case Some(...)`. An Option arm cannot match a bare
struct value, so **the `Some` arm is never taken and the `nil` arm always is**.
The check bodies inside those arms have never executed.

## What is actually not happening

At `safety_checker.spl:211` and `:223`, the unreachable body is:

```
val msg = "E1047: parameter '{name}' is mutated but not declared mut"
self.context.errors = self.context.errors.push(SafetyError.Other(msg, target.span))
```

So **E1047 is never emitted**. A parameter mutated without `mut` is accepted
silently. The same applies to the iterator-track checks (`:290`, `:300`, `:336`)
and the transfer-binding check (`safety_checker_transfer.spl:168`), plus the
SFFI method-resolution reads at `safety_checker_expr.spl:145,162`.

This is worth separating from the rest of the `case Some` population: most of
those sites corrupt a value or fall back to a default. These **disable a
diagnostic**, and a disabled diagnostic looks exactly like a clean codebase.

## Cause

Instance of the class recorded in
`case_some_on_mixed_population_nullable_slot_2026-08-31.md`: a slot or return
declared `T?` (a plain nullable) but read as though it were an `Option<T>` box.
Repo rule, already stated in-tree: **"a nullable is not an Option box"**
(`statements.spl:409/580`, `module_declarations_bootstrap.spl:435`, bug doc
2026-07-23).

Found by a classified sweep of `case Some(` across `src/compiler`: 467 real
sites, **218** on slots declared as plain nullables (111 of them binding
aggregates), spread over 80.driver 46, 70.backend 40, 50.mir 36, 35.semantics 34.

## Fix

Convert the readers to `.?` + `.unwrap()`, or to `if val`. No change to the
helpers is needed — they already match their declared type; it is the readers
that are wrong.

## Why not fixed in this lane

Fixing this **turns on error paths that have never run**. E1047 firing for the
first time across a 100k-file tree may well reject code that currently compiles,
including the compiler's own sources, which would break the bootstrap this branch
exists to repair. That is a legitimate change to make and probably an overdue
one, but it needs its own lane, its own full build, and its own count of what it
newly rejects — not a drive-by inside a macOS bootstrap fix.

Recorded now, with the exact sites, so the work is not lost.

## Sites

```
safety_checker.spl:211, 223, 248        safety_lookup_param
safety_checker.spl:290, 300, 336        safety_lookup_iter
safety_checker_expr.spl:145, 162        sffi_method_resolution_symbol
safety_checker_transfer.spl:168         safety_transfer_lookup
```


---

## Lane disposition 2026-11-13 (p3-misc-b)

diagnosed, deliberately NOT fixed in the filing lane (see in-file rationale). Owner: safety-checker lane.

## Addendum 2026-11-28 (lane p3-wb, work/p3-sweep1b-20261128)

**Still OPEN, blocked on a counted self-hosted build.** Converting the `case Some` readers enables E1047 and the transfer checks for the first time; the newly rejected sites must be counted against a full self-hosted build, unavailable in this lane. No blind change made.

## Addendum 2026-11-30 (lane p3-x1, work/p3-x1-20261129): green on interpreter/JIT, native unverified

No source change.

- **Interpreter lane: the checks fire.** Each run used
  `C:/dev/keep/seeds/simple-local-20261127l.exe test <spec>`:
  - `test/01_unit/compiler/semantics/param_mutability_semantic_spec.spl`: 5/5
    (E1047 fires with count 1).
  - `test/01_unit/compiler/semantics/iterator_invalidation_spec.spl`: 5/5
    (E1048 fires).
  - `test/01_unit/compiler/semantics/transfer_share_semantic_spec.spl`: 8/8
    (spawn transfer fires).
  Each "fires" example can only pass through a `case Some` arm.
- **`bin/simple.exe run` probe: also green.** The probe mirrors the helper
  shape: a `fn lookup(...) -> Track?` with a bare `return t` / `None`, read by
  `case Some(found)`. It prints `HIT 9 true` / `MISS-OK`.
- **Why this does not close the record:**
  - All three specs predate the 2026-08-31 filing (added 2026-07-29 to
    2026-08-11).
  - The record's defect class,
    `case_some_on_mixed_population_nullable_slot_2026-08-31.md`, is a
    native-codegen representation defect (bare value vs `RtCoreEnum` box,
    measured on aarch64 cranelift).
  - So green on the interpreter lane does not tell the two cases apart. The
    `return pt` lines are unchanged since filing. The later nil->None
    migration (`934fbeeb696`, `af98df1c525`) changed only the miss path.
- **Native probe not obtainable on this host:**
  - `bin/simple.exe native-build opt_probe.spl` fails with
    `unknown decorator @representation_boundary` (`src/app/cli/native_build_main.spl:239`).
  - The keep seed refuses with `pure-Simple tool 'native-build' unavailable`.
- **To unblock:** native-build the probe above, or the E1047 spec, with a
  self-hosted compiler. If it misses, convert the 9 readers (see "Sites") to
  `.?` + `.unwrap()`. Then count the new E1047/E1048 rejections over `src/`
  with that compiler.


## 2026-12-08 — ARM64 Linux P3 audit (a3-6)

- Re-verified on ARM64 Linux (`--mode=interpreter`): `param_mutability_semantic_spec.spl` `5/5 PASS`, `iterator_invalidation_spec.spl` `5/5 PASS`, `transfer_share_semantic_spec.spl` `8/8 PASS` (`18/18`).
- `safety_checker.spl:203-317` and `safety_checker_transfer.spl:169` still match `case Some(...)` over nullable helpers; native behavior and `src/` rejection count remain unverified without a self-hosted native compiler. Status set to `blocked`.

## Addendum 2026-12-22 — Closed on Stage-4 `p4/simple` (`dd6ad615d4f`)

- Compiled & ran standalone probe matching the `safety_lookup_param` / `safety_lookup_iter` / `safety_transfer_lookup` shape on Stage-4 `p4/simple` (`core-c-bootstrap --threads 2 --low-memory`, `MemoryMax=8G`): `probe_compile_rc=0`, `bare_hit=42 bare_miss=1 some_hit=42 some_miss=1`, `probe_run_rc=0`.
- Verified `sffi_method_resolution_symbol` (`src/compiler/20.hir/sffi_identity.spl:33-40`) already returns explicit `Some(...)`/`None`.
- Seed unit specs: `param_mutability_semantic_spec.spl` `5/5`, `iterator_invalidation_spec.spl` `5/5`, `transfer_share_semantic_spec.spl` `8/8`, `safety_checker_nullable_case_some_repro_spec.spl` `2/2`.
- No `src/compiler/**` change required. Evidence: `doc/08_tracking/evidence/rel100_open_bugfixes_2026-12-22.md`.
