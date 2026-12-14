# Interpreter: `match` on an `Option<Enum>` value directly fires no arm

**Status:** FIXED — projected from `bug_db.sdn` status `fixed` on 2026-12-11; this record had no Status line.
## Open 2026-09-16 — needs owner triage

Reviewed in the 2026-09-16 bug-ledger normalization pass; no resolution
evidence found in the body. This is bookkeeping, not verification.

- **Filed:** 2026-08-06
- Status (re-measured 2026-09-06, **both halves**, and the old header was
  misleading in both directions):
  - **Rust seed — STILL OPEN.** This is the engine the `Engine:` line below
    names and the engine the Symptom/Repro sections measured. Re-run of this
    record's own fixture,
    `SIMPLE_EXECUTION_MODE=interpret bin/simple run
    test/fixtures/repro/compiler/enum/enum_match_after_option_unwrap_repro.spl`
    on `bin/release/aarch64-unknown-linux-gnu/simple` (50093192 bytes,
    2026-09-06 09:59):
    ```
    1 direct              = A7
    2 payload after !     = A7
    3 payloadless after ! = Green
    4 match Option direct = FALLTHROUGH   <-- this bug, unchanged
    ```
    Line 4 is the defect and it still fires. Rows 1-3 are the controls and are
    correct, so the fixture is discriminating.
  - **Pure-Simple interpreter — RESOLVED.** The "Fix landed" section below is
    real and its regression spec re-runs green:
    `test/01_unit/compiler_core/interpreter/option_wrapped_enum_match_variant_spec.spl`
    is `Passed: 7 / Failed: 0` under `SIMPLE_TEST_RUNNER_RUST=1 bin/simple test`
    (same binary as host; subject is the pure-Simple
    `match_enum_variant_pattern`).
  - The bare "OPEN (P2)" header understated the pure-Simple work that had
    already landed, while the "Fix landed" heading directly under it overstated
    coverage for the seed. They are two implementations; neither is evidence
    about the other, which is exactly what this record's own "consequence worth
    internalizing" section says.
- Status re-verified 2026-08-17 by source inspection (triage shard 02).
- **Severity:** Medium-High — silent, no error, no crash
- **Component:** interpreter — Option/enum discriminant
- **Engine:** `SIMPLE_EXECUTION_MODE=interpret` ONLY. The JIT handles this case correctly.

## Fix landed (2026-08-06)

Root-caused and fixed in the pure-Simple interpreter's own match-pattern code
(`src/compiler/10.frontend/core/interpreter/eval.spl`,
`match_enum_variant_pattern`), independent of the Rust-seed measurement
below (confirmed a genuinely different root cause from the sibling JIT bug,
exactly as this doc predicted).

**Root cause.** `match_enum_variant_pattern` recognizes the "boxed enum"
runtime shape purely by the presence of a `__tag` field (`val_is_boxed_enum`),
then compares that field's TEXT directly against the target pattern's variant
name. An `Option::Some`/`Option::None` wrapper (the boxed struct
`eval_option_binding_value`/`eval_try` already know how to unwrap by struct
name elsewhere in this same file) is itself boxed exactly the same way
(`__tag` = `"Some"`/`"None"`, `__payload` = the wrapped value) — so when the
scrutinee is such a wrapper, the tag compared was the WRAPPER's own tag,
never the enum's: `"A"`/`"C"` can never equal `"Some"`, so every real-variant
arm silently failed and control fell to `case _` (or, with no wildcard arm,
returned nil with only a warning). The bare-name pattern path (`case Red:`,
same file, ~line 823) had the identical defect via its own duplicate
boxed-tag comparison.

**Fix.** `match_enum_variant_pattern`, when the scrutinee is boxed and the
target variant is neither `"Some"` nor `"None"`, now checks the scrutinee's
own STRUCT NAME (not merely the presence of `__tag`) for literally
`"Option::Some"` / `"Option::None"` before comparing tags. If so it unwraps
one layer — recursing into the payload for `Some`, or reporting no-match for
`None` — before ever comparing the outer tag against the target variant. This
mirrors how `!`/`.unwrap()` already unwrap such a wrapper elsewhere in this
interpreter (`eval_try` in `eval_access.spl`). The bare-name pattern path now
delegates to the same fixed function instead of duplicating the (buggy)
tag-compare logic.

**Verified directly, not just via the Rust seed.** Both
`match_enum_variant_pattern` and the value constructors it depends on
(`val_make_struct` et al.) are plain exported functions in the pure-Simple
interpreter, reachable from an sspec `it` block via
`use compiler.core.interpreter.eval.{match_enum_variant_pattern}` /
`use compiler.core.interpreter.value.{val_make_struct, ...}` — this let the
bug be reproduced and the fix be verified as REAL BEHAVIOR (not a
source-text assertion) entirely inside the pure-Simple interpreter, without
needing a full bootstrap: before the fix,
`match_enum_variant_pattern(Option::Some(E::A(7)), "A", [])` returned
`false`; after the fix it returns `true`, with the plain-boxed baseline
(`match_enum_variant_pattern(E::A(7), "A", [])`) unaffected (`true` in both
cases). (Driving the FULL pipeline — `core_interpret`/`_core_run_pipeline`,
which would exercise the exact fixture's `main()` end-to-end — hit unrelated
cross-module symbol-resolution gaps, `jit_init_with_backend not found` then
`val_reset not found`, when invoked this way from a hosted spec; calling the
fixed function directly sidesteps that and is a strictly stronger check of
the actual defect anyway.)

**Regression spec:**
`test/01_unit/compiler_core/interpreter/option_wrapped_enum_match_variant_spec.spl`
(7 examples: plain-boxed baseline positive/negative, `Option::Some`-wrapped
payload-carrying and payloadless variants, `Option::Some` wrapper against an
unrelated variant, `Option::None` wrapper against any real variant, and that
`Some`/`None` patterns still match the wrapper itself rather than being
unwrapped). Sabotage-checked: reverting the fix reproduces exactly 2 failures
(the two "the bug" examples) while the other 5 (including the
`Some`/`None`-still-match-wrapper case) stay green; reapplying restores all 7.

## Symptom

Matching an `E?` value **directly**, without force-unwrapping it first, falls
through every declared arm under the interpreter. Nothing throws; the match
executes and simply recognizes no variant.

## Why this is filed separately

This is the **exact inverse** of
`enum_match_no_arm_when_entry_in_same_package_2026-08-06.md` (the `?`-to-`!`
force-unwrap defect, which is JIT-only). Same fixture, opposite engines:

| case | JIT (default) | `interpret` |
|---|---|---|
| direct construct + match | `A7` | `A7` |
| payload variant after `!` | **FALLTHROUGH** | `A7` |
| payloadless variant after `!` | **FALLTHROUGH** | `Green` |
| **match the `E?` value directly (no `!`)** | `A7` | **FALLTHROUGH** ← this bug |

They are two distinct defects with opposite engine polarity and almost certainly
different causes, so fixing one will not address the other.

## The consequence worth internalizing

**Neither engine is a control for the other on Option/enum matching.** "It works
under `interpret`" is not evidence the JIT path is sound, and "it works under the
JIT" is not evidence the interpreter path is sound. Any triage that uses one
engine to validate the other on this code shape is invalid.

Both failures are also *silent*: a reducer that matches no arm returns unchanged
state. A spec asserting post-match state fails with a confusing diff; a spec
asserting only that the surrounding code ran **passes vacuously**.

## Repro

`test/fixtures/repro/compiler/enum/enum_match_after_option_unwrap_repro.spl`,
line 4 of its table. Run it under `SIMPLE_EXECUTION_MODE=interpret`.

Measured with the Rust bootstrap seed
`bin/release/x86_64-unknown-linux-gnu/simple` (md5
`ed53cc5f255e269ca27c4cd83b17aef9`), which is what `bin/simple` currently is.

## Not yet done

- ~~Cause not localized.~~ DONE — see "Fix landed" above:
  `match_enum_variant_pattern` compared an `Option::Some`/`None` wrapper's own
  tag instead of unwrapping it first.
- ~~Not determined whether payloadless enums behave the same here~~ DONE —
  they do (see the payloadless regression example); payloads are irrelevant
  here too, same as the sibling JIT defect.
- ~~No fix attempted: the measured failure is in the Rust seed~~ SUPERSEDED —
  the same defect shape was independently reproduced and fixed directly in
  the pure-Simple interpreter (in scope), verified by real execution rather
  than by relying on the Rust-seed measurement. Not re-verified against the
  ORIGINAL committed fixture end-to-end (that requires driving `main()`
  through the full pipeline, which hit the unrelated symbol-resolution gaps
  noted above) — still worth doing once a pure-Simple self-hosted binary is
  available and those gaps are separately resolved.

## Related

- `enum_match_no_arm_when_entry_in_same_package_2026-08-06.md` — the inverted,
  JIT-only sibling. Read both together.
- Interpreter Option encoding uses `__tag`, not a struct name.
- Neither engine is trustworthy in isolation (2026-07-27).

## ALREADY_FIXED — verified 2026-08-17 (P2 triage, compiler lane)

Reproduce-first re-run of the recorded reproducer at HEAD:

```
$ bin/simple test test/01_unit/compiler_core/interpreter/option_wrapped_enum_match_variant_spec.spl
Results: 7 total, 7 passed, 0 failed          # rc=0
```

`match` on an `Option<Enum>` value now fires the correct arm. Closing as
already fixed; no source change was made by this lane.



## Re-measurement 2026-11-05 — SEED FIX LANDED (94bb1e16459); tracked binary predates it; JIT residual open

Binary A (tracked release/1.0.0 seed `bin/simple.exe`, committed 2026-10-31 as
5a6bd3fd58c — PRE-fix): fixture row 4 = FALLTHROUGH under
`SIMPLE_EXECUTION_MODE=interpret`, unchanged from every prior session.

Binary B (seed rebuilt 2026-11-05 from source containing 94bb1e16459
"fix(seed): match on Option<enum> looks through Some for user enum variant
patterns", 2026-11-03): fixture row 4 = **A7**. All four rows green on both
engines.

The seed fix adds, in `interpreter_patterns.rs` `Pattern::Enum`, exactly the
unwrap the pure-Simple interpreter got 2026-08-06: a `Value::Enum` scrutinee
whose enum is `Option` and whose variant is `Some`, matched against a pattern
that is neither `Some`/`None` nor names `Option`/`Result`, recurses into the
payload before comparing tags.

Regression gate added with this note:
`test/01_unit/compiler/interpreter/option_enum_match_variant_spec.spl` +
`probe_option_enum_match.spl` (8 checks: implicit/explicit/local construction
shapes, match expression form, `Some(...)`-wrapped pattern regression guard,
nil fall-through and `case nil:` controls). Verified red-before on binary A
(interpreter `it` red, 2/3) and green-after on binary B (3/3), ~0.7s. The spec
stays red until the tracked seed binary is refreshed past 94bb1e16459.

STILL OPEN — JIT lane only: the cranelift JIT match lowering does not strip
the Some box for user-variant patterns when the value was built by an explicit
`Some(...)` construction (`fn f() -> Evt?: Some(Evt.Click(x: 5))`, or a local
`val a = Some(Evt.Click(...))`); those shapes silently take the wildcard. The
nested form `case Some(Evt.Click(x))` additionally binds the payload to nil.
Pinned verbatim by the spec's third `it` so the numbers cannot move unnoticed.
Tracked under
enum_pattern_match_optional_value_silent_fallthrough_2026-07-20.md.

## Verification 2026-11-25 (P2 ledger sweep, Windows worktree) — RESOLVED on the tracked binary

The tracked pinned binary `bin/simple.exe` (38,403,072 B, Rust seed
v1.0.0-rc.1, last refreshed by `41dbae93225` on 2026-11-17) now postdates the
seed fix `94bb1e16459` (2026-11-03). Re-ran this record's own fixture on both
engines:

```
$ SIMPLE_EXECUTION_MODE=interpret bin/simple.exe run test/fixtures/repro/compiler/enum/enum_match_after_option_unwrap_repro.spl
1 direct              = A7
2 payload after !     = A7
3 payloadless after ! = Green
4 match Option direct = A7    <-- was FALLTHROUGH on every pre-refresh binary
```

Default (JIT) mode prints the identical four rows, row 4 = `A7`.

The interpreter defect this record tracks is RESOLVED on the binary every
lane actually runs. Stated limit: the two regression specs
(`test/01_unit/compiler/interpreter/option_enum_match_variant_spec.spl`,
`test/01_unit/compiler_core/interpreter/option_wrapped_enum_match_variant_spec.spl`)
could not be executed via `bin/simple.exe test` at this HEAD — the pinned
seed rejects `@representation_boundary` (added repo-wide by `cfd89933699`)
inside the test runner itself, so every `test` invocation fails before any
example runs. The fixture run above is the direct execution evidence. The
JIT residual for explicit `Some(...)` construction shapes remains open under
`enum_pattern_match_optional_value_silent_fallthrough_2026-07-20.md`, exactly
as the 2026-11-05 note records; it is out of scope for this record.
