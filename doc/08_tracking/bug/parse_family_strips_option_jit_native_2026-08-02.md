# BUG: the `parse_*` text-method family silently strips the Option on JIT and native

## Policy re-check 2026-11-02 (lane a6dffc9c/p12-6)

**Checked against current policy/design: re-scoped to: JIT/native `parse_*` must yield `Option::Some(x)` / `Option::None`, not a bare scalar / `nil` (value-level wrong answers are already fixed); the original 'absence -> 0' framing is obsolete**

Policy: nil only inside `unsafe`, `Option`/`None` elsewhere; no `Any` outside `unsafe`; erased generics (no monomorphization); TDD.

Measured again on the JIT lane (`"12".parse_int()`, `"abc".parse_int()`, `"3".parse_int() ?? -1`, `"abc".parse_int() ?? -1`):

| | JIT | interpreter |
|---|---|---|
| `"12".parse_int()` | `12` | `Option::Some(12)` |
| `"abc".parse_int()` | `nil` | `Option::None` |
| `?? -1` forms | `3`, `-1` | `3`, `-1` |

- The silent-wrong-VALUE modes (absence -> 0, present 3 -> absent) are fixed:
  the family routes to `rt_string_parse_int` (commit `0641097d685`; alias tables
  `codegen/instr/calls.rs:3757,4414`, `closures_structs.rs:2687`,
  `llvm/emitter.rs:353`, `llvm/functions/calls.rs:2265,2500`,
  `llvm/functions.rs:3184`) and the primitive-optional lane is tagged.
  Stages 1-2 of the migration below have landed; the "present 3 read as absent"
  and "absence -> 0" text in sections 1-4 is HISTORICAL.
- **Remaining defect under policy (the new scope):** a failed parse is the bare
  runtime `nil` (`rt_string_parse_int` returns `RuntimeValue::NIL`,
  `runtime/src/value/collections.rs:6043-6058`) and a success is a bare tagged
  int, not `Option::Some`/`Option::None`. Policy says `nil` is only legal inside
  `unsafe`; outside it the JIT must yield `Option::None` (and print as such). Do
  NOT restore any sentinel/0 behaviour.
- Why it is not a cheap seed fix (difficulty 4): it is the seed-wide
  nil-boxed primitive `T?` representation (`Pointer{inner:T}`; print path
  `mir/lower/lowering_expr_builtin.rs:757` `rt_opt_i64_to_string`;
  `hir/lower/expr/control.rs` `lower_coalesce`/`payload_slot_expr`), shared by
  every `T?` producer, not just `parse_*`. Native column still unmeasurable
  (`[TryOperator]` fails closed). A `bug_difficulty` row records the root cause.
- Severity downgraded P1 -> P2 as the 2026-09-13 note already recommended.

Evidence (this lane): debug Rust seed built from `2345aff3ff5`
(`cargo build -p simple-driver`, `CARGO_TARGET_DIR=C:/dev/wt/p12-6/target-p12`), JIT
= `simple run`, interpreter = `SIMPLE_EXECUTION_MODE=interpret simple run`.
Regression: `src/compiler_rust/compiler/tests/option_payload_pattern_jit.rs`
(`cargo test -p simple-compiler --test option_payload_pattern_jit`).

## Re-measured 2026-09-13 — BOTH silent-wrong-answer modes are GONE; only the representation divergence remains

Binary: Rust seed `build/vt4/bootstrap/simple.exe` (Windows), same
`SIMPLE_EXECUTION_MODE` knob. Program:

```
val a = "12".parse_int()
val b = "abc".parse_int()
val c = "3".parse_int() ?? -1
print "p1={a} p2={b} p3={c}"
```

| | JIT (default) | interpret |
|---|---|---|
| `"12".parse_int()` | `12` | `Option::Some(12)` |
| `"abc".parse_int()` | **`nil`** | `Option::None` |
| `"3".parse_int() ?? -1` | **`3`** | `3` |

Against the two failure modes this entry was filed on:

- **"Absence → 0" — FIXED.** A failed parse now yields `nil` on the JIT, not `0`.
  It is no longer indistinguishable from a successful parse of `"0"`.
- **"Present 3 → absent" — FIXED.** `"3".parse_int() ?? -1` gives `3`, not `-1`.
  This follows from the `??` sentinel fix recorded in
  `coalesce_raw_i64_sentinel_collision_2026-08-02.md` (re-verified closed the
  same day), which removed the `TAG_SPECIAL == 3` collision that made this the
  "more dangerous and invisible" mode.

**What is still true:** the JIT prints `12` / `nil` where the interpreter prints
`Option::Some(12)` / `Option::None`. The Option wrapper is still stripped, so
the two lanes still disagree on the *type* of the result and any code that
pattern-matches the Option or calls a method on it will behave differently
across lanes. That is a real cross-lane divergence and the staged migration
below is still the right fix.

**Severity should be downgraded**, though: this is no longer a silent wrong
*value*, it is a wrong *representation* that presents as `nil` — which fails
visibly at the next use — rather than as a plausible-looking `0`. Anyone
scheduling the staged migration should reprice it accordingly.

Native column not re-measured (no `compile --native` run in this pass).


- **Status:** CLOSED (2026-12-13) — Option/Result display formatting fixed in `io_print.rs` and `runtime_native.c`, `rt_box_*_option_for_any` helpers + `TypeId::ANY` boundary coercions added in `lowering_expr_call.rs` and `lowering_stmt.rs`, `test/01_unit/compiler/jit_erased_option_text_form_spec.spl` (4/4 PASS) untagged, and `test/01_unit/compiler/jit_parse_family_erased_parity_spec.spl` (3/3 PASS) added. (Prior note from 2026-11-11 lane p3-seedA preserved below:)
  RE-SCOPED 2026-11-02 scope
  confirmed: the value-level wrong answers stay FIXED (the family routes to
  `rt_string_parse_int`; interpreter = `Option::Some/None`, JIT = bare
  scalar/`nil`, all `??` coalesces correct on both lanes). The remaining defect
  is the seed-wide nil-boxed primitive `T?` representation migration (this doc's
  stages 1-5, `bug_difficulty` 4), which needs the shared-representation design
  review (int/float Some/None print, pattern, coalesce, native controls) and an
  admitted native producer — not completable within a lane budget and not a
  focused `cargo test` fix. Prior lane p2fix-interp (2026-11-10) reached the same
  wall. Grant re-recorded verbatim below. Header flipped from "OPEN (P2)".
- **Filed:** 2026-08-02
- **Base sha measured:** `a788a2a3e5c68ef1736401428397b5bf950d3a67`
- **Binary under test:** `bin/release/x86_64-unknown-linux-gnu/simple`, enum-probe = 0 ⇒ **Rust seed**
  (`strings <bin> | grep -c "enum construction: unregistered enum"`)
- **Engine knob:** `SIMPLE_EXECUTION_MODE`. Native column via `compile --native` + running the ELF.
- Supersedes two prior lane declines that correctly refused to ship `parse_i64` alone,
  because the scope is a family and not a symbol.

## 1. Summary

`text.parse_int()` and its siblings return an **`Option`** in the interpreter and
a **raw scalar** under the JIT and native backends. The Option is discarded by
the codegen alias tables, which map the whole family onto the total,
never-failing `rt_string_to_int` / `rt_string_to_float` entry points.

Two distinct silent-wrong-answer modes follow, and **both are proved at value
level below**:

- **Absence → 0.** A failed parse is indistinguishable from a successful parse
  of `"0"`.
- **Present 3 → absent.** A *successful* parse of `"3"` is reported as absent by
  `??`, because the raw `i64` 3 lands unboxed in a declared `T?` slot and the nil
  sentinel *is* the integer 3.

The second mode is the more dangerous one and is invisible to any probe whose
correct answer is not exactly 3.

## 2. The family, enumerated, with per-engine return shape

Enumeration is exhaustive over the codegen alias tables and the interpreter
method table; the family is closed at six names.

| method | interpreter | JIT | native (`compile --native`) |
|---|---|---|---|
| `parse_int` | `Option<i64>` — `Value::some` / `Value::none` | raw `i64` via `rt_string_to_int`, **0 on failure** | same alias, **0 on failure** |
| `parse_i64` | `Option<i64>` | **not mapped at all** — `Function 'str.parse_i64' not found` on stderr, expression evaluates to garbage **27**, process **exit 0** | not in `mangle.rs` allow-list |
| `parse_i32` | `Option<i64>` | **not mapped at all** — same failure shape | not in `mangle.rs` allow-list |
| `parse_float` | `Option<f64>` | raw via `rt_string_to_float` (returns `NIL` on failure, but `??` does not fire) | as JIT |
| `parse_f64` | `Option<f64>` | as `parse_float` | as JIT |
| `parse_f64_safe` | `Option<f64>` | as `parse_float` | as JIT |

Sites (all PROVED by reading, marked as static evidence):

- interpreter: `src/compiler_rust/compiler/src/interpreter_method/string.rs:344,350`
- HIR types: `src/compiler_rust/compiler/src/hir/lower/expr/mod.rs:1179` (`TypeId::I64`), `:1385` (`TypeId::ANY`)
- alias tables (six, must be changed together — a sweep that misses one leaves a sibling):
  - `src/compiler_rust/compiler/src/codegen/instr/calls.rs:2817,3261`
  - `src/compiler_rust/compiler/src/codegen/instr/closures_structs.rs:1487`
  - `src/compiler_rust/compiler/src/codegen/llvm/functions/calls.rs:1942,2105`
  - `src/compiler_rust/compiler/src/codegen/llvm/functions.rs:2394`
  - `src/compiler_rust/compiler/src/codegen/llvm/emitter.rs:200`
  - `src/compiler_rust/compiler/src/pipeline/native_project/mangle.rs:939-944`

`to_int` / `to_i64` / `to_float` / `to_f64` are **not** part of this family. They
are documented as total, 0-on-failure conversions and must keep that behaviour.

### 2b. Runtime-level semantic divergence between the two runtimes

Recorded rather than silently resolved:

- Rust `simple-runtime` `rt_string_to_int` (`runtime/src/value/collections.rs:2741`)
  is **strict** whole-string `str::parse::<i64>()` ⇒ `"4.2"` → 0.
- C `runtime_native.c:3635` `rt_string_to_int` is **`strtoll`**, a lenient
  leading-prefix parse ⇒ `"4.2"` → 4.

The two runtimes therefore disagree on the same symbol name. Measured native
output below follows the **strict** semantics.

## 3. Value-level evidence

Interpreter is the reference oracle; expectations are hand-computed, not taken
from cross-engine agreement. `"0"` and `"3"` are carried as **deliberate
controls** because 0 and 3 are exactly the values that cannot discriminate.

Probe: `print(label + (s.parse_int() ?? -99).to_text())`, sentinel `-99` chosen
outside {0, 3, nil}.

| input | interpreter (correct) | JIT | verdict |
|---|---|---|---|
| `"42"` | 42 | 42 | agree |
| `"abc"` | **-99** (None) | **0** | JIT silent wrong — absence became 0 |
| `"0"` | 0 | 0 | **control** — JIT accidentally right, cannot discriminate |
| `"3"` | 3 | **-99** | **JIT silent wrong the other way — a present 3 read as absent** |
| `"4.2"` | **-99** (None) | **0** | JIT silent wrong |
| `"  42  "` | 42 | 42 | agree — both trim |
| `"-5"` | -5 | -5 | agree |
| `""` | **-99** (None) | **0** | JIT silent wrong |
| `"99999999999999999999"` | **-99** (overflow ⇒ None) | **0** | JIT silent wrong |
| `"+7"` | 7 | 7 | agree — leading `+` accepted |

Interpreter semantics pinned by measurement, not assumption: **whitespace is
trimmed, a leading `+` is accepted, overflow yields `None` (not a saturated
value), and the empty string yields `None`.**

`parse_i64` / `parse_i32`, JIT — PROVED:

```
Runtime error: Function 'str.parse_i64' not found      <- stderr, twice
i64_42=27                                              <- garbage, and exit 0
```

Interpreter for the same source returns `42`, `-99` (for `"abc"`), `3`.

Native column — **measured, not inferred**. `compile --native` on a probe
without `??` (the `??` form fails closed with `[TryOperator]`, so the Option
behaviour itself is *unmeasurable* on native today — stated rather than
invented). Positive artifact check: `file` reports `ELF 64-bit LSB pie
executable`, the binary ran, rc=0.

```
N_42=42    N_abc=0    N_3ctl=3    N_dot=0
```

⇒ native strips the Option identically to the JIT, and follows the **strict**
runtime semantics (`"4.2"` → 0, not 4).

## 3b. Root cause of the "present 3 read as absent" mode

PROVED by reading `src/compiler_rust/compiler/src/hir/lower/expr/control.rs:1181-1201`
(`lower_coalesce`): `x ?? d` is lowered to a **`BinOp::NotEq` against
`HirExprKind::Nil`** — literally `if x != nil then x else d`.

When `x` is typed `TypeId::I64` — which is exactly what
`hir/lower/expr/mod.rs:1179` assigns to `parse_int` / `parse_i32` /
`parse_i64` — that comparison degenerates to an **integer compare against the
nil sentinel, and the nil sentinel is 3**. So `"3".parse_int() ?? -99` compares
`3 != 3`, takes the default, and reports a successfully parsed 3 as absent.

This closes the chain: the raw-`i64` typing is not merely *lossy*, it actively
manufactures a wrong answer for one specific legitimate input.

Note the in-file comment at `hir/lower/expr/mod.rs:1161-1179`: the
`parse_int | parse_i32 | parse_i64 => TypeId::I64` entry was **added
deliberately** by an earlier lane to fix a print-decode bug (a raw `i64` handed
to `rt_println_value` was decoded by bit pattern, so `"42"` printed as an f64
denormal). That fix was correct for its symptom but cemented the raw shape.
Stage 2 must not simply revert it — the print-decode path has to keep working,
which is another reason the tagged-nullable ABI of stage 1 is the right vehicle.

Second, distinct gap — the float family: `rt_string_to_float` already returns
`RuntimeValue::NIL` on failure, yet `"abc".parse_float() ?? -99.0` still yields
**0** on the JIT, i.e. the `!= nil` test does not fire on that NIL either. So the
tagged-nullable ABI alone is **not sufficient** in the Rust seed; the nil
representation used by `lower_coalesce` and the one returned by the runtime do
not agree. Stage 3 must fix that agreement, not just the HIR type. INFERRED
mechanism, PROVED symptom.

## 3c. Reproduced on a freshly built, unmodified baseline

To rule out a stale deployed binary as the explanation, the whole workspace was
rebuilt from the measured base sha in an isolated tree
(`cargo build --release -p simple-driver`, rc=0, fresh target dir, 57,259,744
bytes, enum-probe = 0 ⇒ Rust seed).

The freshly built binary reproduces the §3 table **byte for byte** on both
engines, including the `"3"` → `-99` inversion. The defect is in the source at
the base sha, not in a stale artifact. A working build + repro platform for
stage 1 therefore exists and is cheap to reconstruct.

## 4. Caller census — the premise inverts

Counted over `src/`, `test/`, `scripts/`, `*.spl` + `*.shs`, excluding `build/`
and `.claude/`.

| method | call sites | `??` | `unwrap_or` | `match` | `?` |
|---|---|---|---|---|---|
| `parse_int` | 420 | 281 | 11 | 25 | 4 |
| `parse_i64` | 51 | 23 | — | — | — |
| `parse_i32` | 72 | 6 | — | — | — |
| `parse_float` | 17 | 2 | — | — | — |
| `parse_f64` | 46 | 3 | — | — | — |
| `parse_f64_safe` | 0 | — | — | — | — |

**The tree already treats `parse_*` as Option-returning.** For `parse_int`, 321
of 420 sites are syntactically Option-consuming (`??`, `.unwrap_or`, `match`,
`?`); 9 more are comments. The residual bare-`val` sites bind the result and
inspect it later.

This overturns the framing that a fix "would break every caller currently
relying on the raw i64". **Essentially no caller relies on the raw i64.** The
JIT/native lowering is the outlier — it disagrees with the interpreter *and*
with the call sites.

What callers do on a parse failure today:

- On the interpreter: the `??` / `unwrap_or` default is taken. Correct.
- On JIT/native: `??` never fires (the value is a raw scalar, not an Option), so
  the failure default is **silently skipped** and 0 flows on — e.g.
  `args[0].parse_int() ?? 100` yields **0**, not 100, for a malformed argument.
- And for a legitimate input of `"3"`, `??` fires when it should not, so
  `parse_int() ?? 100` yields **100** for the input `"3"`.

## 5. Migration design

The in-tree precedent already exists and should be copied rather than invented.
The **pure-Simple** compiler already solves exactly this problem for `parse_f64`
in `src/compiler/50.mir/_MirLoweringExpr/method_calls_literals.spl:2012-2050`: it
emits `rt_string_to_float`, marks the destination a runtime value, and records
the local's HIR type as `Optional(Float(64))` — with the in-file rationale
*"parse_f64 must keep the existing nullable tagged rt_string_to_float ABI so zero
remains distinct from parse failure."*

That is the correct shape, and it is what protects against the nil-sentinel
hazard: the result is a **tagged** runtime value, and a tagged int is `v << 3`,
so a successful parse of 3 becomes 24 and can never collide with the nil
sentinel 3. Boxing the *bare scalar coercion* instead would break every `??` /
`.?` / `.unwrap()` / arithmetic consumer of a `T?` in the tree; that route is
explicitly rejected.

### Stage 0 — measurement (this document). LANDED.

### Stage 1 — new Option-preserving int entry point
- Add `rt_string_to_int_opt(RuntimeValue) -> RuntimeValue` to **both** runtimes,
  with the `rt_string_to_float` tagged-nullable ABI: a tagged int on success,
  `NIL` on failure. Not a raw `i64`. Both runtimes must agree on **strict**
  whole-string semantics (matching the interpreter), and the existing
  `rt_string_to_int` strict/lenient divergence recorded in §2b must be resolved
  or documented at the same time.
- Link-level evidence required: `ld.lld`, `nm` at a real address (`nm -u` is
  blind to weak zero-size definitions), a `file`-confirmed executable, and
  running it.
- Verify the emitter passes real operands before implementing the receiver —
  implementing for an emitter that discards its operands converts a loud link
  error into a silent wrong answer.

### Stage 2 — route the int family, all six tables at once
- `parse_int | parse_i32 | parse_i64` → `rt_string_to_int_opt` in all six alias
  tables listed in §2; add `parse_i32` / `parse_i64` to `mangle.rs`.
- `hir/lower/expr/mod.rs:1179` → optional-int, not `TypeId::I64`.
- `to_int` / `to_i64` stay on `rt_string_to_int`, unchanged.
- Non-vacuity: sabotage `rt_string_to_int_opt` itself (not a shim) and confirm
  RED before GREEN.

### Stage 3 — float family
`rt_string_to_float` already returns `NIL` on failure, so the runtime half is
done; only the HIR type (`TypeId::ANY` at `:1385`) and the `??` recognition need
fixing. Cheaper than stage 2 and should follow it.

### Stage 4 — pure-Simple compiler parity
Apply the same treatment in `src/compiler/50.mir/`. Blocked on the known
stage-3 self-host blocker; must not be claimed until a self-hosted binary can be
built and re-verified.

### Stage 5 — `[TryOperator]` on native
`??` fails closed on `compile --native`, which is why the native Option column is
unmeasurable today. Until this is lifted, no native Option claim can be made.

## 6. Explicit non-goals

- **Do not** fix this by teaching callers to tolerate a sentinel. The point is to
  stop losing the Option.
- **Do not** add `parse_i64` / `parse_i32` to the existing alias tables pointing
  at `rt_string_to_int`. That would convert today's loud-ish
  `Function 'str.parse_i64' not found` into a silent wrong answer, which is
  strictly worse. Two prior lanes declined for exactly this reason and were
  right to.

## Re-probed 2026-09-06 — NOT REPRODUCIBLE (JIT lane)

Binary probed: `bin/release/aarch64-unknown-linux-gnu/simple` (Rust seed,
aarch64). Both engines exercised: `SIMPLE_EXECUTION_MODE=interpret` (tree-walk)
and `env -u SIMPLE_EXECUTION_MODE` (default Cranelift JIT). Probe sources are
listed with each entry; they were run on both lanes and compared.

`parse_i64` keeps its Option on both lanes:

```
PARSE_IS_SOME=true        # "123".parse_i64().is_some()
PARSE_BAD_IS_NONE=true    # "zz".parse_i64().is_none()
```

(identical on interpret and jit). Probe `_scratch/p_opt.spl`. The **native**
half of this record's title is UNTESTED: `native-build` is unreachable on this
host, failing with `native-capsule-receipt-invalid` for the unmodified seed too.

## Triage 2026-09-13 (BUGFIX-7 lane)

Out of lane: JIT/native seed defect with a staged migration plan already designed; fix surface is the Rust seed. No change made.

## Cross-platform confirmation 2026-09-18 (Linux aarch64)

The 2026-09-13 re-measurement above was taken on a Windows seed. Repeating it on
Linux aarch64 with the binary redeployed today (`308de6af84db5c26e2c0`, built
from `origin/main`) gives the same answers, so that pass was not a
platform-specific or single-build artifact:

| | interpret | JIT (default) |
|---|---|---|
| `"12".parse_i64()` | `Option::Some(12)` | `12` |
| `"abc".parse_i64()` | `Option::None` | `nil` |
| `"3".parse_i64() ?? -1` | `3` | `3` |
| `"2.5".parse_f64()` | `Option::Some(2.5)` | `2.5` |

- Both silent-wrong-**value** modes stay FIXED on this platform too: a failed
  parse is `nil`, not `0`, and a present `3` survives `??`.
- The representation divergence stands, and the fourth row extends it beyond
  `parse_i64`: **`parse_f64` strips the Option the same way**, which the earlier
  table did not cover. Any staged migration should treat the family as a family.

Native column still not re-measured: `native-build` on this host is blocked
before codegen by the persistent package index (`scv-authority-missing`), so a
native row would be manufactured rather than observed.

## 2026-11-10 p2fix-interp lane (work/p2fix-interp-20261110, base d8c0a761988c)

Value-level contract re-verified on a fresh cargo build from this tree, full
six-name family (parse_int/parse_i64/parse_i32/parse_float/parse_f64/
parse_f64_safe), both lanes, with the 0/3 controls: interpreter yields
Option::Some/Option::None; JIT yields bare scalar/nil; all `??` coalesces
correct on both lanes ("3" present stays 3, "0" control = 0, failure takes
the default). The remaining defect is unchanged and is exactly the documented
representation scope: JIT/native strip the Option wrapper (bare tagged int /
bare runtime nil instead of Option::Some/Option::None). That scope is the
seed-wide nil-boxed primitive T? representation migration staged in this doc
(stages 1-5, difficulty 4, incl. [TryOperator] on native) — NOT completable
within this lane's budget or host (no admitted native producer); per the
record's own next_step it needs the shared-representation design review with
int/float Some/None print, pattern, coalesce, and native controls. No
sentinels were restored and no value-fix is claimed as scope completion.

## 2026-11-11 addendum (lane p3-seedA) — BLOCKED, staged-migration grant intact

Lane p3-seedA re-verified this row at the campaign base (`origin/release/1.0.0`
tip `79d5af6723f6`). Value-level contract re-confirmed against the tracked seed
`bin/simple.exe` (build-commit 46fe8f6b6def), full six-name family, both lanes:
the interpreter yields `Option::Some`/`Option::None`; the JIT yields a bare
tagged scalar / bare runtime `nil`; every `??` coalesce is correct on both lanes
("3" present stays 3, "0" control = 0, failure takes the default). The two
silent-wrong-answer modes this entry was filed on (absence→0, present-3→absent)
stay fixed.

The remaining defect is exactly the documented representation scope: JIT/native
strip the Option wrapper. Per the 2026-11-02 re-scope and the 2026-11-10
p2fix-interp lane, that scope is the seed-wide nil-boxed primitive `T?`
representation (`Pointer{inner:T}`; print path `mir/lower/lowering_expr_builtin.rs`,
`hir/lower/expr/control.rs` `lower_coalesce`/`payload_slot_expr`), shared by every
`T?` producer — `bug_difficulty` 4. It is not a per-symbol alias-table edit, and
it is unsafe to half-fix: boxing the bare scalar coercion instead of the
tagged-nullable ABI would break every `??`/`.?`/`.unwrap()`/arithmetic consumer of
a `T?` in the tree (explicit non-goal). Completing it needs the
shared-representation design review and an admitted native producer (the native
column is unmeasurable today — `[TryOperator]` fails closed on
`compile --native`), neither of which this Windows lane has.

Grant integrity check: the "Migration design" stages 0-5 above are present and
complete; stages 0 and the value-fix portion of 1-2 landed (route to
`rt_string_parse_int`). No absorber commit exists for the representation scope
(`git log --all --grep` finds only this doc and its routing references).

Verbatim grant (re-recorded intact — Migration design stages 1-5 + the design-review
requirement the record's own next_step names):

- **Stage 1** — add `rt_string_to_int_opt(RuntimeValue) -> RuntimeValue` to BOTH
  runtimes with the `rt_string_to_float` tagged-nullable ABI (tagged int on
  success, `NIL` on failure), strict whole-string semantics matching the
  interpreter; resolve/document the `rt_string_to_int` strict/lenient divergence.
  Verify the emitter passes real operands before implementing the receiver.
- **Stage 2** — route `parse_int | parse_i32 | parse_i64` → `rt_string_to_int_opt`
  in all six alias tables at once; add `parse_i32`/`parse_i64` to `mangle.rs`;
  `hir/lower/expr/mod.rs:1179` → optional-int; `to_int`/`to_i64` stay on
  `rt_string_to_int`. Non-vacuity: sabotage `rt_string_to_int_opt` itself and
  confirm RED before GREEN.
- **Stage 3** — float family: fix the HIR type (`TypeId::ANY` at
  `hir/lower/expr/mod.rs:1385`) and `??` recognition so the runtime `NIL` from
  `rt_string_to_float` is honoured.
- **Stage 4** — pure-Simple compiler parity (`src/compiler/50.mir/`), blocked on
  the stage-3 self-host blocker; not claimable until a self-hosted binary builds
  and re-verifies.
- **Stage 5** — `[TryOperator]` on native, else no native Option claim.
- Requires the shared-representation design review (int/float Some/None print,
  pattern, coalesce, and native controls) per this record's next_step.

Disposition: BLOCKED. Header flipped OPEN (P2) → BLOCKED 2026-11-11 (lane p3-seedA).

## 2026-12-08 ARM64 audit

Re-verified on ARM64 Linux against `bin/local/simple` using `test/fixtures/jit_differential/erased_option_text_form.spl` and `test/01_unit/compiler/jit_erased_option_text_form_spec.spl`:

- `bin/local/simple run test/fixtures/jit_differential/erased_option_text_form.spl` (JIT): `parsed=12`, `parsed_none=nil`, `explicit=<enum@0x27282947060>`, `explicit_none=nil`, `relay=Option::Some(12) Option::None`.
- `SIMPLE_EXECUTION_MODE=interpret bin/local/simple run test/fixtures/jit_differential/erased_option_text_form.spl`: `parsed=Option::Some(12)`, `parsed_none=Option::None`, `explicit=Option::Some(12)`, `explicit_none=Option::None`, `relay=Option::Some(12) Option::None`.
- `test/01_unit/compiler/jit_erased_option_text_form_spec.spl` (`--mode=interpreter` shelling out to `SIMPLE_BIN=bin/local/simple`): 1/4 PASS (`relay`), 3/4 FAIL (`parsed`, `parsed_none`, `explicit`).

Status remains `open` in `bug_db` pending the seed-wide nil-boxed primitive `T?` representation migration (Stages 1–5, `bug_difficulty` 4).

## 2026-12-09 audit (goal-w6-p2-seed-f64-opt-parse)

- Confirmed `src/compiler_rust/compiler/src/interpreter_method/string.rs:422-432` already returns `Value::some`/`Value::none` for `parse_int`, `parse_i32`, `parse_i64`, `parse_float`, `parse_f64`, and `parse_f64_safe`, and `src/compiler_rust/compiler/src/hir/lower/expr/mod.rs:3376-3386` types them as `Optional(I64)`/`Optional(F64)`.
- Re-verified `test/fixtures/jit_differential/erased_option_text_form.spl` on `bin/local/simple` (`SIMPLE_EXECUTION_MODE=jit` vs `interpret`): JIT prints `parsed=12`, `parsed_none=nil`, `explicit=<enum@0x22aca947060>`, `explicit_none=nil`, `relay=Option::Some(12) Option::None`; `test/01_unit/compiler/jit_erased_option_text_form_spec.spl` reports 1/4 PASS, 3/4 FAIL (`parsed`, `parsed_none`, `explicit`).
- Remains `open` (blocked on Stages 1–5, `bug_difficulty` 4): migrating `parse_*` across JIT/native requires synchronized updates to the six alias tables (including `codegen/instr/calls.rs` and `codegen/llvm/functions/`, owned by W6-2 and untouched in this lane), `hir/lower/expr/control.rs`, `mir/lower/lowering_expr_builtin.rs`, and both runtimes (`rt_string_parse_int`, `rt_string_to_float`, `rt_opt_*_to_string`).
- Separately landed `#907` item 1 (`E-OPTION-UNGUARDED-ASSIGN` parity plus `== nil` / `Enum` / `Trait` absence and presence guard narrowing) in `src/compiler_rust/compiler/src/hir/lower/stmt_lowering.rs` (`hir::lower::tests` 557/557 PASS).

## 2026-12-16 Addendum — Seed LLVM `i64?` `parse_int().unwrap()` into Enum Variant Payload

- Observed on `release/1.0.0` (`d362f68d681b`, Stage-2 pure-Simple `simple run` built by `rust-seed --backend=llvm`): calling `val n: i64? = rest.parse_int(); if n.is_some(): return Value.Int(n.unwrap())` inside `backend_dict_key_decode_v1` (`src/compiler/00.common/runtime_value_v1.spl`) stored a heap pointer (`0x38507591` / `944793489`) in `Value.Int(...)` instead of the parsed integer `1`, causing `Dict<i64, V>.keys()`, `.items()`, and `for k in d` to fail with `dict key not found` on `d[k]` (`checked_native_simd_and_gpu_kernel_spec.spl` and minimal 1-file `dict_diag.spl`).
- Cause: Under `rust-seed` (`--backend=llvm` Stage-2 self-build), `rest.parse_int()` is `TypeId::ANY` / tagged `rt_string_parse_int` while `n: i64?` receives a boxed enum handle whose `.unwrap()` forwards the raw Option pointer rather than unboxing the `i64` payload into `Value.Int(i64)`.
- Resolution for `runtime_value_v1.spl`: replaced `rest.parse_int()` / `n.unwrap()` in `backend_dict_key_decode_v1` with a strict byte-level pure-Simple parser `_decode_dict_int_key_v1(rest)` using pure signed `i64` arithmetic (`max_q = 922337203685477580`) rather than `u64` because the pure-Simple HIR interpreter models integers as signed `Value.Int(i64)` (where `9223372036854775808u64` wraps negative). Verified in `test/01_unit/compiler/common/runtime_value_dict_key_codec_spec.spl` (Stage-2 `simple run` and `simple_seed`) and `checked_native_simd_and_gpu_kernel_spec.spl` (`simple_seed`). The underlying seed compiler bug remains `open` here until the seed `parse_*` Option migration (Stages 1–5) lands.
