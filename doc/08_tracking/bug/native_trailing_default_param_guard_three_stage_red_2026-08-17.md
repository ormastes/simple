# `check-native-trailing-default-param.shs` red — three stacked causes, none of them the trailing-default lane

- **Filed:** 2026-08-17
- **Status:** OPEN, narrowed to Cause 2 — Causes 1 and 3 no longer reproduce on the deployed 2026-08-17 12:58 seed; the guard now reports its REAL error (native-build worker timeout) with a fail-closed ERROR verdict
- **Supersedes the diagnosis (not the rows) of:**
  - `native_trailing_default_param_guard_red_at_origin_tip_2026-08-15.md` ("environmental")
  - `native_trailing_default_param_guard_static_method_receiver_undefined_2026-08-17.md` ("undefined variable Widget")
  Neither error is reachable today; the build dies earlier, in a different place, for a
  different reason, and on a different binary each time. Those rows are left untouched.

## The guard is not testing what its verdict says

`--source test/fixtures` is not the whole story: `native-build` shells out to
`src/app/cli/native_build_worker.spl`, run through the **pure-Simple compiler
driver interpreted by the seed**. So the guard transitively compiles and executes
`src/compiler/**`, `src/app/**` and `src/lib/**`. Any defect anywhere in that
surface FAILs the guard with `native-build failed to compile the fixture`,
attributing a whole-compiler outage to a 60-line fixture. The fixture itself was
never reached in any run below.

## Cause 1 — seed interpreter cannot dispatch ANY method on a `class` (2 of 3 binaries)

Verdict text: ``error: semantic: method `compile` not found on type `object`
(receiver value: CompilerDriver(...))``. Reproduced down to **8 lines**, no repo
imports, no `impl` block required:

```simple
class T:
    n: i64
    me inline() -> i64:
        self.n

fn main() -> i64:
    val t = T(n: 10)
    print("inline={t.inline()}\n")
    0
```

| binary | built | `SIMPLE_EXECUTION_MODE=interpreter` | jit / default |
|---|---|---|---|
| `/mnt/data/cargo-brk/release/simple` | 11:59 | **`method inline not found on type object`** | `inline=10` |
| `/mnt/data/cargo-vhdl/release/simple` | 12:36 | **`method inline not found on type object`** | `inline=10` |
| `bin/release/x86_64-unknown-linux-gnu/simple` | 12:58 | `inline=10` | `inline=10` |

Notes that pin it down:
- `struct S` + `impl S` is **fine**; only `class` is affected. The receiver's type
  name degrades to `object`, which is why the whole class method table is missed.
- It is the **interpreter only**. `native_build_main.spl` forces
  `SIMPLE_EXECUTION_MODE=interpret` for the worker when unset, so every
  `native-build` lands on the broken engine. Setting `jit` does not help: the
  compiler tree is large enough that the JIT falls back to the interpreter
  (`[INFO] JIT compilation failed, falling back to interpreter`) and lands in the
  same place.
- The 12:58 deployed seed is *smaller* (59,537,240 B) than both lane seeds
  (59,601,704 / 59,602,688 B) — a different build config, not merely newer. Which
  side is origin/main tip is **unresolved** and must be settled before anyone
  claims this is fixed.

Blast radius is not the guard: **no `class` method call works under the seed
interpreter** on those two binaries. Anything measured with them is suspect.

## Cause 2 — the worker balloons to 29.4 GB RSS on the seed that gets past Cause 1

On `bin/simple` (12:58), Cause 1 does not fire and the worker instead runs away:

```
error: TIMEOUT: killed by kill_simple_monitor (rss=29451MB>=24000MB:
  .../simple run src/app/cli/native_build_worker.spl --source test/fixtures
  --entry-closure --entry test/fixtures/native_trailing_default_param/main.spl ...)
```

**Do not "fix" this with `KILL_SIMPLE_MEM_MB`.** The host has ~46 GB available and
runs ~15 concurrent lanes; raising the cap converts a contained guard failure into
a host OOM. 29 GB to compile a 60-line fixture is the defect.

## Cause 3 — the truncation path destroys the evidence (already filed, already in flight)

Every failing run ends with `error[E1002]: function \`TMPDIR\` not found`, which is
**not** a native-build error at all: it is `src/app/cli/native_build_main.spl`
failing to parse its own stderr-spill line, on the truncation path — i.e. the real
diagnostic is discarded precisely when it matters. Two nested double-quoted strings
inside one `{}` interpolation mis-lex (one is fine, two are not):

```simple
val a = "{id("HELLO") ?? "/tmp"}/x"   # -> error[E1002]: function `HELLO` not found
```

Already filed as `fstring_nested_quoted_literal_in_interpolation_misparsed_2026-08-17.md`
and `seed_fstring_nested_quote_interp_2026-07-17.md`, and a concurrent lane has an
**uncommitted fix in the working tree** hoisting `env_get("TMPDIR")` into
`spill_root`. Not touched here. This row records only that it masked Causes 1 and 2.

## What was NOT the cause

The relative-import `LBrace` parse error in
`src/compiler/70.backend/backend/vhdl_backend.spl:14,17,29` (`use .vhdl.x.{A}`)
is genuinely fixed upstream — but only in some binaries. It still fires on
`cargo-vhdl` (12:36) and not on `cargo-brk` (11:59), so a run on the wrong seed
misattributes the guard red to it. Same class of trap as Cause 1's table.

## Unblock condition

1. Settle which binary is origin/main tip and whether Cause 1 is a live regression
   or an artifact of two stale lane builds. Until then no `native-build` result
   from `/mnt/data/cargo-*/release/simple` is admissible.
2. Fix Cause 1 in `src/compiler_rust/compiler/src/interpreter*` (class receiver
   type resolving to `object`) and rebuild/redeploy the seed.
3. Profile Cause 2 — 29 GB for a 60-line fixture.
4. Land the in-flight Cause 3 fix so future failures report their real error.

Only then can the guard's actual subject (omitted trailing default parameters
across 6 call shapes) be evaluated at all.

## Do not

Weaken, narrow, or skip the guard. It is honestly red, and its `--selftest`
(8 fixtures) passes — the harness is sound; the tree under it is not.

## Re-measured 2026-08-17 (guard-shape lane)

`bin/simple` = the deployed Rust seed built 2026-08-17 12:58 (59,537,240 B).

Guard harness, verbatim last stdout line:

    sh scripts/check/check-native-trailing-default-param.shs --selftest
    PASS — 8 selftest case(s) checked, all verdicts as expected            (exit 0)

    sh scripts/check/check-native-trailing-default-param.shs
    ERROR — nothing was checked: native-build was killed by a signal (exit 255; log saved to /tmp/check-native-trailing-default-param.3996613.log)   (exit 2)

Three things that were previously true are no longer true, all verified in this
checkout:

1. **The silent exit-1 is gone.** The guard emits an ERROR verdict line and
   exit 2 when there is no compiler; `SIMPLE_BINARY` is injectable and selftest
   case 1 (`no-compiler ERROR 2`) covers exactly that. Nothing further is owed
   on the guard-shape half of `native_trailing_default_param_guard_red_at_origin_tip_2026-08-15.md`.
2. **The static-receiver lowering fix is in the tree** — the widened guard
   `static_receiver_name == ""` is present in
   `src/compiler/50.mir/_MirLoweringExpr/method_calls_literals.spl`, and the run
   above shows no `undefined variable Widget`.
3. **Cause 3 (the TMPDIR interpolation masking the real error) is fixed** —
   `src/app/cli/native_build_main.spl:235` now hoists `val spill_root =
   env_get("TMPDIR") ?? "/tmp"` out of the interpolation, and the failing run
   above reports its REAL error instead of `function \`TMPDIR\` not found`:

       error: native-build worker timed out after 7200s before producing a binary.

   Also **Cause 1 does not reproduce on this binary**: the 8-line class-method
   repro prints `inline=10` under `SIMPLE_EXECUTION_MODE=interpreter` (it was the
   two stale `/mnt/data/cargo-*` lane seeds that failed).

What is left is **Cause 2 only**: the native-build worker does not finish
compiling a 60-line fixture — 29.4 GB RSS in the earlier measurement, a 7200s
worker timeout in this one. That is a compiler/native-build defect, not a guard
defect, and it is untouched by this lane. The guard is honestly RED (ERROR,
exit 2, fail-closed) and must stay that way until the worker is fixed. Do not
raise `KILL_SIMPLE_MEM_MB`, do not narrow the guard.

## Re-run on rebuilt seed 2026-08-17 (seed md5 669150b61f2f20401a6a895ae54e9fee, 59550432 bytes, mtime 2026-08-17 20:10:45)

    sh scripts/check/check-native-trailing-default-param.shs --selftest
    PASS — 8 selftest case(s) checked, all verdicts as expected        (exit 0)
    sh scripts/check/check-native-trailing-default-param.shs
    ERROR — nothing was checked: native-build was killed by a signal (exit 143)   (exit 2)

Cause 2 is UNCHANGED on the rebuilt seed. The guard again never reached a
trailing-default verdict: native-build was still running when the 3000s harness
timeout terminated it. No evidence for or against Causes 1/3 from this run
(they are gated behind the same native-build step). Record stays OPEN on
Cause 2 only.

## Addendum 2026-11-11 (lane ne17) — Cause 2 re-confirmed LIVE; guard honestly RED

Fresh seed 46fe8f6b6def (Windows, worktree simple-p3-ne17-20261111):

- `--selftest`: `PASS — 8 selftest case(s) checked, all verdicts as expected`
  (harness sound; ~117s on this host).
- Real guard: uses `--entry-closure`, which this lane is not granted.
  Equivalent bounded probe: the SAME fixture and engine (default pure-Simple
  driver interpreted by the seed) WITHOUT `--entry-closure` was killed by
  `timeout -s KILL 240` with no binary produced (rc=137) — the worker still
  does not finish a small fixture on this host. Per lane rules the killed
  build was not retried. (The Rust engine, `SIMPLE_NATIVE_BUILD_RUST=1`, DOES
  complete small closures in seconds here — the blowup is specific to the
  interpreted pure-Simple driver path this guard exercises.)

Record stays OPEN on Cause 2 only. **Grant:** a Linux lane
(`kill_simple_monitor`, 3000s+ budget) to run the guard verbatim, or a
pure-Simple driver performance lane; do not raise `KILL_SIMPLE_MEM_MB`, do
not weaken the guard.

## 2026-11-13 triage (P3 misc-a lane, work/p3-misc-a-20261113)

**LIVE on Cause 2 (confirmed)** — ne17: harness selftest 8/8; the interpreted pure-Simple driver still cannot finish the small fixture in 240s on this host (Rust engine completes in seconds — the blowup is specific to the interpreted driver path). Grant: Linux lane with the 3000s+ budget or a driver-perf lane; do not weaken the guard.


## Addendum 2026-11-13 (lane work/live-p3-l3-20261113 (worktree lp3-wt, base f790f7f266e = origin/release/1.0.0 tip, seed binary build-commit 46fe8f6b6def))

Cause 2 stands at this base: the guard's real blocker is the interpreted
native-build worker's RSS blowup (the `native_build_interpreted_worker_rss_blowup`
/ `_fixed_2_4gb_floor` family), which is architectural and owned by the
bootstrap-redesign / seed-retention lanes. Causes 1 and 3 remain non-reproducing
per this record's own narrowing. Not attempted here.

## 2026-11-29 p3-wd — new evidence: the Rust engine rejects the fixture by design; Cause 2 remains blocked

Windows seed built from this branch (`C:/dev/lanes/p3-wb-target/release/simple.exe`, 68700672 B):

```
$ SIMPLE_NATIVE_BUILD_RUST=1 simple.exe native-build --source test/fixtures --entry-closure \
    --entry test/fixtures/native_trailing_default_param/main.spl -o build/tmp/ntdp.exe
FAILED ... hir: Unsupported feature: call to `cross` omits argument 4 whose default is not a
call-site constant; a cross-module/native call cannot evaluate it, pass the argument explicitly
(rc!=0, 2.3s)
```

So the fast Rust engine (`hir/lower/expr/calls.rs:845,889`) intentionally fail-closes on the
fixture's `computed: i64 = dep_seven()` cross-module call default (pinned by
`const_default_callsite_tests.rs` / `imported_default_metadata_tests.rs`). The guard's subject
(pure-Simple MIR padding) therefore cannot be exercised through the Rust engine, and the
interpreted pure-Simple driver is still the unbounded-RSS/timeout path (Cause 2, unchanged).
No in-seed fix: relaxing the Rust rejection would be a behaviour change contradicting its pinned
tests. Status stays OPEN, owner: pure-Simple driver performance lane.

## 2026-12-17 closeout1-l5-driver — Cause 2 gone on Stage 2; real subject found and fixed in source

- **Cause 2 no longer reproduces.** The Dec 15 Stage 2 bootstrap CLI
  (`bin/release/x86_64-unknown-linux-gnu/simple`, sha256 `12bc11db493ed6fb…`)
  native-builds the fixture closure in 2:15–4:05 at ~0.86 GB peak RSS
  (prior lane runs at `8701c1685f0`, 2026-12-16).
- **The fixture's `\n` was wrong, not the compiler.** `print` appends a
  newline on both the seed interpreter and native (`print("a\n")` emits
  `a\n\n` on the seed), so the fixture printed blank lines that the guard's
  exact `EXPECTED` never contained. The fixture prints now carry no `\n`.
- **The guard's actual subject was red.** With the trait call removed, the
  native binary prints the five other expected lines and exits 0. With it,
  MIR lowering fails:
  `native trait argument count mismatch: ...main::Greeter::greet`.
  `lower_native_trait_method` (`50.mir/_MirLowering/native_trait_calls.spl`)
  required one operand per slot parameter and never padded omitted trailing
  defaults, unlike the direct-call lane (`pad_trailing_default_args`).
- **Fix (source):** `NativeTraitMethodSlot` keeps each parameter's default
  when it is a symbol-free literal (`native_trait_default_is_literal`), and
  the trait-call lowering fills omitted slots from it. Non-literal or missing
  defaults still fail closed. Seed-run MIR specs:
  `test/01_unit/compiler/50.mir/native_trait_trailing_default_args_spec.spl`
  3/3, including the padded operand values (0/3 with the fix reverted), and
  `test/01_unit/compiler/50.mir/native_trait_trailing_default_guard_spec.spl` 3/3.
- **Still missing:** the guard's own lane. The guard forces `SIMPLE_REQUIRE_FRESH=1` and answers
  `ERROR — nothing was checked` on the deployed Stage 2, which predates the fix;
  a native binary from a Stage 2 rebuilt with this fix has not run.
  Cross-module provider traits (repository path) retain no defaults yet.

## 2026-12-18 Verification Check (`lane-7-win-verify`, `windows-x86_64`)

- **Verdict:** `verification_pending` (held) on `release/1.0.0` @ `41218f7ceb05cdf1a53cc475bae8cd2aa8f53686`.
- `sh scripts/check/check-native-trailing-default-param.shs --selftest`: `PASS — 8 selftest case(s) checked, all verdicts as expected` (`rc=0`).
- **Reason kept `verification_pending`:** Blocker `blk_1361_fresh_stage2_native_guard` (full `check-native-trailing-default-param.shs` under `SIMPLE_REQUIRE_FRESH=1` on a fresh tip-rebuilt Stage 2/3/4 pure-Simple CLI, TODO 1361) remains open.
