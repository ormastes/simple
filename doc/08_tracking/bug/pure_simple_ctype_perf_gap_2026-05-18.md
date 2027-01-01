## 2026-11-09 enforced comparison failure handling

The benchmark harness previously returned success after failed native
compilation even with `SIMPLE_CTYPE_BENCH_ENFORCE=1`: the interpreter-only branch
skipped all native/C floor checks. Both canonical and legacy entrypoints now
reject native compilation failure in enforcing mode and retain the original
warn-only behavior in non-enforcing mode.

The regression executes the actual harness with controlled fixture commands:
enforced native-build failure, optional native-build failure, successful native
comparison, enforced low-ratio rejection, and optional low-ratio warning. The
unmodified owner returned exit 0 for the first case, so the regression rejected
it. Fixture command output is orchestration evidence only; no native compiler
or throughput qualification is claimed. The broader performance and static-data
correctness bug remains open.

## Triaged 2026-09-13 — LEFT OPEN, not measurable on this host

Reviewed in the 2026-05-and-earlier tracking sweep. Kept open deliberately: the
body's own 2026-05-30 update already narrows this to backend work — static-data
/ global-array correctness plus loop and branch codegen quality — and records
that a static-data LUT probe compiled but produced **wrong native checksums**.
A wrong-result probe is a correctness signal, not just a perf one, and nothing
in this sweep contradicts it.

Checked 2026-09-13: the Cranelift codegen surface named in the entry is still
present (`src/compiler_rust/compiler/src/codegen/instr/calls.rs` carries the
ctype-specific handling), so the mitigation described has not been reverted.

Why no new measurement: the recorded table is native AOT throughput
(ops/ms over 128M calls) against `C -O2` on the same machine. Reproducing it
needs a native build lane plus a C reference compile; this host is Windows
x86_64 with a bootstrap running concurrently, and the recorded numbers are from
a different platform, so any figure taken here would not be comparable to the
0.07x-0.46x baseline it would have to be judged against. Declaring it
unmeasurable is the honest outcome rather than inferring a ratio.

Not closed as stale: the component (Cranelift AOT codegen quality for pure
Simple stdlib) is current, not removed, and the pattern generalises beyond
`ctype` — which is the entry's stated reason for tracking it.

---

# Perf Bug: Pure Simple ctype 0.07x–0.46x C (Cranelift, no inlining)

Status: Open / pure-Simple path exhausted — partially mitigated 2026-05-29;

**Date:** 2026-05-18
**Status:** Open / pure-Simple path exhausted — partially mitigated 2026-05-29;
benchmark harness repaired, ctype call nesting flattened, MIR inlining handles
non-tail calls, and Cranelift now has a ctype-specific inline lowering for
`ctype.is_*`/`to_*` static calls. Native still remains below the 0.50x C floor
for most predicates and conversions. The 2026-05-30 static-data LUT probe also
compiled but produced wrong native checksums, so the remaining work is backend
static-data/global-array correctness plus broader loop/branch codegen quality,
not a `ctype.spl` library fix.
**Severity:** Medium — ctype is not hot-path, but pattern applies to all pure Simple stdlib
**Component:** Cranelift AOT codegen / function inlining
**Related:** `native_cross_module_call_abi_broken_2026-05-18.md`

## Benchmark Results (same-file inlined, 128M calls per function)

| Function | C -O2 (ops/ms) | Simple native (ops/ms) | Ratio |
|----------|----------------|----------------------|-------|
| is_digit | 1,003,071 | 464,964 | 0.46x |
| is_upper | 941,314 | 328,729 | 0.35x |
| is_lower | 603,466 | 253,957 | 0.42x |
| is_alpha | 856,594 | 125,779 | 0.15x |
| is_alnum | 1,082,562 | 77,612 | 0.07x |
| is_xdigit | 549,007 | 153,279 | 0.28x |
| is_space | 1,335,294 | 195,241 | 0.15x |
| to_lower | 1,218,049 | 236,592 | 0.19x |
| to_upper | 1,427,472 | 227,271 | 0.16x |

**Interpreter mode:** ~52-168 ops/ms (5000-20000x slower than C — expected).

## Root Cause

Cranelift AOT does not inline function calls. gcc -O2 inlines all ctype
functions (they're `static inline` in the reference). Result:

- **Leaf functions** (single range check): 0.35–0.46x C — call overhead dominates
- **Composite functions** (call 2-3 leaf functions): 0.07–0.15x C — nested calls compound

## Required Optimization (AC-5 candidate)

**Intraprocedural function inlining in the Cranelift AOT pipeline.** Small
functions (< ~10 IR instructions, no loops) should be inlined at call sites.
This alone would likely bring all ctype functions to 0.8-1.0x C.

**Note:** The inlined benchmark represents the *upper bound* on real stdlib
performance — `use std.common.ctype` callers will hit the same or worse numbers
because cross-module calls add overhead even after the ABI bug is fixed.

## Cross-Module Bug

Additionally, cross-module function calls return wrong values in native mode
(see `native_cross_module_call_abi_broken_2026-05-18.md`). The benchmark above
uses same-file inlined functions as a workaround.

## Benchmark Files

- `test/05_perf/ctype/bench_ctype_ref.c` — C reference (gcc -O2)
- `test/05_perf/ctype/bench_ctype.spl` — Simple (cross-module, interpreter only)
- `test/05_perf/ctype/bench_ctype_inline.spl` — Simple (same-file, native-safe)

## 2026-05-27 Follow-up

The benchmark harness itself had drifted:

- `sh test/05_perf/ctype/run_ctype_benchmarks.shs` failed because the script uses
  Bash arrays and `pipefail`.
- `bash test/05_perf/ctype/run_ctype_benchmarks.shs` failed because `run_samples`
  referenced `tag` in the same `local` declaration that assigned it.
- The native build command used the obsolete `bin/simple build native` form.
- The C reference still ran 1,000,000 iterations while the Simple benchmark ran
  1,000, making checksum parity fail before any ratio could be trusted.

The harness now runs with Bash, uses `bin/simple native-build`, and the C
reference mirrors the Simple iteration count. `std.common.ctype` also no longer
routes hot aliases and composite predicates through nested ctype calls; it uses
direct range checks for `is_*`, `alpha`, `alnum`, `xdigit`, `to_lower`, and
`to_upper`.

Current one-sample evidence:

```text
benchmark        c_ops/ms   interp_ops/ms   native_ops/ms     interp/c     native/c
is_digit          1122807             159          258585        0.00x        0.23x
is_upper          1032258             157          261758        0.00x        0.25x
is_lower           748538             159          243346        0.00x        0.33x
is_alpha           836601             140          204800        0.00x        0.24x
is_alnum          1185185             131          151479        0.00x        0.13x
is_xdigit          579185             135          155151        0.00x        0.27x
is_space          1855072             130          157441        0.00x        0.08x
to_lower          1454545             154          258064        0.00x        0.18x
to_upper          1600000             156          267782        0.00x        0.17x
```

The bug remains open. The remaining root is still native call/codegen overhead
or missing inlining/specialization, not library-level nested predicate calls.

## 2026-05-27 MIR Inliner Follow-up

The Cranelift MIR inliner only handled calls that were the final instruction in
their block. That missed ctype calls used inside loop conditions and arithmetic
continuations. The inliner now moves the caller's remaining instructions into a
continuation block, so small callees can be inlined at non-tail call sites while
preserving the caller's control flow.

Focused verification:

```bash
rustfmt --check src/compiler_rust/compiler/src/codegen/mir_inline.rs
cargo test -p simple-compiler codegen::mir_inline --manifest-path src/compiler_rust/Cargo.toml
```

Benchmark evidence with `SIMPLE_CTYPE_BENCH_ENFORCE=1
SIMPLE_CTYPE_BENCH_SAMPLES=1 bash test/05_perf/ctype/run_ctype_benchmarks.shs`:

```text
benchmark        c_ops/ms   interp_ops/ms   native_ops/ms     interp/c     native/c
is_digit          1040650             183          344086        0.00x        0.33x
is_upper           992248             179          377581        0.00x        0.38x
is_lower           636815             182          351648        0.00x        0.55x
is_alpha           825806             162          327365        0.00x        0.40x
is_alnum          1084745             168          268907        0.00x        0.25x
is_xdigit          581818             205          266112        0.00x        0.46x
is_space          1662337             196          283813        0.00x        0.17x
to_lower          1376344             206          393846        0.00x        0.29x
to_upper          1454545             209          343163        0.00x        0.24x
```

The enforced benchmark still fails on eight of nine native ratios. The remaining
work is broader native code quality: branch/code shape, loop optimization, and
specialization beyond basic MIR call inlining.

## 2026-05-29 Root Cause Confirmation

### Measurement (SAMPLES=1, bench_ctype.spl cross-module + bench_ctype_inline.spl same-file)

Cross-module native (harness, 1000 iters, C also 1000 iters — note: noisy at this count):

```text
benchmark        c_ops/ms   interp_ops/ms   native_ops/ms     interp/c     native/c
is_digit          1280000             174          273504        0.00x        0.21x
is_upper          1185185             162          291571        0.00x        0.25x
is_lower           941176             148          251968        0.00x        0.27x
is_alpha           948148             155          217317        0.00x        0.23x
is_alnum           955223             155          188512        0.00x        0.20x
is_xdigit          680851             129          251968        0.00x        0.37x
is_space          1802816             122          243346        0.00x        0.13x
to_lower          1471264             143          401253        0.00x        0.27x
to_upper          1542168             161          357541        0.00x        0.23x
```

Same-file inlined (bench_ctype_inline.spl, 1M iters) vs stable C (100k iters):

```text
Function     | C stable (ops/ms) | Inline (ops/ms) | Inline/C | Cross(noisy)/C
is_digit     |          1775065  |          680022 |     0.38 |           0.15
is_upper     |          1468058  |          836327 |     0.57 |           0.20
is_lower     |          1244288  |          593912 |     0.48 |           0.20
is_alpha     |          1485263  |          327443 |     0.22 |           0.15
is_alnum     |          2218370  |          190951 |     0.09 |           0.08
is_xdigit    |          1080624  |          212872 |     0.20 |           0.23
is_space     |          3363994  |          229269 |     0.07 |           0.07
to_lower     |          2778983  |          571918 |     0.21 |           0.14
to_upper     |          3106042  |          494804 |     0.16 |           0.12
```

### Findings

**Inline vs cross-module gap (2x for leaf functions):** The MIR inliner runs
per source file (each `.spl` compiles to a separate `.o` in the native build
pipeline via `compile_entries_parallel`). The `inline_small_pure_functions`
call in `common_backend.rs` only sees one file's `MirModule` at a time.
Cross-module inlining is therefore architecturally impossible without whole-
program compilation or LTO. This is the primary source of the 2x gap between
inline and cross-module leaf function performance.

**Composite functions bad even same-file (is_space 0.07x, is_alnum 0.09x):**
These functions have 3–6 short-circuit branches. gcc -O2 compiles them to
tight sequential compares with early-exit optimization; Cranelift emits each
`or`-chain branch as a separate conditional branch. The codegen ceiling here
is Cranelift's branch-chain lowering, not the Simple source.

**ctype.spl library is already fully optimized:** All hot aliases and composite
predicates use direct range checks (no nested ctype calls). There is no further
pure-Simple library change that would close the gap.

### Remaining Work (Rust-side)

1. **Cross-module LTO / whole-program MIR inlining** — requires merging all
   MirModules before the inliner pass in `common_backend.rs`. Not a `.spl`
   change.
2. **Cranelift branch-chain optimization** — short-circuit `or` on integer
   comparisons should emit fewer branches. Could be addressed at the MIR level
   by transforming multi-way `or` into a min/max range check where semantics
   permit, or by an additional MIR peephole pass.
3. **Benchmark stability** — the harness at 1000 iters has microsecond noise
   that corrupts C reference readings for fast functions. Consider raising
   `ITERS` in both `bench_ctype.spl` and `bench_ctype_ref.c` to 100000 for
   reliable ratio measurements.

## 2026-05-29 Active Queue Recheck

Focused benchmark still passes checksum parity but remains below the native/C
floor for every predicate. This confirms the active queue item has no remaining
pure-Simple library fix: `std.common.ctype` already uses direct range checks and
the open performance gap is seed codegen/LTO work.

Verification:

```bash
SIMPLE_CTYPE_BENCH_SAMPLES=1 SIMPLE_CTYPE_BENCH_ENFORCE=0 bash test/05_perf/ctype/run_ctype_benchmarks.shs
```

Fresh native/C ratios:

```text
is_digit 0.20x
is_upper 0.24x
is_lower 0.34x
is_alpha 0.26x
is_alnum 0.13x
is_xdigit 0.26x
is_space 0.12x
to_lower 0.14x
to_upper 0.14x
```

Decision for the active repair queue: keep this bug open as Rust seed
codegen/LTO work; do not churn the pure Simple ctype library further without a
new source-level hypothesis.

## 2026-05-29 Lookup-Table Approach — Pure-Simple Dead End

**Hypothesis tested:** Replace branch-chains with a 256-entry flag table
(`CTYPE_FLAG_TABLE[ch] & FLAG`) to reduce Cranelift branch overhead. Each ctype
predicate becomes a single array load + bitwise AND instead of 3–6 conditional
branches.

**Benchmark:** `test/05_perf/ctype/bench_ctype_lut.spl` — same structure as
`bench_ctype_inline.spl`, table built as local var before timed loop (module-level
`val` arrays return nil in the interpreter). Correctness verified: checksums
match `bench_ctype_inline.spl` for all nine functions.

**Discovery — same-file module-level `val` array nil bug:** `val TABLE = [...]`
at module scope in a single-file program returns nil for all elements in the
interpreter (segfault on arithmetic with nil). Both direct index (`TABLE[i]`)
and copy-to-local (`var t = TABLE; t[i]`) return nil in the same-file case.
Cross-module `val` arrays (imported via `use`) work correctly — this is why
bcrypt's `var s0 = BLOWFISH_S0_INIT` works (types.spl is a separate module).
The benchmark works around this by building the table with a `build_flag_table()`
function that returns a fresh local `[i64]` — the return copy is the table.
This is a separate interpreter bug worth tracking independently.

**Benchmark design limitation — results not directly shippable:** The benchmark
amortizes the `build_flag_table()` call across 128M lookups. In a real library
call (`is_space(ch)` called once per char), there is no amortization — each call
would need its own 256-element value-type copy, which is prohibitively expensive.
A shippable form would also require the `ch < 0 or ch >= 256` guard, putting a
branch back before every lookup and eliminating the composite advantage.
Therefore the LUT/Inline ratios below **measure the lookup kernel only** and
do not represent achievable library performance.

**Results (1M iters × 128 range, Cranelift native, single sample):**
C reference ran at 1k iters (different env-var name in C source); C ops/ms
numbers are noisy for fast functions — treat LUT/C ratios as approximate (±30%).

| Function   | C (ops/ms) | Inline (ops/ms) | LUT (ops/ms) | Inline/C | LUT/C  | LUT/Inline |
|------------|-----------|-----------------|--------------|----------|--------|------------|
| is_digit   | 1,855,072 |         765,399 |      416,120 |    0.41x | ≈0.22x |      0.54x |
| is_upper   | 1,580,246 |         960,405 |      404,456 |    0.61x | ≈0.26x |      0.42x |
| is_lower   | 1,280,000 |         670,571 |      381,107 |    0.52x | ≈0.30x |      0.57x |
| is_alpha   | 1,488,372 |         391,999 |      405,548 |    0.26x | ≈0.27x |      1.03x |
| is_alnum   | 2,206,896 |         260,580 |      338,022 |    0.12x | ≈0.15x |      1.30x |
| is_xdigit  | 1,066,666 |         261,199 |      397,856 |    0.24x | ≈0.37x |      1.52x |
| is_space   | 3,368,421 |         292,292 |      367,515 |    0.09x | ≈0.11x |      1.26x |
| to_lower   | 2,844,444 |         739,444 |      511,488 |    0.26x | ≈0.18x |      0.69x |
| to_upper   | 3,121,951 |         767,091 |      449,113 |    0.25x | ≈0.14x |      0.59x |

**Findings:**

- **Composite lookup kernel faster (is_alpha, is_alnum, is_xdigit, is_space):**
  The LUT kernel (array load + bitwise AND, no guard) is 1.03–1.52x faster than
  the inline branch-chain kernel. +25% for is_alnum, +52% for is_xdigit, +26%
  for is_space. This confirms Cranelift branch-chain lowering is the bottleneck
  for composite predicates — but only in the amortized kernel form.

- **Leaf functions regress (is_digit, is_upper, is_lower):** LUT 0.42–0.57x of
  inline. Array load + bitmasking costs more than two direct integer compares.
  The lookup overhead exceeds the branch savings for simple range checks.

- **to_lower / to_upper regress:** LUT 0.59–0.69x of inline. Array lookup plus
  one-time setup overhead exceeds simple conditional add/subtract.

- **Does not close the gap to C:** Even the best LUT result (is_xdigit ≈0.37x)
  falls far short of 0.5x C. C -O2 benefits from LTO, loop unrolling, and
  SIMD vectorization that no pure-Simple source change can replicate.

- **Not deployable as a library fix:** The benchmark's amortized setup and
  missing non-ASCII guard mean the measured gains do not translate to real
  `ctype.spl` function bodies. A shippable LUT would add per-call cost that
  erases the composite advantage.

- **Scope of fix:** The LUT experiment confirms that the pure-Simple source
  ceiling for problem #2 (composite branch-chain codegen) is ~1.5x over the
  current ctype.spl — still leaving is_space at 0.11x C. Problem #1
  (cross-module call overhead) is untouched. There is no pure-Simple path to
  the 0.5x C floor.

**Conclusion:** The lookup-table approach is a confirmed pure-Simple dead end.
The composite kernel improvement (22–52% over inline branch-chain in the
benchmark harness) is real but not shippable and does not close the gap to C.
`ctype.spl` is unchanged. The root cause remains Cranelift codegen quality and
absent cross-module inlining. No further pure-Simple source change is worth
pursuing here.

## 2026-05-29 Worker A Recheck

Scoped repair pass owned only ctype-related files/tests/docs and did not touch
Rust seed code.

Focused check:

```bash
SIMPLE_LIB=src bin/simple check src/lib/common/ctype.spl test/05_perf/ctype/bench_ctype.spl test/05_perf/ctype/bench_ctype_inline.spl test/05_perf/ctype/bench_ctype_lut.spl
```

Result: pass for all four files.

Warn-only cross-module benchmark:

```bash
SIMPLE_CTYPE_BENCH_SAMPLES=1 SIMPLE_CTYPE_BENCH_ENFORCE=0 bash test/05_perf/ctype/run_ctype_benchmarks.shs
```

Result: checksum parity passed, native ratios remained below the 0.50x floor
for every benchmark: `is_digit 0.26x`, `is_upper 0.28x`, `is_lower 0.37x`,
`is_alpha 0.28x`, `is_alnum 0.14x`, `is_xdigit 0.31x`, `is_space 0.10x`,
`to_lower 0.16x`, `to_upper 0.18x`.

Same-file and LUT recheck against a 1M-iteration C reference:

```bash
bin/simple native-build --entry test/05_perf/ctype/bench_ctype_inline.spl --entry-closure --backend cranelift --runtime-bundle core-c-bootstrap -o build/perf/ctype/bench_ctype_inline
build/perf/ctype/bench_ctype_inline > build/perf/ctype/simple_inline.out
bin/simple native-build --entry test/05_perf/ctype/bench_ctype_lut.spl --entry-closure --backend cranelift --runtime-bundle core-c-bootstrap -o build/perf/ctype/bench_ctype_lut
build/perf/ctype/bench_ctype_lut > build/perf/ctype/simple_lut.out
gcc -O2 -DITERS=1000000 -o build/perf/ctype/bench_ctype_ref_1m test/05_perf/ctype/bench_ctype_ref.c
build/perf/ctype/bench_ctype_ref_1m > build/perf/ctype/c_1m.out
```

Observed ratios:

| Function | Inline/C | LUT/C | LUT/Inline |
|----------|----------|-------|------------|
| is_digit | 0.47x | 0.23x | 0.48x |
| is_upper | 0.57x | 0.23x | 0.40x |
| is_lower | 0.51x | 0.32x | 0.62x |
| is_alpha | 0.28x | 0.30x | 1.09x |
| is_alnum | 0.17x | 0.22x | 1.30x |
| is_xdigit | 0.27x | 0.38x | 1.41x |
| is_space | 0.09x | 0.11x | 1.24x |
| to_lower | 0.28x | 0.18x | 0.66x |
| to_upper | 0.26x | 0.15x | 0.56x |

This confirms the earlier conclusion: the LUT kernel helps only composite
same-file kernels and still does not meet the 0.50x floor; it also regresses
leaf predicates and conversions. Because `std.common.ctype` already uses direct
range checks and a shippable table-based implementation would require per-call
setup/copy or a runtime/static-data fix plus bounds guards, no pure-Simple
library patch is justified. Remaining work is Rust-side/native-backend work,
outside this Worker A scope.

## 2026-05-29 Cranelift ctype Inline-Lowering Pass

Implemented a bounded Rust backend mitigation:

- `src/compiler_rust/compiler/src/codegen/instr/calls.rs` now lowers ctype
  predicate/conversion calls to direct Cranelift integer comparisons/selects.
- `src/compiler_rust/compiler/src/codegen/instr/closures_structs.rs` routes
  imported `ctype.is_*`/`ctype.to_*` static method calls through that inliner.
- `test/05_perf/ctype/run_ctype_benchmarks.shs` gained
  `SIMPLE_CTYPE_BENCH_CLEAN=1` so enforced perf runs can avoid stale native
  object reuse.

Verification:

```bash
cargo check -p simple-compiler --manifest-path src/compiler_rust/Cargo.toml
SIMPLE_LIB=src bin/simple check test/05_perf/ctype/bench_ctype.spl src/lib/common/ctype.spl
git diff --check
SIMPLE_CTYPE_BENCH_ENFORCE=1 SIMPLE_CTYPE_BENCH_CLEAN=1 SIMPLE_BIN=src/compiler_rust/target/debug/simple SIMPLE_LIB=src bash test/05_perf/ctype/run_ctype_benchmarks.shs
```

The enforced benchmark still fails the 0.50x floor, but the regression is
substantially narrowed compared to the prior cross-module run:

```text
is_digit 0.47x
is_upper 0.49x
is_lower 0.63x
is_alpha 0.48x
is_alnum 0.30x
is_xdigit 0.58x
is_space 0.19x
to_lower 0.39x
to_upper 0.41x
```

Disassembly confirms hot `ctype.is_digit` calls no longer call
`common__ctype__is_digit`; they lower to inline compare instructions. The
remaining misses are now branch/loop codegen quality against gcc `-O2`
(`is_alnum`, `is_space`, conversions), not cross-module call overhead alone.

## 2026-05-30 Pure-Simple Scope Recheck

Scoped pass owned only pure Simple ctype/perf files, focused benchmark docs,
`.spipe/pure_simple_ctype_perf_gap/**`, and this tracker. No Rust changes were
made.

`src/lib/common/ctype.spl` is still in the direct range-check form for all hot
predicates and conversions. The previous lookup-table experiment remains a
non-shippable benchmark-only kernel: it requires amortized table construction,
adds bounds guards for real library semantics, regresses leaf predicates and
conversions, and does not close the gap to the 0.50x C floor.

Focused check:

```bash
SIMPLE_LIB=src bin/simple check src/lib/common/ctype.spl test/05_perf/ctype/bench_ctype.spl test/05_perf/ctype/bench_ctype_inline.spl test/05_perf/ctype/bench_ctype_lut.spl
```

Result: pass for all four files.

Warn-only benchmark:

```bash
SIMPLE_CTYPE_BENCH_SAMPLES=1 SIMPLE_CTYPE_BENCH_ENFORCE=0 SIMPLE_CTYPE_BENCH_CLEAN=1 SIMPLE_LIB=src bash test/05_perf/ctype/run_ctype_benchmarks.shs
```

Result: checksum parity passed, native compilation succeeded, and native/C
ratios remained below the 0.50x floor for eight of nine entries:
`is_digit 0.39x`, `is_upper 0.40x`, `is_lower 0.53x`, `is_alpha 0.43x`,
`is_alnum 0.25x`, `is_xdigit 0.50x` (warned as below exact floor),
`is_space 0.15x`, `to_lower 0.41x`, `to_upper 0.25x`.

Conclusion for pure-Simple scope: no concrete shippable library mitigation is
available without changing backend/static-data/value-copy behavior. The bug
should remain open for native backend/codegen work; further `ctype.spl` churn is
not justified by the current evidence.

## 2026-05-30 Native Static-Data LUT Probe

Scoped pass worked in `/tmp/simple-ctype-perf` and owned only ctype/perf
benchmark evidence, `.spipe/pure_simple_ctype_perf_gap/**`, and this tracker.
No push was performed.

Hypothesis tested: move the 256-entry LUT into a separate module-level `val`
array so a guarded lookup-table ctype implementation can avoid the per-call
table construction/copy blocker from `bench_ctype_lut.spl`.

Added benchmark evidence:

- `test/05_perf/ctype/ctype_lut_tables.spl` — benchmark-local module-level
  `CTYPE_FLAG_TABLE`.
- `test/05_perf/ctype/bench_ctype_static_lut.spl` — guarded cross-module static
  LUT probe for composite predicates only. It exits nonzero when checksum
  validation fails, so the native static-data correctness blocker is visible to
  automation.

Focused checks:

```bash
SIMPLE_LIB=/tmp/simple-ctype-perf/src /home/ormastes/dev/pub/simple/src/compiler_rust/target/debug/simple check test/05_perf/ctype/ctype_lut_tables.spl test/05_perf/ctype/bench_ctype_static_lut.spl
SIMPLE_LIB=/tmp/simple-ctype-perf/src /home/ormastes/dev/pub/simple/src/compiler_rust/target/debug/simple check src/lib/common/ctype.spl test/05_perf/ctype/bench_ctype.spl test/05_perf/ctype/bench_ctype_inline.spl test/05_perf/ctype/bench_ctype_lut.spl
SIMPLE_LIB=/tmp/simple-ctype-perf/src /home/ormastes/dev/pub/simple/src/compiler_rust/target/debug/simple native-build --entry test/05_perf/ctype/bench_ctype_static_lut.spl --source src/lib --source test/05_perf/ctype --entry-closure --backend cranelift --runtime-bundle core-c-bootstrap -o build/perf/ctype/bench_ctype_static_lut
build/perf/ctype/bench_ctype_static_lut
SIMPLE_CTYPE_BENCH_SAMPLES=1 SIMPLE_CTYPE_BENCH_ENFORCE=0 SIMPLE_CTYPE_BENCH_CLEAN=1 SIMPLE_BIN=/home/ormastes/dev/pub/simple/src/compiler_rust/target/debug/simple SIMPLE_LIB=/tmp/simple-ctype-perf/src bash test/05_perf/ctype/run_ctype_benchmarks.shs
git diff --check
```

Results:

- Static LUT check passed and native build succeeded.
- Native static LUT execution produced invalid checksums:
  `is_alpha expected=52000000 actual=128000000`,
  `is_alnum expected=62000000 actual=128000000`,
  `is_xdigit expected=22000000 actual=128000000`,
  `is_space expected=6000000 actual=0`; after the benchmark cleanup, this run
  returns `exit_code=1`.
- Current cross-module benchmark still misses the 0.50x native/C floor on eight
  entries: `is_digit 0.37x`, `is_upper 0.54x`, `is_lower 0.36x`,
  `is_alpha 0.25x`, `is_alnum 0.20x`, `is_xdigit 0.45x`,
  `is_space 0.16x`, `to_lower 0.21x`, `to_upper 0.25x`.
- `git diff --check` passed.

Conclusion: the static-data route is blocked by native correctness for
cross-module module-level array lookup before it can be considered as a ctype
performance fix. Do not apply the LUT to `src/lib/common/ctype.spl`; the next
action belongs in backend/global-array correctness and branch/loop codegen.

## 2026-11-10 static-data checksum re-verification attempt (work/p2fix-librt-20261110, BLOCKED-environment)

Attempted to re-verify the native static-data LUT checksum defect on the
Windows x86_64 host with the Rust seed (worktree bin/simple.exe,
v1.0.0-rc.1):

- Interpreter control: a minimal two-module probe (module-level `val T: [i64]`,
  `val U: [i64]` in one module, indexed reads from another) prints correct
  values (T[2]=30, T[0]=10, U[7]=800, U[3]=400) under `--mode=interpreter`.
- Native reproduction did not complete: `native-build` of the full-closure
  bench_ctype_static_lut was killed at the 900s budget; a minimal 2-module
  probe native-build stalled >15 minutes at the same pre-compile
  db-workarounds scan point and was also killed. No native binary was
  produced by either attempt.
- Consequence: the 2026-05-30 wrong-checksum observation remains the latest
  direct evidence (pattern: lut_flag returning a uniform value per character
  with bits 1-2-3 set and bit 4 clear for every index, consistent with the
  array handle/tag being observed instead of elements). A Rust-codegen repair
  could not be authored-to-verified: it would additionally require a cold
  cargo rebuild of the seed compiler (no cached compiler_rust/target exists in
  either tree), which exceeds the session budget.
- No source change made: applying a LUT to src/lib/common/ctype.spl remains
  explicitly forbidden by this tracker; the throughput comparison stays open
  (out of scope for the attempting lane).

## 2026-11-30 p3-w3 lane — pure-Simple range-check rewrite measured, no gain (still OPEN)

Windows x86_64, seed `C:/dev/keep/seeds/simple-local-20261127l.exe`,
`SIMPLE_EXECUTION_MODE=interpreter` (default `run` JITs this loop in under
0.1 s CPU, so the interpreter is forced). CPU = process `TotalProcessorTime`
(PowerShell; no child processes were spawned). Loop: 3000 x 128 chars, two
predicate calls per char; zero-iteration baseline 0.11 s.

| variant | CPU s (3 alternating runs) |
|---|---|
| current `space` + `alpha` | 8.14 / 8.50 / 7.98 |
| `space` = `ch == 32 or (ch >= 9 and ch <= 13)`, `alpha` = `(ch \| 32)` in 97..122 | 9.14 / 8.81 / 8.59 |
| current (second set) | 8.03 / 9.09 / 8.39 |
| `space` rewrite only | 8.08 / 10.48 / 8.33 |

Checksums are identical (174000) in every run. Neither rewrite is a
reproducible gain: per-call interpreter overhead dominates the predicate
body. `src/lib/common/ctype.spl` is left unchanged. Native AOT measurement is
still pending (no native lane on this host), and the open work is still
backend static-data and branch codegen, as recorded above.

## Update 2026-12-08 (ARM64 Linux verification)

- Re-verified `test/01_unit/lib/common/ctype_spec.spl` via `bin/local/simple --mode=interpreter`: `9 total, 9 passed, 0 failed`.
- `src/lib/common/ctype.spl` still uses direct range checks; remaining Cranelift AOT inlining and static-LUT checksum work stays `open`.

## Update 2026-12-08 (pure-Simple fast-path optimization & exhaustive parity)

- Optimized `src/lib/common/ctype.spl` (`alpha`/`is_alpha` via `(ch | 32) >= 97 and (ch | 32) <= 122`, `alnum`/`is_alnum` via `((ch | 32) >= 97 and (ch | 32) <= 122) or (ch >= 48 and ch <= 57)`, `xdigit`/`is_xdigit` via `(ch >= 48 and ch <= 57) or ((ch | 32) >= 97 and (ch | 32) <= 102)`, and `space`/`is_space` via `ch == 32 or (ch >= 9 and ch <= 13)`). Kept leaf range checks (`digit`, `upper`, `lower`, `to_lower`, `to_upper`) without module-level array LUTs due to the interpreter nil-array and native static-data checksum bugs.
- Measured JIT (`bin/local/simple run test/05_perf/ctype/bench_ctype.spl`, 1000x128) on ARM64 Linux:
  - `is_alpha`: `442,906 -> 766,467 ops/ms` (checksum `52000`)
  - `is_alnum`: `369,942 -> 462,093 ops/ms` (checksum `62000`)
  - `is_xdigit`: `357,541 -> 467,153 ops/ms` (checksum `22000`)
  - `is_space`: `314,496 -> 500,000 ops/ms` (checksum `6000`)
- Verified specs (`--mode=interpreter`):
  - `test/01_unit/lib/common/ctype_spec.spl`: `10 total, 10 passed, 0 failed` (expanded with exhaustive `0..255` and out-of-range boundary parity across all 16 functions).
  - `test/05_perf/ctype/ctype_fast_path_spec.spl`: `2 total, 2 passed, 0 failed`.
- Status stays `open`: native Cranelift AOT vs C `-O2` `0.50x` floor and cross-module static-data LUT native checksum defect remain Rust backend work in `src/compiler_rust/`.

## 2026-12-12 Windows x86-64 native verification & receipt (kimi-win-rel100-sub1-lane15)

Host: Windows x86-64 (AMD Ryzen AI Max+ PRO 495), `llvm-mingw-20260922-ucrt-x86_64`
on PATH, `SIMPLE_NATIVE_BUILD_RUST=1`, seed rebuilt from `9342f9f776e` with this
lane's `simple-driver` change (`--backend cranelift --runtime-bundle core-c-bootstrap`).

### 1. Cross-module module-level `val` array checksum defect: verified fixed

The 2026-05-30 wrong-checksum defect **no longer reproduces** on `release/1.0.0`.
Its root cause was the weak COFF `__module_init_<module>` definition resolving to
the linker's empty `/ALTERNATENAME` fallback stub so module array initializers
never ran; `9099be7658f` (2026-10-04, `windows_cranelift_weak_module_initializer_2026-10-04.md`)
already changed Windows module initializers to strong `Linkage::Export`.

Direct native evidence on this host:

- Minimal two-module probe (`val T: [i64] = [10..80]`, `val U: [i64] = [100..800]`
  in module A, indexed reads in `main` and helper functions in module B):
  interpreter and Cranelift native output are byte-identical (`T[0]=10`,
  `T[2]=30`, `T[7]=80`, `fn T[0]=10`, `fn T[2]=30`, `fn T[5]=60`, `fn U[3]=400`,
  `fn U[7]=800`). Native compile + link completes in ~5–10 s (no pre-compile stall).
- `test/05_perf/ctype/bench_ctype_static_lut.spl` (256-entry cross-module
  `CTYPE_FLAG_TABLE`, 128,000,000 ops per predicate): native checksums are exact —
  `is_alpha=52000000` (240,757 ops/ms), `is_alnum=62000000` (218,979 ops/ms),
  `is_xdigit=22000000` (205,332 ops/ms), `is_space=6000000` (228,146 ops/ms),
  `combined_checksum=142000000`, `exit_code=0`.
- `test/05_perf/ctype/global_static_array_smoke.spl` native: `[ctype-static-array] ok`, `exit_code=0`.
- Added permanent parity coverage:
  `test/03_system/compiler/native_cross_module_val_array_spec.spl` +
  `test/fixtures/compiler/native_cross_module_val_array/{tables,main}.spl`.

### 2. Windows native-build & benchmark blockers fixed in this lane

- `src/compiler_rust/driver/src/cli/native_build.rs`: a Windows GNU link given
  `-o <path>` without `.exe` writes `<path>.exe`, and `verify_build_artifact`
  rejected the bare path as missing. It now resolves `<path>.exe` when the bare
  path does not exist (mirroring Stage 2 `native_noop_built_output_v1`), and
  `AbsentOutputProof::capture` treats a pre-existing `<path>.exe` as present so
  stale outputs cannot spend an absence proof. Covered by 3 new Rust unit tests.
- `src/runtime/runtime_native.c`: `rt_time_now_unix_micros` used coarse
  `GetSystemTimeAsFileTime` (~1 ms system tick), collapsing 128k-op native runs
  to `micros=1` (`ops_per_ms=128000000`). Switched to
  `GetSystemTimePreciseAsFileTime`, matching `runtime_time.c` and `platform_win.h`.
- `test/05_perf/ctype/run_ctype_benchmarks.shs` (and byte-identical legacy copy
  `test/perf/ctype/run_ctype_benchmarks.shs`): points at canonical
  `test/05_perf/ctype`, honors `${CC:-gcc}`, appends `-pthread` on MinGW/MSYS/CYGWIN
  (fixes `undefined symbol: clock_gettime64` under `llvm-mingw`), and uses `.exe`
  output names on Windows. `check-ctype-benchmark-enforcement.shs` passes (5/5 controls).

### 3. Test counts (Windows x86-64)

- Rust `simple-driver --lib clock_freshness_contracts`: **14 passed, 0 failed**
  (includes 3 new `.exe` resolution tests; executed with a temporary local
  tuple-arity unblock for pre-existing `#[cfg(test)]` E0308 errors in
  `driver/src/main.rs` and `cli/commands/misc_commands.rs`, reverted immediately
  after the run — unmodified `cargo test -p simple-driver` does not compile on base).
- Rust `simple-compiler --lib coff_module_initializer_is_a_strong_definition`:
  **1 passed, 0 failed** (5888 filtered out).
- `test/03_system/compiler/native_cross_module_val_array_spec.spl`:
  **3 total, 3 passed, 0 failed** with `SIMPLE_NATIVE_BUILD_RUST=1`;
  **3 total, 3 passed, 0 failed** with explicit `SKIP:` reasons when unset.
- Neighboring suites (`--mode=interpreter --clean`):
  `native_module_init_globals_spec.spl` **1/1**,
  `ctype_spec.spl` **10/10**,
  `ctype_fast_path_spec.spl` **2/2**,
  `native_noop_windows_exe_output_spec.spl` **2/2**,
  `text_module_global_initialization_spec.spl` **2/2**,
  `unannotated_module_array_static_type_spec.spl` **6/6**,
  `module_init_chunk_order_spec.spl` **3/3**.
- Pre-existing unrelated failure (pure-Simple `src/compiler/50.mir` GlobalAddr,
  untouched by this lane): `module_static_global_addr_contract_spec.spl` **3/7**
  (4 failed: `g_linkage` / `GlobalAddr` lowering expectations).

### 4. Windows x86-64 native/C receipt (`run_ctype_benchmarks.shs`, 128,000 ops/entry)

Command:
`SIMPLE_BIN=<rebuilt seed> SIMPLE_NATIVE_BUILD_RUST=1 SIMPLE_CTYPE_BENCH_SAMPLES=1 SIMPLE_CTYPE_BENCH_ENFORCE=0 SIMPLE_CTYPE_BENCH_CLEAN=1 SIMPLE_LIB=src bash test/05_perf/ctype/run_ctype_benchmarks.shs` (`exit_code=0`).

| benchmark | C `-O2` ops/ms | interp ops/ms | native ops/ms | interp/C | native/C |
|---|---:|---:|---:|---:|---:|
| is_digit | 5,818,181 | 1,185,185 | 496,124 | 0.20x | 0.09x |
| is_upper | 5,565,217 | 1,454,545 | 490,421 | 0.26x | 0.09x |
| is_lower | 5,565,217 | 1,207,547 | 512,000 | 0.22x | 0.09x |
| is_alpha | 4,129,032 | 1,319,587 | 475,836 | 0.32x | 0.12x |
| is_alnum | 2,723,404 | 549,356 | 452,296 | 0.20x | 0.17x |
| is_xdigit | 2,844,444 | 551,724 | 460,431 | 0.19x | 0.16x |
| is_space | 1,600,000 | 624,390 | 494,208 | 0.39x | 0.31x |
| to_lower | 3,368,421 | 1,267,326 | 584,474 | 0.38x | 0.17x |
| to_upper | 2,844,444 | 1,729,729 | 663,212 | 0.61x | 0.23x |

Checksum parity holds across C, interpreter, and native on all 9 entries
(`10000, 26000, 26000, 52000, 62000, 22000, 6000, 8960000, 7296000`). A 1,000,000-iteration
cross-check (128,000,000 ops/entry) shows the same backend ceiling (`native/C` 0.10x–0.29x).

### 5. Disposition

- `src/lib/common/ctype.spl` is unchanged; no lookup-table rewrite was applied.
- The cross-module static-data checksum correctness defect is verified fixed and
  locked down by native parity tests; this lane moves the tracker to `wait-verify`.
- The `0.50x` C `-O2` throughput floor remains unmet on all 9 entries (`0.09x`–`0.31x`).
  Disassembly of Cranelift output shows two indirect `rt_pool_safepoint` calls per
  loop nest iteration and scalar branch/select code with no SIMD or unrolling,
  whereas `clang -O2` vectorizes/unrolls the tight C loops. Closing that gap is
  explicitly deferred Cranelift loop/branch/safepoint codegen work in
  `src/compiler_rust/`, not a `ctype.spl` library change.

## 2026-12-13 Linux ARM64 AOT Safepoint Optimization & Enforcement Recheck

Host: Linux aarch64 (`Cortex-X925` @ 3.9 GHz + `Cortex-A725` @ 2.8 GHz), `CC=clang`,
`SIMPLE_NATIVE_BUILD_RUST=1`, `SIMPLE_CTYPE_BENCH_SAMPLES=3`,
`SIMPLE_CTYPE_BENCH_CLEAN=1`.

### 1. Codegen optimization landed (`src/compiler_rust/compiler/src/codegen/instr/`)

- `calls.rs`, `body.rs`, `mod.rs`: added strided AOT `rt_pool_safepoint` polling
  (`AOT_SAFEPOINT_STRIDE = 1024` with `cbz`-based `brif(next, continue_block, safepoint_block)`),
  eliminating the per-iteration indirect `rt_pool_safepoint()` `blr` call in Cranelift AOT loops
  without adding new runtime symbol dependencies (`simple-core` / `baremetal` safe).
- `calls.rs`: trimmed `compile_inline_ctype_call` to emit only the IR instructions needed per
  predicate/conversion using `bor_imm` / `iadd_imm`.
- Disassembly of `bench_is_digit` and `bench_to_lower` confirms `ctype.is_digit` lowers to
  `sub + cmp` (2 scalar instructions) and `ctype.to_lower` lowers to `sub + add + cmp + csel`
  (4 branchless scalar instructions), with `sub + cbz` for strided safepoint checks.

### 2. Measured ARM64 throughput (`run_ctype_benchmarks.shs`)

Before AOT safepoint striding (baseline `wt-w2`, 3 samples, `C` on A725):
- `native_ops/ms`: `612,440` (`is_lower`) – `748,538` (`is_space`); `native/c`: `0.32x–0.80x` (failed `ENFORCE=1` on `is_digit`, `is_upper`, `is_lower`, `is_alpha`, `to_lower`).

After AOT safepoint striding + `cbz` (3 samples, `C` on X925 NEON):

| benchmark | `clang -O2` ops/ms | interp/JIT ops/ms | native ops/ms | interp/C | native/C |
|---|---:|---:|---:|---:|---:|
| is_digit | 6,736,842 | 1,153,153 | 853,333 | 0.17x | 0.13x |
| is_upper | 6,400,000 | 723,163 | 955,223 | 0.11x | 0.15x |
| is_lower | 6,400,000 | 870,748 | 847,682 | 0.14x | 0.13x |
| is_alpha | 5,120,000 | 1,163,636 | 907,801 | 0.23x | 0.18x |
| is_alnum | 3,878,787 | 785,276 | 606,635 | 0.20x | 0.16x |
| is_xdigit | 3,764,705 | 744,186 | 589,861 | 0.20x | 0.16x |
| is_space | 1,910,447 | 790,123 | 825,806 | 0.41x | 0.43x |
| to_lower | 6,736,842 | 1,075,630 | 895,104 | 0.16x | 0.13x |
| to_upper | 4,740,740 | 1,153,153 | 1,024,000 | 0.24x | 0.22x |

- Checksum parity: **9/9 exact** across C, interpreter/JIT, and native (`10000, 26000, 26000, 52000, 62000, 22000, 6000, 8960000, 7296000`).
- `test/01_unit/lib/common/ctype_spec.spl` (`--mode=interpreter`): **10 total, 10 passed, 0 failed**.
- `test/05_perf/ctype/ctype_fast_path_spec.spl` (`--mode=interpreter`): **2 total, 2 passed, 0 failed**.

### 3. Disposition

- **Remains `verification_pending` (not closed):** AOT native throughput improved ~20–40% on leaf predicates/conversions (`612k–748k` -> `847k–1,024k ops/ms`), matching JIT (`723k–1,163k`). However, `SIMPLE_CTYPE_BENCH_ENFORCE=1` still fails (`0.13x–0.43x` native/C; `0.11x–0.41x` JIT/C) because `clang -O2` NEON-vectorizes `bench_ctype_ref.c` (8 characters per vector step, `19–66 us` total), whereas Cranelift emits non-vectorized, non-unrolled scalar loops. Closing the remaining gap requires Cranelift loop vectorization/unrolling or switching the benchmark to LLVM.
- **Wave 3 Windows x86_64 check (`365dfb3f313a`, seed `c843a8b703e7`):** `test/01_unit/lib/common/ctype_spec.spl` (`10/10 PASS`) and `test/05_perf/ctype/ctype_fast_path_spec.spl` (`2/2 PASS`) passed (`SIMPLE_CTYPE_BENCH_ENFORCE` unset); perf blocker (`blk_ctype_cranelift_simd`) remains open.

## 2026-12-31 Wave 5F-73 Linux x86-64 S2_V4 LLVM Verification and noalloc Optimization (Remains OPEN)

Host: `linux-x86_64`, `Ubuntu clang 23.1.9 -O2`, signed Stage-2 `S2_V4` LLVM binary (`/home/yoon/dev/bootstrap-stage2-tip-v4/stage2/x86_64-unknown-linux-gnu/simple`, `sha256: 970cac46e3870774fe6b69be11c50df26cb298dad2046173b39dc462d5b06fe1`).

### 1. Root-Cause Diagnosis on S2_V4 LLVM

Disassembly (`objdump -d`) of `bench_ctype.spl` compiled with `S2_V4` LLVM `--release` exposed two compiler-side bottlenecks before any library edit:

1. **Per-temporary boxed-number RC calls inside `lib.common.ctype.*`:** `src/compiler/50.mir/array_move/boxed_number_rc_v1.spl` emitted 2 calls to `rt_num_box_rc_retain`/`rt_num_box_rc_release` inside every leaf predicate (`is_digit`, `is_upper`, `is_lower`, `is_alpha`) and 5-6 calls inside every composite predicate/conversion (`is_alnum`, `is_xdigit`, `is_space`, `to_lower`, `to_upper`), capping baseline `S2_V4` LLVM `--release` at `0.04x-0.11x` (non-LTO) and `0.06x-0.14x` (Full LTO) of `clang -O2`.
2. **Separate per-module object link without LTO in single-file `compile`:** default `S2_V4 compile --format=native --backend=llvm --release` links `bench_ctype` and `lib.common.ctype` as separate `.o` objects without LTO, preventing cross-module inlining. Passing `--backend llvm --release --opt-level=aggressive --lto full --linker lld` to `S2_V4 native-build` enables cross-module LLVM Full LTO inlining.

### 2. Optimization Landed

- Added the `noalloc` function attribute to all 16 pure integer/bool functions in `src/lib/common/ctype.spl` (zero API change, `version_bump_required: 0`). Disassembly confirms every `lib.common.ctype.*` function now lowers to 4-5 branchless x86-64 instructions with zero `rt_num_box_rc_*` calls.
- Wired optional `SIMPLE_CTYPE_BENCH_BACKEND=llvm` (with `--opt-level=aggressive --lto full --linker lld`) and `SIMPLE_INTERP_BIN` into `test/05_perf/ctype/run_ctype_benchmarks.shs` and its byte-identical legacy mirror `test/perf/ctype/run_ctype_benchmarks.shs`, preserving the `0.50x` enforcement floor and `check-ctype-benchmark-enforcement.shs` (5/5 PASS).

### 3. Live 5-Sample Benchmark Table (`run_ctype_benchmarks.shs`, `SIMPLE_CTYPE_BENCH_BACKEND=llvm`, `CC=clang`, `SAMPLES=5`)

| benchmark | `clang -O2` ops/ms | seed interp/JIT ops/ms | `S2_V4` LLVM LTO ops/ms | `native/C` | floor (`>=0.50x`) | checksum |
|---|---:|---:|---:|---:|---|---|
| `is_digit` | 5,565,217 | 1,254,901 | 3,459,459 | **0.62x** | PASS (SSE2) | 10000 (OK) |
| `is_upper` | 5,565,217 | 1,084,745 | 3,555,555 | **0.64x** | PASS (SSE2) | 26000 (OK) |
| `is_lower` | 5,565,217 | 1,600,000 | 3,555,555 | **0.64x** | PASS (SSE2) | 26000 (OK) |
| `is_alpha` | 4,000,000 | 1,280,000 | 2,976,744 | **0.74x** | PASS (SSE2) | 52000 (OK) |
| `is_alnum` | 2,909,090 | 524,590 | 1,620,253 | **0.56x** | PASS | 62000 (OK) |
| `is_xdigit` | 2,909,090 | 535,564 | 1,600,000 | **0.55x** | PASS | 22000 (OK) |
| `is_space` | 1,777,777 | 649,746 | 1,471,264 | **0.83x** | PASS | 6000 (OK) |
| `to_lower` | 3,368,421 | 1,471,264 | 680,851 | **0.20x** | FAIL | 8960000 (OK) |
| `to_upper` | 2,976,744 | 1,471,264 | 633,663 | **0.21x** | FAIL | 7296000 (OK) |

### 4. Disposition (Remains OPEN)

- **7/9 predicates now clear the `0.50x` C `-O2` floor** (`0.55x-0.83x`, a 5x-11x speedup over baseline `S2_V4` LLVM `0.05x-0.14x`) with **9/9 exact checksum parity** and passing specs (`ctype_spec.spl` 10/10, `ctype_fast_path_spec.spl` 2/2).
- **`SIMPLE_CTYPE_BENCH_ENFORCE=1` still fails (`rc=1`) on `to_lower` (`0.20x`) and `to_upper` (`0.21x`)** because `boxed_number_rc_v1` in `S2_V4` treats every `MirCallOrigin.Source` function returning `i64` as returning a potentially boxed numeric handle and emits `call rt_num_box_rc_release` inside the caller's loop (`bench_ctype.spl`), capping throughput and preventing LLVM vectorization.
- Because the remaining failure is strictly compiler-side MIR lowering outside `src/lib/common/ctype.spl`, this bug remains honestly **`open`**. Full evidence: `doc/08_tracking/evidence/wave5f73_ctype_llvm_perf_s2v4_2026-12-31.md`.
