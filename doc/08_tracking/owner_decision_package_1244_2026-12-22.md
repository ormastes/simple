# Owner Decision Package — todo 1244 (non-hosted integer div/mod by zero)

Date: 2026-12-22 · Lane: od-m · Branch base: `origin/release/1.0.0` @ `b9e7b13b4780`
Row: `doc/08_tracking/todo/todo_db.sdn` row 1244 (P2, compiler, open)
Split from row 1099 (hosted scope verified natively 2026-12-13, closed).

This package does **not** implement anything. It gives the owner the two
decisions the row is blocked on, with evidence and concrete options.

---

## 1. Where the row stands (verified 2026-12-22 on `b9e7b13b4780`)

In-tree machinery (all present, `src/compiler/50.mir/_MirLoweringExpr/expr_dispatch.spl`):

- `int_div_zero_trap_target_v1()` (expr_dispatch.spl:8214) — hosted allowlist
  (linux, macos, windows, freebsd). GPU-kernel, VHDL, wasm, and **unknown OS**
  (the SimpleOS in-guest compiler, `src/app/simpleos_tool/focused_pipeline.spl`)
  are non-hosted.
- `emit_int_div_zero_trap_v1()` (expr_dispatch.spl:8281) — hosted: emits
  zero-compare + `rt_trap_div_zero` + `terminate_abort`, covering `/`, `%`,
  `/=`, `%=` (integer operands only; float and non-zero-constant divisors skipped).
- Non-hosted, **constant-zero** divisor: fail-closed compile-time error
  `E-MIR-DIV-ZERO` (expr_dispatch.spl:8297-8303) — not an unchecked Div/Rem.
- Non-hosted, **runtime-variable** divisor: still lowers **bare, unchecked**
  (docstring at expr_dispatch.spl:8290: "A variable divisor still lowers bare
  -- no non-hosted runtime check exists yet."). This is decision item B.

Specs in-tree (both exist, `test/01_unit/compiler/mir/`):

- `nonhosted_div_zero_const_lowering_spec.spl` (8 cases)
- `nonhosted_div_zero_const_lowering_regression_spec.spl` (4 cases)
- Hosted twin: `int_div_zero_trap_lowering_spec.spl`

CI-execution gap (re-verified 2026-12-22): `grep -rln div_zero .github/workflows/ config/ci/`
returns **nothing**. The round-robin `bin_lib_slots` is a fixed 6-slot list
(config/ci/round_robin_targets.sdn) with no div_zero entry, and the Whole Test
Lanes are blocked on a Phase>=3 producer (whole-test-lanes.yml
`resolve-phase4-cli`). Prior "specs execute CI-side" claims were corrected on
2026-12-19 (todo note, receipt sweep) — execution evidence is local-seed only.

## 2. Local green evidence (this lane, 2026-12-22)

Run on a tip-built Rust seed (`cargo build -p simple-driver`, debug) at
`b9e7b13b4780`, interpreter mode, `SIMPLE_LIB=$PWD/src`, in a clean worktree:

- `simple test test/01_unit/compiler/mir/nonhosted_div_zero_const_lowering_spec.spl --mode=interpreter` — **8/8 PASS** (1m51s wall on the debug seed)
- `simple test test/01_unit/compiler/mir/nonhosted_div_zero_const_lowering_regression_spec.spl --mode=interpreter` — **4/4 PASS** (16s wall)

(12/12, matching the 2026-12-18 s3_w1_l1a evidence on TIP_SEED_SIMPLE and the
windows_x86_64 receipt rcpt_w2b_1244_reg_win_20261218. No pure-Simple RC binary
was publishable for deployment today — `deploy-gh-rc-local.shs` finds no
published RC releases — so this re-run uses the tip-built seed, same basis as
all prior evidence for this row. The round-robin runner's spec step uses a
60 s timeout against the resolved **release** RC binary, which is far faster
than this debug seed; the 1m51s debug figure still needs one release-mode
timing check before slotting — see A1.)

## 3. Decision A — CI-lane wiring (CI owner)

What exactly needs wiring: the two specs above, executed as
`simple test <spec> --mode=interpreter` with `SIMPLE_LIB=$PWD/src` — exactly
the command shape the round-robin runner already uses
(scripts/ci/check-round-robin-build-test-spm.shs step [3/4], 60 s timeout,
no-crash contract classification).

Options (following existing workflow patterns):

| # | Wiring | What changes | Pros | Cons |
|---|--------|--------------|------|------|
| A1 | **Add slots 6 (and 7) to `bin_lib_slots`** in config/ci/round_robin_targets.sdn (entry `src/compiler/50.mir/_MirLoweringExpr/expr_dispatch.spl`, test_spec = each spec, build_cmd compiles expr_dispatch.spl) | One config row per spec; `select_slot_index` auto-uses the new total; update the `slot` input description in .github/workflows/ci-round-robin-precheck.yml ("0..5" → "0..7") | Reuses the existing rotating lane, receipt, artifact and no-crash machinery; ~zero new workflow code; cost bounded by the existing 270 s budget | Each spec runs only once per 7–8 rotations (4 h cron); the main spec's measured 1m51s is on a **debug** seed — the step's 60 s timeout is against the release RC binary, so one release-mode timing check (or a per-slot timeout bump) is needed before slotting |
| A2 | **Unblock the Whole-Test-Lanes Phase>=3 producer** (whole-test-lanes.yml `resolve-phase4-cli`) and run the `unit` lane | Producer decision already tracked separately; the unit lane runs `test test/01_unit --mode=interpreter` wholesale, which would execute both specs with no per-spec wiring | Covers the whole unit tree, not just these two specs; one decision fixes the general "specs don't execute CI-side" gap | Blocked on an independent producer decision; much larger blast radius; receipt/wiring not targeted at this row |
| A3 | **New small workflow** (e.g. `compiler-mir-gates.yml`, push to `main`/`release/**` + daily cron) running both specs with the same deploy-gh-rc-local.shs compiler-resolution preamble as ci-round-robin-precheck.yml | New workflow file (~120 lines, mostly copyable preamble) + required-gates/branch-protection review | Immediate per-push signal on this exact regression; owner-controlled scheduling | New workflow to maintain; bypasses the round-robin rotation philosophy; more CI minutes per event |

Owner ask A: pick A1/A2/A3 (A1 is the smallest change consistent with existing
patterns; A3 if per-push immediacy matters; A2 defers to the producer lane).

## 4. Decision B — runtime-variable non-hosted divisor scope (compiler owner)

The constant-zero half is done (fail-closed E-MIR-DIV-ZERO, specced). What
remains: a divisor that is **not** a compile-time constant on a non-hosted
target currently lowers to an unchecked Div/Rem (silent 0 on aarch64 sdiv/udiv,
SIGFPE on x86, undefined elsewhere).

What the runtime half needs, per target class:

- **freestanding/baremetal + wasm**: a trap path that does not depend on
  `rt_trap_div_zero`. `MirTerminator.Abort` already lowers to a hardware trap
  on every backend (INT3 x86_64 / BRK aarch64 / EBREAK riscv —
  src/compiler/50.mir/mir_data.spl:2283 docstring), so the hosted guard shape
  (zero-compare + conditional abort block) can be reused with `terminate_abort`
  replacing the runtime call. No runtime symbol needed.
- **GPU-kernel / VHDL**: a trap may be illegal or meaningless inside a kernel;
  these likely keep the fail-closed policy (compile-time error unless the
  divisor is provably non-zero).
- **SimpleOS in-guest compiler (OS unknown)**: depends on whether its runtimes
  gain an abort/trap handler; otherwise same as freestanding.

Options:

| # | Semantics for variable divisor on non-hosted | Pros | Cons |
|---|----------------------------------------------|------|------|
| B1 | Emit zero-compare + `terminate_abort` hard trap (no diagnostic) for freestanding/wasm/unknown-OS; GPU/VHDL keep const-only fail-closed | Matches interpreter "this must not run on" semantics; uniform with hosted shape; backends already support it; spec-able per target (compile + freestanding execution fixture) | Trap gives no error message (hosted prints E2001 + exit 1); GPU/VHDL still need a compile-time policy (likely: error when divisor not provably non-zero) |
| B2 | Define a result (e.g. 0) | No trap machinery | Silent wrong answer; x86 raises SIGFPE anyway, so not uniform; diverges from interpreter error semantics — rejected by the 1099/1244 precedent |
| B3 | Fail closed at compile time unless divisor proven non-zero | Zero runtime cost | Rejects ordinary code (`h % cap` with runtime `cap`) on SimpleOS/freestanding — large breakage; only viable for GPU/VHDL |

Owner ask B: approve B1 for freestanding/wasm/unknown-OS (plus per-target
spec), and confirm the GPU/VHDL compile-time policy (B3-shape) or an explicit
deferral.

## 5. Residual items carried on the row (not decisions, just noted)

- Hosted native executing spec still missing (carried from 1099):
  `test/fixtures/unit_native/div_zero.spl` is unconsumed, has no `%` case;
  `/=` and `%=` never probed natively. Needed for full hosted parity.
- Perf note (from 1099): the 3-block guard defeats MIR inlining of small
  helpers with non-literal divisors (`h % cap`); measured after Stage 3 —
  either admit the guard shape in the inliner or exempt constant-named divisors
  (todo 1108 tracks the constant-named-divisor skip).

## 6. Suggested row text after owner decides

- If A1 + B1: "owner 2026-12-22: CI wiring = round-robin slots 6-7; runtime
  half = terminate_abort trap on freestanding/wasm/unknown-OS, GPU/VHDL
  fail-closed; remaining = hosted native spec + implementation."
