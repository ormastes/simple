# Fixed-source Windows bootstrap rebuild — 2026-12-23 (lane fx16)

Lane fx16 mandate: relaunch the Windows bootstrap chain **from the fixed
sources** after commit `8eff1ec51b8` ("fix(typecheck): keep presence facts
inside the function that proved them", merged ~06:26 KST 2026-12-23, PR via the
SimpleOS CI lane — bug-shard entry 15) and land launch receipts + early
progress. ONE non-draft PR; merge by the parent.

## Why this run exists

Every P3a attempt since fx11 died on `E-OPTION-UNGUARDED-ASSIGN`
(fx11: `compiler.frontend.core.representation_declarations_v1:356:33` at
1h07m46s; fx12-rerun: `lib.nogc_sync_mut.rt_hal.boundary:177:16` at ~5h49m —
same error class, different module/round/schedule on byte-identical inputs;
class-level nondeterminism confirmed by fx15). Entry 15 identified the
source-level cause: presence facts about a module global survived the function
that proved them. pf-a (PR #19847) removed the obsolete fx12
SIMPLE_OPT_GUARD_TRACE instrumentation. This lane is the first P2→P3 attempt on
a stage-2 that carries the fix.

## /d/wb sync state (verified at launch)

- Fetched + merged `origin/release/1.0.0` → `/d/wb` HEAD
  **`38b17c1fc9b`** (merge of PR #19853; fast-forward from `08dbcff71e5`).
- `git merge-base --is-ancestor 8eff1ec51b8 HEAD` → **exit 0 (FIX IS
  ANCESTOR)**, re-verified by the driver itself before starting the build
  (driver aborts rc=64 otherwise).
- `.simple/storage` caches **preserved** (not cleaned); the source change
  invalidates compiler caches by design → full P2 rebuild expected.
- OLD fx12 driver (pid 1119): **dead at lane open** (`ps -W` grep empty;
  fx15 recorded it unwinding its in-run retry, final rc line never landed in
  `/d/tmp/fx12/driver.log` — superseded by this fixed-source run).

## Launch (2026-12-23T14:07:32+09:00)

Detached `nohup` + `disown` driver (survives the session):

- Driver script: `/d/tmp/fx16/driver.sh` (sha256 in `receipt_digests.txt`)
- Driver bash **pid 976** (PPID 1), child bash **pid 978** (bootstrap-windows.sh)
- Driver log: `/d/tmp/fx16/driver.log` (markers `[fx16-driver] P2 rc=` /
  `[fx16-driver] P3 rc=`)
- P2 log: `/d/tmp/fx16/p2.log` — `bootstrap-windows.sh --full-bootstrap
  --stop-after-stage2 --defer-stage2-compiler-tests --jobs=half`
- P3 log: `/d/tmp/fx16/p3.log` — `build-phase3-phase4.shs --phase=p3
  --win-config=mingw` (full chain: P3b auto-follows on P3a PASS)

Env (per lane brief / fx12 driver, identical toolchain pins):

- `SIMPLE_LLVM_MINGW_ROOT=/d/dev/simple-toolchains/llvm-mingw-20260922-ucrt-x86_64`
- `PATH=/c/msys64/clang64/bin:<llvm-mingw>/bin:$PATH`
- `PYTHONUTF8=1`, `LC_ALL=C.UTF-8`

Stage logs (as they appear): `/d/wb/build/phased-selfhost/logs/stage3-a.log`,
`stage3-b.log`. Pinned build tree:
`/d/wb/build/bootstrap/pinned-src/pinned-38b17c1fc9b0/`.

## P2 progress watch (this lane, first 60-90 min)

**P2 FAILED at 14:54:51 KST (~47 min) — captured + diagnosed; this IS the
fix-feedback branch of the lane brief.** Full detail:
`diagnosis_01_p2_stage2_option_arg.md`. Summary:

- Stage 2 native build (seed-executed): `compiled=1837 reused=0 failed=1`,
  single failing file `src/compiler/80.driver/driver_aot_native_output.spl`,
  single error `E-OPTION-ARG: argument 2 of native_direct_dependency_facts_v1
  expected ModuleSurfacesByName, found ModuleSurfacesByName? without a
  presence guard` at the genuinely-guarded `elif ctx.module_surfaces.?:` +
  `??`-unwrap idiom (file byte-identical to the fx10-green tree).
- **The presence-facts fix is NOT the direct cause** — stage 2 runs on the
  Rust seed; the SPL fix only executes from stage 3 (P3a) on. Leading
  hypothesis: seed-side nondeterministic typecheck; fallback: deterministic
  in-window seed regression (no in-range delta touches the static path).
- Minimal single-module repro of the idiom is CLEAN under the failing seed.
- **P2 determinism retry launched in-lane**: retry driver bash pid 1038
  (15:09:44 KST, `/d/tmp/fx16/driver_retry.sh`, logs `p2_retry.log` /
  `p3_retry.log`, same pinned tree, caches preserved, same flags/env).
  PASS → nondeterminism confirmed; FAIL(same file) → bisect the 5-commit
  window `08dbcff71e5..38b17c1fc9b`.
- On P3a PASS (whichever lane, whichever attempt): the fx7 §3 trace verdict
  (`/d/tmp/fx3/fx7-trace.sh`, sha256
  `95002d25ce4fbddf3455d4eac81e5cdd82a6f5ceb10c5799e7fb50182e546df3`)
  runs against a clean binary; preconditions staged (fx2-git still git-init'd,
  fx2-probe/h non-git).

## Expectations / next-lane playbook (adjusted post-failure)

- Read `[fx16-retry] P2 rc=` in `/d/tmp/fx16/driver.log` (retry) BEFORE
  launching anything new; execute the two branches above.
- Bug `2026-12-22_stage3_mir_erased_generic_record_identity_divergence` stays
  OPEN. Do NOT clean /d/wb (failed run's cache and logs are evidence).
