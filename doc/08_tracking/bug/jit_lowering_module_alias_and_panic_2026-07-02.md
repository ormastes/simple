# JIT HIR lowering: module-alias references and `panic` intrinsic unsupported

Date: 2026-07-02
Status: wait-verify (2026-12-08 ARM64 audit; `_det_panic` workaround still in `det_guard.spl`, JIT run without workaround pending)
Severity: P2 (every affected program silently falls back to the interpreter)
Related: doc/08_tracking/bug/jit_lowering_clamp_f_engine_color_2026-07-02.md

## Symptoms (each observed on breakout, 2026-07-02)

1. **Module-alias references fail lowering** — both types and calls:
   - `use std.game2d as g` then `fn draw(ctx: g.Canvas)` → `Unknown type: g.Canvas`
   - `g.run(...)` → `Unknown variable: g while lowering main`
   - `use ...input.api as input_api` then `input_api.set_current(...)` →
     `Unknown variable: input_api while lowering LoopDriver.step`
   The interpreter resolves all of these fine.

2. **`panic` intrinsic unknown to lowering** —
   `Unknown variable: panic while lowering now` (game2d det_guard).

## Workarounds applied

- game2d examples + `loop/driver.spl` + `app/run.spl` now use direct
  `use module.{name}` imports instead of module aliases.
- det_guard uses a local `_det_panic` (print + `rt_exit(1)`).

## Expected

HIR lowering should resolve `alias.member` exactly as the interpreter does,
and `panic` should lower to the runtime abort path. Until then, any library
using module aliases quietly loses JIT for the whole program — the perf
cliff is ~100x (one breakout frame: <1 s JIT-target vs >280 s interpreted).

## Verification 2026-12-08 (ARM64 Linux, goal-a2-v4)

- Status synced to `wait-verify`.
- `test/01_unit/lib/nogc_async_mut/game2d/time/game2d_time_facade_spec.spl`: `1/1` PASS (`RC=0`) via `bin/local/simple --mode=interpreter`.
- `src/lib/nogc_async_mut/game2d/time/det_guard.spl:31` still retains `_det_panic`; JIT verification with `_det_panic` removed remains pending.

## 2026-12-18 Verification Check (`lane6_seed_w2`, `windows-x86_64`)

- **Verdict:** `verification_pending` (held on `41218f7ceb05cdf1a53cc475bae8cd2aa8f53686`).
- `test/01_unit/lib/nogc_async_mut/game2d/time/game2d_time_facade_spec.spl`: `1 total, 1 passed, 0 failed` (`RC=0`).
- JIT probes (`game2d_time_alias_shadow_repro.spl` and direct `panic("GAME-DET-001")` checks) execute in `--mode=jit` (`ok` `RC=0`, panic `RC=1`).
- **Reason kept `verification_pending`:** `_det_panic` workaround remains in `src/lib/nogc_async_mut/game2d/time/det_guard.spl:31` (outside lane scope).

## 2026-12-21 Verification Check (`wave-l3-p2-p3-seed-vp`, `linux_aarch64`)

- **Verdict:** `verification_pending` (held) on `release/1.0.0` @ `7657ec53edbfe98dad3e5243d9f4e5ba96b7a18b` (`<tip-seed>` `sha256: c456d218f486bac15db7fa08b4fb7093ff9870310cc52038a72386e5c7f3649d`).
- `test/01_unit/lib/nogc_async_mut/game2d/time/game2d_time_facade_spec.spl`: `1 total, 1 passed, 0 failed` (`rc=0`, JIT mode).
- `test/03_system/engine/game2d_deterministic_loop_spec.spl`: `11 total, 11 passed, 0 failed` (`rc=0`, JIT mode).
- Strict-JIT probes: `game2d_time_alias_shadow_repro.spl` prints `ok` (`rc=0`); direct `panic("GAME-DET-001")` exits `1`; module-alias type+call probe (`use std.nogc_async_mut.game2d.time.det_guard as dg`) prints `alias_ok det=false t=42` **but** emits `[engine-demotion] reason=hybrid-interp-splice detail=rt_time_now`; `game2d_det_panic_repro.spl` exits `1` and emits the same `rt_time_now` demotion.
- **Reason kept `verification_pending`:** `_det_panic` workaround remains in `src/lib/nogc_async_mut/game2d/time/det_guard.spl:31` (outside this zero-source-edit lane), and `det_guard.now()` still triggers `hybrid-interp-splice` demotion on `rt_time_now` under strict JIT.
- Evidence: `doc/08_tracking/evidence/wave_l3_p2_p3_seed_vp_2026-12-21.md`.
