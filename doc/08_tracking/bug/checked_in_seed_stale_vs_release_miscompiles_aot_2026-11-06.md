# Checked-in bootstrap seed is stale vs release/1.0.0 and silently miscompiles

**Status:** VERIFICATION_PENDING (2026-12-31, lane6-tooling-wave2, commit 699c2e6b6505): all 37 previously unchecked AOT scripts now enforce `seed_freshness_require_compiled_bin` (via `simpleos-kernel-native-build.shs` or directly), `NOT_CHECKED_YET` is empty (`aot_scripts_require_fresh_seed_spec.spl` 3/3 PASS), and `seed-freshness.shs` supports shallow clones (13/13 selftest PASS). Remaining blocker: Windows fresh-seed verification (`blk_windows_seed_run_20261225`).

- **Filed:** 2026-11-06
- **Severity:** high — every AOT emission produced by the checked-in seed is
  suspect; several days of lane evidence needed re-derivation after discovery.

## Evidence (2026-11-06, lane `work/riscv-struct-init-codegen-20261105`, PR #7020)

The checked-in seed at `src/compiler_rust/target/bootstrap/simple` was built
from a diverged main tree, not from release/1.0.0. Measured symptom: AOT
cranelift emission of a four-field struct literal (four `[i64]` fields) is
correct through MIR and CLIF, but the emitted object miscompiles — in-guest
the literal's fields receive allocation-header garbage. The identical program:

- passes under host JIT (`LocalExecutionManager::cranelift()`),
- emits exactly-right CLIF (`SIMPLE_DUMP_CLIF=probe`: four independent
  box/new/push chains, stores paired with offsets 0/8/16/24),
- and **boots `PROBE OK four-field struct literal` in-guest when the seed is
  built from the current release commit** — no seed source change required.

release/1.0.0 already contained the fix; the checked-in binary predates it.

## Operational rule (load-bearing, effective immediately)

Any AOT-emission evidence (in-guest kernel builds, native objects, cranelift
AOT output) must be produced with a seed built from the SAME release commit
being tested. `SIMPLE_BIN` must point at that freshly built seed. The checked-in
bootstrap binary may only be used for interpreter-mode and parse-level checks
that do not exercise the defective emission path — and even there, divergence
is possible.

## Required resolution

1. Rebuild the checked-in seed from release/1.0.0 and redeploy it through the
   normal bootstrap qualification path (see `.agents/skills/bootstrap`), OR
2. Gate every AOT-producing gate script on a seed-freshness check (seed build
   commit == HEAD), failing closed when stale.

Either way, the kernel build script's existing "freshly built seed" warning
should cite this record: the miscompile is demonstrated, not hypothetical.

## 2026-12-18 Verification Check (`lane6_seed_w2`, `windows-x86_64`)

- **Verdict:** `verification_pending` (held on `41218f7ceb05cdf1a53cc475bae8cd2aa8f53686`).
- Checked-in worktree `bin/simple.exe` (`38,403,072` bytes, `2026-11-17`) still fails on `@representation_boundary`; seed redeploy / commit-freshness gate remains pending.

## 2026-12-23: still open

Resolution 2 is partly done. The age check is corrected (it compares `src/compiler_rust` and the C runtime) and six
scripts use it. Missing: 37 scripts without the check, listed in `aot_scripts_require_fresh_seed_spec.spl`, and a run
on Windows with a seed built from release, which answers the note above.
