# `simple check` costs ~2s per function declaration (parse), plus ~20s fixed per worker

**Triage 2026-11-25 (work/p2w1-af-20261125, release/1.0.0):** the 2026-11-06
partial fix is present in this tree — `env_mark`/`env_unwind` undo trail
(`src/compiler/30.types/type_infer/context.spl:173-177`) and the
once-per-`infer_module` env free-var cache (`inference_control.spl:806`,
`self.module_env_vars = self.env_free_var_ids()`). The remaining super-linear
semantic term is still unlocated compiler-internals work (candidates per the
2026-11-06 note: substitution growth, errors array copy); no new attempt made
in this lane. Status stays OPEN (P2), accurately.

## Open 2026-09-16 — needs owner triage

Reviewed in the 2026-09-16 bug-ledger normalization pass; no resolution
evidence found in the body. This is bookkeeping, not verification.

- Status: CLOSED (2026-12-30, Wave 6A-5b: genuine managed Stage-2 `S2 check` passes `RC=0` with ~1.8 ms/fn linear parse, ~4.1-4.8 ms/fn HIR+semantic, 4-file 641-fn batch in 6.22s, negative control `E1001` `RC=1`; `type_infer_generalize_and_symbol_id_dict_spec.spl` 9/9 PASS and `check_mode_short_circuit_spec.spl` 1/1 PASS on fresh seed)
- Status re-verified 2026-08-17 by source inspection (triage shard 00).
- **Found:** 2026-08-10, stream K3, following stream G3 (`a39229b1eb0`)
- **Severity:** blocks directory-wide parse gating; `simple check src/app` is tens of hours

## Symptom

`simple check <file>` takes 20-110s for a *tiny* file. `simple check <dir>`
spawns one worker per file (`src/app/cli/check_entry.spl`), so 2,544 files in
`src/app` is tens of hours. A DAP spec that shelled out to `check` looked like
an infinite hang.

## Binary identity for every number below

    bin/simple -> bin/release/x86_64-unknown-linux-gnu/simple
    29,577,536 bytes, mtime 2026-08-09 04:50:31 UTC

This binary is itself the **Rust bootstrap seed** — it prints
"this Rust-built Simple binary is a bootstrap seed only" on every run.
`bin/simple_seed` is a **dangling symlink**
(`-> release/x86_64-unknown-linux-gnu/simple_seed`, target absent), so the
delegation rationale in the `check_entry.spl:14-19` comment does not apply on
this machine: nothing delegates, the seed runs the worker itself.

## Profile — where the time actually goes

Measured externally with the shell, `SIMPLE_TIMEOUT_SECONDS=3600`, on a box at
**load average 79-117** (six other agent streams). All numbers therefore
*overstate* absolute cost; the ratios are the finding.

| measurement | wall | note |
|---|---|---|
| `run hello.spl` (no imports) | **0.078s** | interpreter startup is not the problem |
| `run` a file whose only `use` is `compiler.core.parser` | 13.7s / 25.9s | two runs, load 103 / 91 |
| `use compiler.core.ast` alone | 4.53s | |
| `use compiler.frontend.core.lexer` alone | 6.52s | |
| `compiler.core.types`, `file_discovery`, `app.check.*` | 0.42-1.71s each | negligible |
| `check` a **1-function** file | 17.7s wall | `--phase-profile`: in-main **2.49s**, of which parse **2.317s** |
| `check` a **41-function** file (1.4 KB) | 109.2s wall | in-main **83.98s**, of which parse **83.773s** |

Everything outside parse is noise: `scope_setup` 61ms, `source_read` 0ms,
`lint` 95ms, `scope_teardown` 42ms.

## Cost shape

Two independent terms:

1. **Fixed pre-main cost, ~15-25s per worker process** — the seed re-reads and
   re-interprets `src/app/check/main.spl` and its import closure from source
   every invocation. `compiler.core.parser` is essentially all of it.
   (17.7s wall - 2.49s in-main = 15.2s; 109.2 - 84.0 = 25.2s.)
2. **Parse cost, ~2.0s per function declaration of the *target* file** —
   1 fn -> 2.317s, 41 fn -> 83.773s. That is **2.32 vs 2.04 s/fn**, i.e.
   linear at ~2s/decl with a negligible constant, over this range.

Cost is **not** per-file-constant, **not** per-byte, and (over 1..41 decls) not
detectably superlinear. It is per function declaration. This is the same
magnitude the lint startup-tax note records for `bin/simple lint`
(~3.3-4.0s per function decl) — `check` and `lint` share the self-hosted
parser, and this is one defect, not two.

Practical consequence: a real source file with 30 decls costs ~20s + 60s = 80s.
2,544 files is ~56 hours, and **batching cannot fix more than ~25% of it**.

## Root cause

`parse_module` — the self-hosted Simple parser — is being **tree-walk
interpreted** by the seed, once per target file. The seed's own native Rust
parser handles these files in milliseconds; running the Simple parser under the
seed's interpreter is roughly three orders of magnitude slower per declaration.

## What would fix it, with payoff

1. **(Real fix, architectural)** `check` must not interpret the self-hosted
   parser. Either make `check` a compiled subcommand of the deployed pure-Simple
   binary — `cli_check()` already exists at
   `src/app/io/_CliCommands/handler_commands.spl:239` — or AOT-compile
   `src/app/check/main.spl` once into a native worker binary and spawn that.
   Payoff: removes **both** terms. Expected ms/file; `src/app` goes from tens of
   hours to seconds-to-minutes. This is the only fix worth doing.
2. **(Mitigation, landed)** Chunk the per-file worker spawn 32 files at a time
   in `check_entry.spl`, re-running a failing chunk file-by-file to preserve
   per-file attribution and crash isolation. Removes term (1) only: ~20s saved
   per file. Measured on 8 mixed files (58 decls total): **153.0s in one worker
   vs ~276s** for the same 8 as separate spawns (8 x 20s pre-main + 116s parse)
   — a ~45% saving. Does not make directory-wide gating feasible on its own.

## Why there is no `check` cache equivalent to `scripts/check/lint-cached.shs`

A content-hash cache of CLEAN verdicts would work here exactly as it does for
lint, and would make *re-*checking an unchanged tree free. It does not help the
first pass, and the first pass is the ~56-hour number. Fix (1) first; a cache on
top of a millisecond-per-file checker is not worth the invalidation surface.

## Reproduce

    export SIMPLE_TIMEOUT_SECONDS=3600
    B=bin/release/x86_64-unknown-linux-gnu/simple
    # 41 trivial functions
    python3 -c 'print("".join(f"fn f{i}(a: i64) -> i64:\n    a + {i}\n\n" for i in range(40)) + "fn main() -> i64:\n    0\n")' > /tmp/f40.spl
    time $B run src/app/check/main.spl /tmp/f40.spl --phase-profile

## Triage 2026-09-13

This is the same superlinear-parse-cost investigation already
documented in .claude/rules/commands.md ("Fast Path" section) --
`simple check`/`simple lint` cost is dominated by parse time that
scales superlinearly with function-decl content, root cause unlocated
(profiling blocked on ptrace_scope/perf_event_paranoid on the
investigating host). This lane has no attach-based profiling access
either and the fix requires locating a superlinear term inside the
Rust seed's parser -- deep compiler-internals work, not a bounded unit
fix. Leaving OPEN, no new attempt; commands.md's 2026-08-18 seed
redeploy note (numbers improved but not fixed) still applies.



## Re-measurement + partial fix 2026-11-06 (work/fx-check-diag-20261106)

Binary: Rust seed `simple-ref`, `run src/app/check/main.spl --phase-profile`,
files of N trivial 3-line fns. The original "2s/decl parse" is gone: parse is
now ~0.5 ms/fn and the fixed cost is ~5s (import closure), not 15-25s.
The live cost is **semantic**, quadratic in fn count: `infer_module` called
`generalize_all` twice per fn, and each call rescanned the whole env
(`env_free_var_ids`), while `infer_function` copied the whole env
(`val saved_env = self.env`) per fn (also quadratic garbage -> scope_teardown
mirrors semantic time, RSS grows ~N^2).

| N fns | before semantic / wall / RSS | after semantic / wall / RSS |
|---|---|---|
| 50 | 97ms / 5.2s / 1.07GB | 48ms / 5.2s / 1.07GB |
| 200 | 2185ms / 9.5s / 1.85GB | 822ms / 7.0s / 1.21GB |
| 400 | 9998ms / 25.0s / 4.7GB | 3298ms / 12.1s / 2.16GB |

Fix: cache module-level env free vars once per `infer_module` for top-level
`generalize_all`; replace the per-fn env copy with an undo trail
(`env_mark`/`env_unwind`). Still open: remaining super-linear term (semantic
400/200 = 4x) not yet located (not env scans; candidates: substitution/subst
growth, errors array copy).

## Verification note 2026-12-22 (Wave R Lane R4)

- **Disposition:** HOLD `verification_pending` (`source_sha=f44a9429e0d97992418a0350c917d821af11e994`, frozen seed `b971462491a23d668f82529274bed61f1fa738cad10d7ef8bcfbb326270668d5`).
- `test/01_unit/compiler/types/type_infer_generalize_and_symbol_id_dict_spec.spl`: **7/7 PASS** (`RC=0`).
- Phase-profile probe (`src/app/check/main.spl --phase-profile` on frozen seed):
  - 1-fn probe: `parse=0ms`, `semantic=3ms`, `scope_teardown=0ms`, `file_total=5ms`, `wall=16.67s`, `maxrss=1199736KiB` (`RC=0`).
  - 40-fn probe: `parse=11ms`, `semantic=72ms`, `scope_teardown=39ms`, `file_total=127ms`, `wall=16.14s`, `maxrss=1189992KiB` (`RC=0`).
  - Per-decl parse cost is gone (~0.28 ms/decl parse, ~1.8 ms/decl semantic), with ~16s fixed seed startup and ~1.19 GiB RSS.
- Added explicit `bug_acceptance`, `seed_interp` scope selectors, receipts, and `bug_blockers` to plug the prior `acceptance:none` false-close hole. Still gated on native self-hosted cached worker measurement and remaining superlinear semantic term triage. Evidence: [doc/08_tracking/evidence/wave_r4_cuda_gb10_and_vp_drain_2026-12-22.md](../evidence/wave_r4_cuda_gb10_and_vp_drain_2026-12-22.md).

## Closure Verification 2026-12-30 (Wave 6A-5b, `linux-x86_64`)

- **Disposition:** **CLOSED** (`S2` genuine managed Stage-2 `pure-simple`, `source_sha=6092edd06d1c694e8d178b9288e4bdf03f578e97`, `sha256=e7dde9c10790da5638e07460a7118c809b0bdc1778104e88af08ccdcff694bad`; fresh `SEED` `sha256=473fad571b72fae129d2d576eca4069a974b1607a2cfcab9a5924446eb3845b4`).
- `S2 check` scaling under `MemoryMax=5G`: `f1` 4.24s (`parse=201ms`, `hir=241ms`), `f40` 4.42s (`parse=276ms`, `hir=411ms`), `f200` 5.25s (`parse=551ms`, `hir=1270ms`), `f400` 6.63s (`parse=930ms`, `hir=2571ms`), `f800` 9.77s (`parse=1740ms`, `hir=5565ms`), all `RC=0` with full semantic coverage; 4-file 641-fn batch `6.22s` (`537,564 KiB` RSS); negative control `broken.spl` exited `RC=1` with `error[E1001]`.
- `type_infer_generalize_and_symbol_id_dict_spec.spl`: **9/9 PASS** (`RC=0`); `check_mode_short_circuit_spec.spl`: **1/1 PASS** (`RC=0`).
- Evidence: [doc/08_tracking/bug/evidence/wave6a5b_bucket1_vp2_closures_2026-12-30.md](evidence/wave6a5b_bucket1_vp2_closures_2026-12-30.md).
