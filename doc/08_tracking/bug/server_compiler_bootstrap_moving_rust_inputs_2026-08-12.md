# Server compiler bootstrap blocked by moving Rust inputs

Date: 2026-08-12  
Status: wait-verify (PR #7925 pins bootstrap to a git-archive snapshot so Rust inputs cannot move mid-run; selftest covers live-tree mutation; full bootstrap from snapshot not yet verified)

The strict native web and PostgreSQL-mimic server gates require an admitted
pure-Simple compiler. Three bounded bootstrap cycles were attempted against
`/mnt/data/bs2/final-current/bootstrap` with temporary storage on `/mnt/data`.

1. Cycle 1 failed in `simple-parser` with Rust borrow error E0502. The current
   source already contained the correct precomputed `requires [...]` guard;
   focused `cargo check -p simple-parser` then passed.
2. Cycle 2 built the Rust seed/native/runtime/backfill components, but correctly
   refused publication because Rust inputs changed during the build.
3. Cycle 3 again built through compiler backfill, then correctly refused stale
   publication. During that run, concurrent sessions changed runtime-symbol,
   call-codegen, interpreter-extern, and runtime-SFFI owners between 01:34 and
   01:35 UTC.

The publication refusal is a sound authority gate, not a compiler failure and
not server evidence. Per the three-cycle runaway cap, this session did not
retry. Logs, progress rows, and cache are retained under
`/mnt/data/bs2/final-current/`.

Recovery requires a fresh scoped session after `src/compiler_rust/**` is stable:
reuse the retained output/cache, run one full bootstrap, require Stage2/Stage3
sanity and deployment receipts, then run the strict web and DB native gates.

## Addendum 2026-11-13 — lane p3-comp1 (worktree p3comp1-wt, branch work/p3-compiler-p1-20261113)

Concurs with the recorded triage in the body: the moving-Rust-inputs bootstrap blocker stands as filed; resolution belongs to the sanctioned bootstrap lane. No in-lane change.

## 2026-12-08 ARM64 Linux verification (A3-V3)

- **Status:** `wait-verify`
- `sh scripts/bootstrap/bootstrap-pin-archive.shs --selftest`: `PASS — 11 selftest assertion(s) checked, pinned snapshot is a git checkout isolated from live edits`.
- Pending: full snapshot bootstrap and strict web/DB native server gates.
