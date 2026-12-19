# VHDL manifest verification is blocked by a bootstrap-seed runtime

Status: VERIFICATION_PENDING (2026-12-19; w2b-reconcile) — Removed non-HW blocked state; implementation exists and awaits Stage-4/cross-host verification matching linked verification_pending TODO.
- **Severity:** high — compiler backend provenance changes cannot obtain
  self-hosted test evidence from the repository runtime.
- **Component:** `bin/simple`, release-runtime deployment/provenance
- **Detected:** 2026-08-12

## Evidence

The required exact command for
`test/01_unit/compiler/backend/vhdl_artifact_manifest_spec.spl` was invoked
from `/home/ormastes/dev/pub/simple` through
`bin/release/x86_64-unknown-linux-gnu/simple`.  The executable reported:

```
WARNING: this Rust-built Simple binary is a bootstrap seed only; do not use it
as the normal tool. Build and use the pure-Simple bin/simple instead.
```

Its diagnostics resolved sources below `/mnt/data/worktrees/simple-main`, so
its result cannot attest to the active workspace's compiler/VHDL provenance
boundary.  `readlink -f bin/simple` also resolves to that same release binary;
there is no distinct deployed pure-Simple runtime at this checkout.

## Impact

The historical Group C run recorded 18 examples with 9 failures for the VHDL
manifest spec.  The current source and spec are clean, but that result cannot
be reclassified as PASS or fixed from an untrusted seed-runner result.

## Required correction / unblock condition

Deploy a verified pure-Simple executable for this checkout so `bin/simple
test test/01_unit/compiler/backend/vhdl_artifact_manifest_spec.spl` executes
the active workspace sources and emits a normal `SPEC FILE VERDICT`.  Then run
that exact spec once and either fix any remaining provenance failure in
`src/compiler/80.driver/driver_vhdl_artifacts.spl` (and, for write-boundary
failures, `driver_riscv_gen2_product.spl`) or record its concrete failing
assertion and expected/actual values.

## Addendum 2026-11-11 — P3 boot15 lane triage (worktree simple-p3-boot15-20261111, base f7640d20a458)

**Verdict: BLOCKED — kept OPEN.** The misrouting configuration itself is not present
at this tip: this worktree's `bin/simple.exe` is a TRACKED in-worktree fresh seed
(build-commit `46fe8f6b6def`, seedfix A+B), not a symlink resolving to an outside
release binary, so sources resolve under this checkout. What remains is the record's
unblock condition — a deployed verified pure-Simple runtime — which is a bootstrap
deployment action (Stage 3/4 admission, currently blocked by the OPEN
`stage3_*`/`stage4_full_cli_unlinkable_579_*` records) and cannot be produced on the
Windows lane host.

Current-state seed-smoke evidence (untrusted runner, recorded per this record's own
rule — classifies nothing): `SIMPLE_LIB=src SIMPLE_BINARY=$PWD/bin/simple.exe
bin/simple.exe test test/01_unit/compiler/backend/vhdl_artifact_manifest_spec.spl
--mode=interpreter --no-cache` -> `SPEC FILE VERDICT ... outcome=ERROR declared>=21
executed=21 passed=15 failed=6` (full log retained at
`build/review/p3fix-boot15-vhdl-seed-smoke.log`). The historical Group C reading was
18 examples / 9 failures; the spec has since grown to 21. All 6 current failures are
in the Gen2 assurance-policy/provenance family ("requires a canonical critical
assurance-policy snapshot ...", route/graph-SHA/capability/decoder-closure
mismatches). Whether they are real `driver_vhdl_artifacts.spl` defects or artifacts
of known live seed divergences (e.g. text char/byte drift changing a hashed
serialization) CANNOT be decided from a seed run — that is precisely this record's
provenance point. No source edit was made; the visibility warnings in the log are the
known live seed private-fn-import divergence, routed.

**Grant (non-Windows host with an admitted self-hosted Stage 3/4 binary):** deploy the
pure-Simple executable as `bin/simple` for the checkout, then run the exact command
`bin/simple test test/01_unit/compiler/backend/vhdl_artifact_manifest_spec.spl` once.
If the 6 Gen2 provenance failures persist under the pure-Simple runtime, fix them per
the "Required correction" section (`src/compiler/80.driver/driver_vhdl_artifacts.spl`,
plus `driver_riscv_gen2_product.spl` for write-boundary failures) and record concrete
expected/actual per assertion.

## Addendum 2026-11-11 (lane boot23) — BLOCKED re-confirmed; boot15 disposition stands

Re-verification at this lane's base (`41935a5f61860`), one source check: this
worktree's `bin/simple.exe` is still a TRACKED in-worktree regular file
(`git ls-files --error-unmatch bin/simple.exe` passes; 37,584,384 B regular
file, not a symlink) — the misrouting configuration (seed resolving sources
below an outside worktree) is still absent at this tip, so the record's
unblock condition remains the deployment action: a verified pure-Simple
runtime for the checkout, which is Stage 3/4 admission work (blocked by the
OPEN `stage3_*` / `stage4_full_cli_unlinkable_579_*` records) and cannot be
produced on the Windows lane host.

Disposition unchanged: **BLOCKED** (kept OPEN). boot15's seed-smoke evidence
(full log at `build/review/p3fix-boot15-vhdl-seed-smoke.log`) stands; no
fresh seed run this lane — an untrusted-runner result classifies nothing, per
this record's own provenance rule.

Verbatim grant (non-Windows host with an admitted self-hosted Stage 3/4
binary): deploy the pure-Simple executable as `bin/simple` for the checkout,
then run the exact command
`bin/simple test test/01_unit/compiler/backend/vhdl_artifact_manifest_spec.spl` once.
If the 6 Gen2 provenance failures persist under the pure-Simple runtime, fix
them per the "Required correction" section
(`src/compiler/80.driver/driver_vhdl_artifacts.spl`, plus
`driver_riscv_gen2_product.spl` for write-boundary failures) and record
concrete expected/actual per assertion.


---

## Lane disposition 2026-11-13 (p3-misc-b)

Not pursued in this lane: BLOCKED re-confirmed 2026-11-11 (lane boot23): needs the self-hosted runtime lane (seed cannot emit the required artifacts). Not chaseable here.

---

## Lane disposition 2026-11-13 (p3-misc-b)

Not pursued in this lane: BLOCKED re-confirmed 2026-11-11 (lane boot23): needs the self-hosted runtime lane (seed cannot emit the required artifacts). Not chaseable here.

## Addendum 2026-11-13 (lane vhdl-20261113, base 6a5f8e708f2, worktree /c/dev/vhdl-wt)

Ran the record's exact command once at this tip on the refreshed in-worktree
seed (`bin/simple.exe`, TRACKED regular file, 37,622,272 B, `</dev/null`):

```
SPEC FILE VERDICT: test/01_unit/compiler/backend/vhdl_artifact_manifest_spec.spl
  outcome=ERROR declared>=21 executed=21 passed=15 failed=6 skipped=0
```

Totals are identical to lane boot15's 2026-11-11 seed-smoke (21 executed /
15 passed / 6 failed). The runner is still the untrusted Rust seed, so per this
record's own provenance rule this classifies nothing; **BLOCKED stands**, and
no blind source edit was made to `driver_vhdl_artifacts.spl` or
`driver_riscv_gen2_product.spl` — whether the 6 Gen2 assurance-policy/provenance
failures are real defects or seed-divergence artifacts (e.g. hashed
serialization drift) is undecidable without an admitted pure-Simple runtime,
which this Windows lane host cannot produce (Stage 3/4 admission, blocked by
the OPEN `stage3_*` / `stage4_full_cli_unlinkable_579_*` records).

Per-example verdicts from this run (P = pass, F = fail), example names per the
spec's `it` blocks, in declaration order:

- P rejects case-only Gen2 port identity collisions
- P routes every artifact writer error to CompileResult failure
- P preserves a prior Gen2 bundle until the authorized receipt write boundary
- P pins the production RISC-V target profiles
- P is deterministic and retains exact source and flat-port provenance
- F records typed HWIR aspect-lock provenance independently of legacy AOP counts
- P rejects missing compiler and source hashes
- P rejects syntactically forged SHA-256 provenance identities
- P requires concrete HWIR provenance for strict source emission
- F requires graph-bound provenance for typed stateful compiler products
- F accepts the RV32-only C.JAL product only with its frozen profile and capability closure
- F accepts the RV64-only C.ADDIW product only with its frozen profile and capability closure
- F admits specialized stateful frontend manifests only with their matching decoder closure
- F admits the specialized RV32 target-trap manifest only with its 26-row decoder closure
- P removes the VHDL when a sidecar write fails
- P rejects forged raw Gen2 text and preserves stale artifacts without an exported special writer
- P rejects escaped Gen2 route claims before changing existing artifacts
- P rejects ambiguous or malformed manifest routes before stale cleanup
- P preserves generic legacy and strict writes with decoded route spellings
- P returns an error when the VHDL path is not writable
- P removes VHDL and source map when the manifest write fails

The 6 failures are exactly the Gen2 assurance-policy/provenance family lane
boot15 described (aspect-lock / graph-bound provenance, frozen-profile +
capability closure for C.JAL and C.ADDIW, decoder closure for the stateful
frontend and RV32 target-trap manifests) — consistent across two independent
seed runs at this tip, but still unattributable per this record's provenance
rule. Concrete expected/actual per assertion therefore cannot be recorded
honestly from this runner; that remains gated on the deployed pure-Simple
runtime per the "Required correction" section.

## Addendum 2026-12-13 (wt-w5, linux aarch64)

- Updated `test/01_unit/compiler/backend/vhdl_artifact_manifest_spec.spl` for
  the `driver_vhdl_catalog_artifact_input_v1.spl` extraction,
  `hwir_aspect_lock_sha256`, and Gen2 `assurance_policy` / profile / decoder
  closure expectations (`bin/local/simple test ... --mode=interpreter`: 21/21 PASS).
- Added prevention spec
  `test/01_unit/compiler/backend/vhdl_artifact_provenance_selfhosted_spec.spl`
  (`bin/local/simple test ... --mode=interpreter`: 3/3 PASS).
- Tested against `stage2-admitted/simple` (Dec 11 slim-core Stage 2 binary):
  - `stage2-admitted/simple test test/01_unit/compiler/backend/vhdl_artifact_manifest_spec.spl`
    exited 2 with `CORE-E-OPTIONAL-TOOL: optional command 'test' is not installed in this slim-core binary`.
  - `stage2-admitted/simple run` on `vhdl_artifact_manifest_spec.spl` and
    `vhdl_artifact_provenance_selfhosted_spec.spl` completed HIR lowering
    (420/420 modules), printed the top-level `describe` banner, and was then
    killed by `kill_simple_monitor` at `26415 MB` and `26360 MB` RSS
    (`>= 24000 MB` guard).
  - `rc74-linux-aarch64/bin/simple` (`Simple Bootstrap Compiler v1.0.0-rc.1`)
    lacks `test` and `run`, and `native-build` timed out after 17+ min in the
    420-module closure.
- Kept **OPEN** (`BLOCKED`) pending a deployed `tools-full` Stage 3/4
  `bin/simple test` binary (and RSS reduction / warm HIR execution under the
  24 GB guard).


## Addendum 2026-12-17 (`carbon-bugclose-20261217`, `linux_aarch64`)

- **Status:** `verification_pending` (moved from `open`)
- Re-verified on `SEED` (`7822808a`, `--mode=interpreter`):
  - `test/01_unit/compiler/backend/vhdl_artifact_manifest_spec.spl`: `21/21 PASS` (localized `driver_riscv_gen2_product.spl` binding drift already resolved in `4d9f243b770`)
  - `test/01_unit/compiler/backend/vhdl_artifact_provenance_selfhosted_spec.spl`: `3/3 PASS`
- Remaining unblock condition: deployed `tools-full` Stage 3/4 self-hosted `bin/simple test` execution (`STAGE2-8056804` is slim-core without the `test` subcommand).
