# Formal Verification 2.0 execution-linkage and validation blockers

Status: OPEN (P3) — 2026-12-19 w2b-reconcile: moved from blocked (no missing physical HW)
Owner: Formal Verification 2.0 integration lane
Updated: 2026-08-12

## Remaining contract blocker

The pure frontend now retains typed `in:`/`out:`/`out_err:`/invariant/decreases
clauses through HIR and MIR. Canonical V2 obligation generation derives input,
state, transition, frame, recursion, and order authorities from serialized MIR;
the Lean backend ties pure and admitted typed-global pre/postconditions to the
actual generated function/state-transformer call. Exact Result normal/error
routing, pure invariants, termination, and global frame theorems are present.

Effectful invariant state binding now reuses existing zero-argument ghost-call
syntax without adding proof grammar. The retained HIR SymbolId and name must
resolve to one exact Boolean MIR function with closed read-only typed-global
effects; generated initialization/preservation theorems apply that function to
the actual pre/post state. Name-only matches, writes, and argument-only
lookalikes are rejected.

Module-level owner obligations now bind the predicate function body and region
manifest through `StatePredicateBindingV1`. Typed receipts require exact
namespace-qualified initialization/preservation roots plus artifact, cache,
axiom-audit, trust-manifest, and independent-replay identities before
`source_refined`. Actual independent replay remains blocked by an unprovisioned
pinned `lean4export`/`nanoda` adapter. Heap/capability regions and general effectful CFG
lowering remain unsupported rather than guessed.

## Self-hosted validation blocker

Every discovered `bin/release/<triple>/simple` candidate identifies itself as a
Rust bootstrap seed. Repository policy prohibits treating that seed as the
default compiler/test runtime, so the new Simple unit and SPipe tests currently
have static diff evidence only. Diagnostic-only focused checks also take more
than 120 seconds and time out without a source diagnostic; the shell pipeline
currently masks that timeout with exit status zero.
One bounded direct diagnostic of the new replay runner also exited 124 after
35 seconds without a source diagnostic. It was not repeated.

Unblock condition: deploy a genuine pure-Simple self-hosted binary at the
canonical release path; make the focused checker finish within 30 seconds warm
and propagate timeout/failure as nonzero; then run each focused acceptance
check once, followed by the required compiler/lib/MCP/LSP and environment
audits. Do not convert a seed result into release evidence.

Lean 4.33/Lake 5.0 are available and a direct `mir_dce_tv` replay produced
real transitive axiom output (`propext` or no axioms per root). Lean 4.33 also
ships the built-in `leanchecker`; the former standalone `lean4checker` project
is deprecated. A first `lake env leanchecker --fresh MirRegionFrame` attempt
terminated without retained tool output, so it is inconclusive and is not
counted as evidence. `nanoda` is not installed.

A receipt-owning runner now invokes built-in `leanchecker --fresh`, preserves
exit status/output/version and actual checker binary hashes, rejects unsafe
module names, and fails closed on timeout, missing tools, lost output, or
rejection. Unblock condition: provision and pin the independent
`lean4export`/`nanoda` adapter, run both receipts against one artifact, and
require their closure to agree with the Lean 4.33 axiom audit.
The common assurance layer now owns the typed replay schema. Contract and
release promotion validate the exact accepted closure hash and artifact
identity, so an arbitrary nonempty `independent_replay_hash` no longer passes.
The pinned setup gate exists and correctly rejected the deployed Rust seed
with exit 2 before provisioning. Once a genuine self-hosted compiler is
deployed, it builds reviewed lean4export/nanoda commits and the repository
adapter, whose closed policy rejects both `sorryAx` and `Lean.trustCompiler`.
Built-in `leanchecker --fresh KernelCapabilities` was also attempted after a
successful Lean build; it emitted no output and exited 124 at 60 seconds. The
runner therefore correctly has no accepted fresh receipt yet.

## Remaining product refinement blockers

The SimpleOS Lean projects remain `model_proven` until a SymbolId- and
semantic-hash-bound source-to-model adapter is checked. The generated RISC-V
product remains placeholder-rejected at
`src/lib/hardware/fpga_linux/riscv_fpga_linux.spl` until a real generated RV32I
retirement path, RVFI evidence, covers/mutations, HWIR-to-RTL checking, and
netlist identity exist.

The capability-rights audit found and repaired two false-assurance defects:
its named Lean theorem did not exist, and raw caller-provided audit text could
directly return `source_refined`. The theorem now exists and checks with only
`propext`/`Quot.sound`; raw evidence tops out at `model_proven`, while typed
promotion requires exact proof, independent replay, artifact, and exhaustive
source/model behavior hashes. Scheduler review also found the Lean model
preserved `park_reason` while Simple cleared it; the Lean transition and four
audited theorems now match. The remaining IPC/storage/unmap raw validators were
downgraded to `model_proven` pending the same typed promotion conversion.

The bounded RV32 ADD audit likewise found that caller-constructed formal job
objects could report `model_proven` without executing SBY. They now report
only `specified`. The external receipt path is additionally bound to the exact
module, HWIR, RTL, RVFI contract, assumption manifest, generated inputs,
outputs, and engines. A pure-Simple bundle generator and end-to-end SBY gate
were added; the gate correctly exits 2 before generation with the deployed
Rust seed. SBY/Yosys/GHDL/Boolector are installed, while Sail is absent. The
existing pinned Sail Zca classification gate passes but explicitly provides no
ADD semantic-equivalence evidence.

Unblock condition: satisfy Gates 4 and 5 in
`doc/04_architecture/simple_formal_verification_2_0.md` without weakening the
existing fail-closed scripts.

## 2026-11-11 — P3 ne9 triage: still LIVE — unblock conditions unmet

Lane ne9 (batch 2026-11-11) re-checked the environment claims at this
tip (origin/release/1.0.0 worktree, `482cdf40753b`):

- `bin/simple.exe` still prints the "Rust-built Simple binary is a
  bootstrap seed only" warning (build-commit `46fe8f6b6def`); repository
  policy still prohibits converting seed results into release evidence.
- `bin/release/<triple>/simple` does not exist in this tree, so the
  self-hosted-validation blocker stands exactly as written.
- No `lean4export`/`nanoda` adapter provisioning is visible from this
  lane, and the product-refinement blockers (SimpleOS model_proven
  until a source-to-model adapter checks, RV32I retirement path,
  IPC/storage/unmap typed promotion) are outside a traverse lane's
  scope to satisfy.

Not fixable from a P3 traverse lane: deploying the genuine self-hosted
binary is the bootstrap lane's deliverable (this lane is also barred
from entry-closure native builds), and the formal-verification gates
require the FV 2.0 integration lane. The status line correctly stays
open; this addendum records that the 2026-08-12 blocker list was
re-confirmed, not silently stale.

## 2026-11-13 triage (P3 misc-a lane, work/p3-misc-a-20261113)

**LIVE (confirmed)** — ne9: unblock conditions unmet — seed still prints the bootstrap-only warning, no bin/release self-hosted binary, no lean4export/nanoda provisioning visible; FV gates require the FV 2.0 integration lane.


---

## 2026-11-13 triage — lane live-p3-l2 (work/live-p3-l2-20261113, worktree lp2-wt, base origin/release/1.0.0 tip)

**Verdict: LIVE (deferred).** `bin/simple.exe` at this base still identifies as the Rust bootstrap seed (build-commit `46fe8f6b6def`); `bin/release/<triple>/simple` absent; no lean4export/nanoda provisioning visible. The self-hosted-binary and FV-gate unblock conditions belong to the bootstrap and FV 2.0 integration lanes; nothing a P3 traverse lane can change here.


## Update 2026-11-29 — Lane 2B (`runtime-tooling-docs`) live check

**Verdict: OPEN (unblock conditions remain unmet).** Re-checked live at `3a5451c3463` on Linux aarch64:

- `bin/release/` is absent; `bin/simple` is the Rust bootstrap seed (`f43f68c218ef3d9203de21d1ddaab6efd4a8e953`), not an admitted pure-Simple self-hosted binary.
- `lean`, `nanoda`, and `lean4export` are not installed on this host (`command -v` absent for all three).
- `doc/04_architecture/simple_formal_verification_2_0.md` and `src/lib/hardware/fpga_linux/riscv_fpga_linux.spl` remain in tree; FV 2.0 Gates 4/5 and `lean4export`/`nanoda` provisioning remain open for the bootstrap and FV 2.0 integration lanes.

Shard `doc/08_tracking/bug/db/formal_verification_2_0_execution_linkage_and_test_runtime.sdn` created (`status = open`, `updated_at = 2026-11-29`).


## Update 2026-12-08 (ARM64 Linux, lane a3-2)

- Re-checked on ARM64 Linux (`thor`, HEAD `4892c7549c3`): `bin/release/` absent, `bin/local/simple` is Rust bootstrap seed (`f900ca27a8`), and `lean`, `nanoda`, `lean4export` are absent on PATH. FV 2.0 Gates 4-5 remain `open`.


---

## 2026-12-16 — Plan 3 SPipe vs Simple Ownership Split & Stage-4 (`rc.71`) Execution Linkage Verification

**Disposition:** **KEEP OPEN** (`status = open`) — Reusable typed evidence-receipt and independent-replay linkage hardened and verified on Stage-4 `rc.71`, while external Gate 4–5 host toolchain (`lean4export`/`nanoda`) and SimpleOS/Sail RV32 runtime integration remain blocked.

### Explicit Ownership Split (Plan 3: SPipe vs Simple Runtime Integration)

1. **Reusable Typed Evidence Linkage (SPipe / `testing.spipe` scope — Owned & Verified Here):**
   - `src/compiler/00.common/assurance/replay_receipt.spl` (`root_owner_ref`), `formal_receipt.spl`, `evidence_receipt.spl`, `scoped_verification.spl`, `verified_release_gate.spl`, `formal_delivery_gates.spl`, `nat_normalizer_receipt.spl`, `proof_dag.spl`, `trust_audit.spl`, `flight_rules.spl`, `sha512_integrity_receipt.spl`
   - `src/compiler/90.tools/verify/replay_runner.spl`, `replay_authority.spl`, `formal_gate_collectors.spl`, `formal_product_gate_collectors.spl`, `formal_os_hardware_gate_collectors.spl`
   - `src/app/verify/independent_replay_adapter.spl`, `release_bundle_loader.spl`, `release_signature.spl`, `release_signer_policy.spl`
   - Scope: fail-closed rejection of `seed`/`bootstrap`/`untrusted` tool versions and compiler passes, binding `SourceRefined`/`BackendRefined`/`ArtifactVerified` receipts to artifact/replay/trust-manifest/compiler-certificate hashes, rejecting `promotes_to_artifact_verified` escalation in scoped receipts, preserving pinned-authority diagnostics in replay runners, and Stage-4 `rc.71` self-hosted interpreter compatibility.
2. **Simple Runtime & External Proof Toolchain Integration (SimpleOS / Hardware / Lean Host Scope — Remaining Open Blockers):**
   - External host proof-checking chain (`lean`/`lake`/`leanchecker`/`lean4export`/`nanoda`) with signed canonical replay authority policy and pinned executable byte hashes (Gates 4–5).
   - Generated RV32I Sail ADD equivalence and SimpleOS vertical-slice runtime execution integration (`src/app/verify/riscv_add_formal_bundle.spl`, `src/app/verify/rv64_product_evidence_runner.spl`).

### Stage-4 `rc.71` (`3cc67ee38ab1fdf46576b671f47ae6fa429f18d30dd8dc2dacc66ff4490b183f`) Verification Summary (`IMPL_SHA=aca07bd853cda88de7f255b78f59c4766d8a4b2f`)

- **Leaf specs passing cleanly under `simple.exe run <spec> --mode=interpreter` (`SIMPLE_LIB=<worktree>/src`):**
  - `test/01_unit/compiler/assurance/formal_execution_linkage_boundary_spec.spl`: **37/37 assertions PASS** (`215.10s` after final `None` fix; includes `~77s` Stage-4 121-module HIR/SCV startup + interpreted SHA-256 fallback)
  - `test/01_unit/compiler/assurance/formal_receipt_spec.spl`: **11/11 PASS** (`298.22s` after final revert)
  - `test/01_unit/compiler/common/assurance/evidence_receipt_spec.spl`: **12/12 PASS** (`106.66s` after final `None` fix)
  - `test/01_unit/compiler/assurance/formal_status_spec.spl`: **4/4 PASS** (`108.74s`)
  - `test/01_unit/compiler/assurance/scoped_verification_spec.spl`: **4/4 PASS** (`115.71s`)
  - `test/01_unit/compiler/assurance/formal_delivery_gates_spec.spl`: **6/6 PASS** (`477.81s`)
  - `test/01_unit/compiler/assurance/verified_release_gate_spec.spl`: **12/12 PASS** (`1150.09s`)
  - `test/01_unit/compiler/assurance/formal_interfaces_spec.spl`: **7/7 PASS** (`110.21s`)
  - `test/01_unit/compiler/assurance/nat_normalizer_receipt_spec.spl`: **5/5 PASS** (`200.16s`)
  - `test/01_unit/compiler/assurance/proof_dag_spec.spl`: **13/13 PASS** (`258.45s`)
  - `test/01_unit/compiler/assurance/dynamic_composition_spec.spl`: **5/5 PASS** (`103.19s`)
  - `test/01_unit/compiler/verification/trust_audit_spec.spl`: **11/11 PASS** (`162.47s`)
  - `test/01_unit/compiler/verification/formal_gate_collectors_spec.spl`: **9/9 PASS** (`1071.78s`)
- **Pre-existing HEAD / sparse-worktree spec findings (explicitly reported):**
  - `replay_receipt_spec.spl`: 12/13 pass; test 11 expects stale source literal `"FV2-FRESH-LEAN-KERNEL-ACCEPTED"` removed by PR #13948 (`2c9193f16d5`).
  - `independent_replay_adapter_spec.spl`: 3/4 pass; test 4 expects stale source literal `file_hash_sha256(artifact_path) != artifact_hash` replaced on HEAD by `_sha256_matches`.
  - `plan8_fv2_property_bindings_spec.spl`: test 2 passes; test 1 checks `doc/03_plan/...` files outside sparse checkout.
  - `replay_authority_spec.spl`, `fv2_wave6_orchestrator_spec.spl`: blocked by sparse checkout excluding `test/fixtures/replay_authority/*` and `src/app/io/mod.spl`.
  - `sha512_integrity_receipt_spec.spl`: fails in stdlib `src/lib/common/crypto/sha512.spl` (`invalid operands for bitwise op=16: left=unknown right=i64`).
- **Red/Green production mutations (`src/compiler/00.common/assurance/`):**
  1. Weakened `_replay_version_allowed_v1` in `replay_receipt.spl` to accept `seed`/`bootstrap`/`untrusted` versions -> caught **RED** by `formal_execution_linkage_boundary_spec.spl` (`passed=30 failed=7`), reverted cleanly.
  2. Weakened `permits_closed_verified_release` in `formal_receipt.spl` to skip `binds_independent_replay` and `reusable_for` -> caught **RED** by both `formal_execution_linkage_boundary_spec.spl` (`passed=35 failed=2`) and `formal_receipt_spec.spl` (`10/11`, `it requires the verified profile and a closed matching trust manifest ... FAILED`), reverted cleanly, then both re-verified **GREEN** (`37/37` and `11/11`).

## Blocker Sync (2026-12-18)
- Transitioned shard status `open` -> `blocked` matching active `bug_blockers` (`fv2_gate4_5_lean_independent_replay, fv2_gate5_sail_rv32_add_equiv`; `host_tool/runtime_integration`).

## 2026-12-22 Wave Q4 False-Close Audit (`linux_aarch64`, base `6cf648788ca05b658d01734fd5a251a34648fc90`)

- **Before edit (`tracking close --dry-run`):** `allowed_common_global` (`rc=0`) — **FALSE-CLOSE HOLE** because `3022c4be1ec` stripped `bug_blockers` while `bug_acceptance` listed only the 8 SPipe/assurance unit specs.
- **Re-verified all 8 specs on `<frozen-wave-q-base-seed>` (`b971462491a23d668f82529274bed61f1fa738cad10d7ef8bcfbb326270668d5`):**
  - `formal_execution_linkage_boundary_spec.spl`: `simple test` -> `rc=1` (`zero-examples`, standalone `fn main()`); `simple run` -> `passed=37 failed=0` (`rc=0`).
  - `formal_receipt_spec.spl`: `11/11 PASS` (`1.82s`).
  - `verified_release_gate_spec.spl`: `12/12 PASS` (`1.90s`).
  - `formal_delivery_gates_spec.spl`: `6/6 PASS` (`1.86s`).
  - `evidence_receipt_spec.spl`: `12/12 PASS` (`1.78s`).
  - `formal_gate_collectors_spec.spl`: `9/9 PASS` (`4.16s`).
  - `proof_dag_spec.spl`: `13/13 PASS` (`1.74s`).
  - `trust_audit_spec.spl`: `11/11 PASS` (`1.67s`).
- **Host toolchain check:** `lean`, `lake`, `leanchecker`, `lean4export`, and `nanoda` are all absent on this host.
- **Hole plugged:** Added explicit `bug_scope_selectors` matching every non-empty `route_ref` (`interpreter-unit`, `fv2-gate4-5-lean`, `fv2-gate5-sail-rv32`), 2 unmet Gate 4–5 acceptance criteria + `not_run` receipts (`fv2_gate4_5_lean_independent_replay`, `fv2_gate5_sail_rv32_add_equiv`), and restored both `bug_blockers` rows.
- **Status:** `Status: OPEN (P3)` — `tracking close --dry-run` now refuses closure.
