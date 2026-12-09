# Dynamic Torch facade bypasses lexical raw-SFFI ownership
## Open 2026-09-16 — needs owner triage

Reviewed in the 2026-09-16 bug-ledger normalization pass; no resolution
evidence found in the body. This is bookkeeping, not verification.

- Status: OPEN
- Filed: 2026-08-27
- Severity: SFFI authority and provider-admission gap
- Scope: `src/lib/common/torch/dyn_sffi_ops.spl`

## Evidence

The canonical raw declarations in `src/lib/nogc_sync_mut/torch/sffi.spl` are
individually `@unsafe(... capabilities: [ffi])`. The shared dynamic facade
imports those declarations and calls them directly from approximately 129
safe-looking wrapper paths. The facade checks availability, arguments, and
nonpositive handles, but does not place raw calls in lexical
`unsafe(capabilities: [ffi])` owners.

The optional/dynamically loaded libtorch provider has no artifact manifest,
trusted key, ABI registry hash, provider identity, or verification receipt.
It cannot be marked signed or verified.

## Required resolution

1. Keep raw declarations owned only by `nogc_sync_mut/torch/sffi.spl`.
2. Generate or introduce private always-inline lexical raw owners in the
   common dynamic facade, one per distinct ABI contract family.
3. Preserve `Result` wrappers and reject nonpositive handles before they become
   tensor values; retain checked/status-out scalar operations where available.
4. Preserve the hot path: one cached availability decision plus one typed
   provider call; no per-call lookup, hash, signature check, allocation, or
   duplicated tensor operation.
5. Require sealed-complete ABI/evidence admission before any future `signed`
   or `verified` label. Open dynamic libtorch remains unsafe-only.

## Acceptance evidence

- Static audit proves every dynamic-facade raw call is inside a lexical owner.
- Unavailable provider, invalid/null handle, provider failure, and valid handle
  have explicit lane-consistent `Result` outcomes.
- Interpreter/JIT/native registrations share the same contract family.
- A representative tensor-op benchmark shows no new call, copy, allocation,
  lookup, or dispatch overhead.



---

## Lane disposition 2026-11-13 (p3-misc-b)

open lexical-ownership gap; owner: SFFI/torch facade lane.
---

## Lane disposition 2026-11-13 (live-p3-l4, work/live-p3-l4-20261113, base f790f7f266e)

Concurs with p3-misc-b: introducing private always-inline lexical raw owners across the ~129 dynamic-facade wrapper paths (one per distinct ABI contract family), plus the static audit, Result-outcome matrix, cross-engine registration parity, and the no-overhead benchmark evidence this record's acceptance list demands, is SFFI/torch-facade lane work — not a bounded P3 fix; a partial wrap would be worse than none (it would look audited while leaving gaps). No in-lane change. Owner: SFFI/torch facade lane (unsafe-only label stands until sealed-complete admission).

---

## Lane disposition 2026-12-05 (sffi-torch) — VERIFICATION-PENDING (2026-12-05)

Re-audit on release/1.0.0: the "~129 paths" figure is stale. The canonical facade
`src/lib/nogc_sync_mut/torch/dyn_sffi_ops.spl` already routes every raw call through private
always-inline `_raw` lexical owners (PR #13948). The only unowned raw calls left were 6 in
`src/lib/common/torch/dyn_sffi_tensor_ops.spl` (`rt_ps_torch_tensor_from_data` x2, `rt_alloc`,
`rt_free` x2, `rt_ptr_read_i32`); they now sit behind `_dyn_torch_*_raw` owners and the local
`rt_ps_torch_tensor_from_data` extern gained `@unsafe(... capabilities: [ffi])`.
Static audit: `sh scripts/check/check-torch-dyn-facade-lexical-owner.shs` (fail-closed, selftest,
empty baseline, stale-entry detection). Remaining acceptance items (benchmark, JIT/native parity,
sealed admission) are tracked in todo 911. Not natively executed (needs a native binary).

---

## 2026-12-09 Verification & Cleanup (w7-5 bugs-3, branch `work/goal-w7-p2-sffi-895-910-911-20261209`)

- Cleanup: removed redundant local `extern fn rt_ptr_read_i32` declaration in `src/lib/common/torch/dyn_sffi_tensor_ops.spl` (already imported from `std.nogc_sync_mut.ptr.raw`).
- Static gates:
  - `sh scripts/check/check-torch-dyn-facade-lexical-owner.shs`: PASS (`9 file(s) checked, 0 baselined raw call site group(s), 0 new, 0 stale`).
  - `sh scripts/audit/torch-dyn-sffi-authority.shs`: PASS (`owner_raw_calls=37 local_extern_decls=0 wrapper_unsafe_blocks=0 legacy_abi=fail_closed explicit_alloc_lookup_lock_loop=none`).
  - `sh scripts/check/check-torch-dyn-facade-registration-parity.shs`: PASS (`68 facade symbol(s) x 3 lanes checked, 96 baselined gap(s), 0 new, 0 stale`).
- Unit specs (`--mode=interpreter`):
  - `test/01_unit/lib/common/torch/dyn_sffi_lexical_owner_spec.spl`: 7/7 PASS
  - `test/01_unit/lib/common/torch/dyn_sffi_ops_readiness_spec.spl`: 20/20 PASS
  - `test/01_unit/lib/common/torch/dyn_sffi_registration_parity_spec.spl`: 2/2 PASS
  - `test/01_unit/lib/common/torch/dyn_sffi_tensor_ops_status_spec.spl`: 7/7 PASS
- Pre-existing residuals confirmed (other lanes): `torch_device_placement_status_spec.spl` (5/7 PASS, 2 FAIL), `torch_training_seed_status_spec.spl` (1/3 PASS, 2 FAIL). Native libtorch execution/benchmark and sealed-complete admission remain open.
