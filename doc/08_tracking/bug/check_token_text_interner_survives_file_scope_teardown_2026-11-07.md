# Checker token-text interner survives file-scope teardown

ID: check_token_text_interner_survives_file_scope_teardown_2026-11-07
Status: fix-implemented-verification-pending. Runtime qualification UNRUN.

Source review found an independent lifetime obligation: checker file teardown could reclaim scope-owned token text while the process-global interner retained references used by a later lexer. Reset the canonical token-text interner after successful scope end and lexer-root replacement, before any subsequent token lookup. This is a source-contract finding; it is not proven to cause the observed For heap crash, which remains OPEN.

The repair landed in [PR7725](https://github.com/ormastes/simple/pull/7725), merge `673c5b65ce155c2f7be2d01e1091513801982333`, exact reviewed head `b7761e974ee5115b9e3017508bcadc92c598a0d8`. Astra independently reviewed the current-release reconciliation. `src/app/check/main.spl` changed only by the existing `core_token_text_intern_reset` import and reset/comment after successful end; current paused/retained failure logic was preserved. The older attempt-12 checker, its `reason_owned` condition, and the separate pending defer repair716 were not transplanted.

Authored production-facing regressions are `test/native_check_token_interner_teardown/main.spl` and its pinned `fixture.spl`. The probe explicitly pauses and promotes only its retained caller `[text]` graph, interns a second unretained spelling, ends the scope, churns allocations, rereads both spellings and invokes the real CLI. A future admitted runner must require exact CLI success JSON (`checked=1, files=1, errors=0, files_with_errors=0, coverage=semantic, semantic_complete=true`), final marker, native exit0 and entirely clean stderr; a local marker alone is insufficient.

Evidence scope:

- Source-only approval of v2 patch `555463d7` and exact PR head; canonical review packet `build/review/native-check-token-interner-teardown-candidate/v2/`. Exact-head review SHA256 `d4c063f70b6ded5df348bcbc11ef4529e670d918f27035d4ee43d2b71e01c39d` (`ASTRA-PR7725-REVIEW.md`).
- Current production Git blob `49673ac2a67d3b9828de89a8840d98dfa745f3cd`; fixture `bb3cd00837aa316a892d3ab717aeded538512720`; probe `cdfa9d8bc5248761eb96bbafee1132fef3c94711`.
- Source tests/native probe are UNRUN and runtime execution is NOT_ADMITTED. No native/compiler/performance pass is claimed. At source landing the returned CI workflows were in progress; source review is not runtime evidence.

WAIT_VERIFY: qualify this independent reset obligation only after explicit runtime/resource admission. Preserve the prior failed receipts and exhausted continuous iteration history; no automatic next build/run, prior-green replay, For-cause assertion or closure follows from registration.

## Verification note 2026-12-21 (Wave K2, `wave-k2-p2-compiler-rt-vp`)

- **Disposition:** HOLD `verification_pending` (`source_sha=e0fc1e0f0bf3e682c5aaa7bb2c4356aa49a77f7c`, `<tip-seed>` sha256 `c72b931ea488489cc2d7e59a71ba7650acdd5d572a24d64ab5dee90f9a16fc0e`).
- Confirmed `src/app/check/main.spl:238` calls `core_token_text_intern_reset()` after `lexer_release_parse_source_globals()`.
- Frontend unit specs (`--mode=interpreter`): `token_intern_owner_lifetime_spec.spl` 6/6 PASS (`RC=0`), `parse_scratch_scope_owner_spec.spl` 5/5 PASS (`RC=0`), `persistent_parse_owner_contract_spec.spl` 3/5 PASS / 2 FAIL (`RC=1`, pre-existing).
- Live probe `test/native_check_token_interner_teardown/main.spl`:
  - `--mode=interpreter`: `RC=1`, `error[E1002]: function '_mutex_handle_or_abort' not found`.
  - `SIMPLE_EXECUTION_MODE=jit SIMPLE_JIT_STRICT=1`: `RC=21`, emitted `[engine-demotion] reason=hybrid-interp-splice`, and `run_check(["--json", fixture])` returned `status=error`, `semantic_complete=false`, `errors=1`, `code=E-REPO-HYGIENE` (repo-wide forbidden-extension violations on `release/1.0.0`).
- Blocked pending admitted native runner execution yielding exact CLI success JSON (`checked=1, files=1, errors=0, files_with_errors=0, coverage=semantic, semantic_complete=true`), final marker, exit 0, and clean stderr. Evidence: `doc/08_tracking/evidence/wave_k2_p2_compiler_rt_vp_2026-12-21.md`.

## Verification note 2026-12-22 (Wave R Lane R4)

- **Disposition:** HOLD `verification_pending` (`source_sha=f44a9429e0d97992418a0350c917d821af11e994`, frozen seed `b971462491a23d668f82529274bed61f1fa738cad10d7ef8bcfbb326270668d5`).
- Confirmed `src/app/check/main.spl:238` calls `core_token_text_intern_reset()` after `lexer_release_parse_source_globals()`.
- Frontend unit specs (seed interpreter):
  - `token_intern_owner_lifetime_spec.spl`: **6/6 PASS** (`RC=0`)
  - `parse_scratch_scope_owner_spec.spl`: **5/5 PASS** (`RC=0`)
  - `persistent_parse_owner_contract_spec.spl`: **3/5 PASS / 2 FAIL** (`RC=1`, pre-existing source-contract mismatches)
- Authored probe `test/native_check_token_interner_teardown/main.spl`:
  - Explicit `--mode=interpreter`: `RC=1`, `error[E1002]: function '_mutex_handle_or_abort' not found`
  - Default `run` and `SIMPLE_EXECUTION_MODE=jit SIMPLE_JIT_STRICT=1`: `RC=21`, emitted `[engine-demotion] reason=hybrid-interp-splice`, and `run_check` returned `E-REPO-HYGIENE` with `semantic_complete=false`.
- Remains blocked pending admitted pure-Simple native runner execution yielding exact CLI success JSON, final marker, exit 0, and clean stderr. Evidence: [doc/08_tracking/evidence/wave_r4_cuda_gb10_and_vp_drain_2026-12-22.md](../evidence/wave_r4_cuda_gb10_and_vp_drain_2026-12-22.md).

## Verification note 2026-12-23 (Lane A3)

- **Disposition:** HOLD `verification_pending` (`source_sha=6d003c129ec`, `linux_aarch64`, tip seed, no `bin/release/` native runner present).
- Confirmed `src/app/check/main.spl:238` calls `core_token_text_intern_reset()` after `lexer_release_parse_source_globals()`, and `src/compiler/10.frontend/core/lexer_struct.spl` tags `core_token_text_intern_owner_tag` by allocator owner key.
- Frontend unit specs (`--mode=interpreter`): all 3 now PASS:
  - `token_intern_owner_lifetime_spec.spl`: **6/6 PASS** (`RC=0`)
  - `parse_scratch_scope_owner_spec.spl`: **5/5 PASS** (`RC=0`)
  - `persistent_parse_owner_contract_spec.spl`: **5/5 PASS** (`RC=0`, up from 3/5 on 2026-12-22)
- Authored probe `test/native_check_token_interner_teardown/main.spl` (with `fixture.spl`):
  - `--mode=interpreter`: `RC=1`, `error[E1002]: function '_mutex_handle_or_abort' not found` (private helper in `src/lib/nogc_sync_mut/concurrent/mutex.spl:60`).
  - `SIMPLE_EXECUTION_MODE=jit SIMPLE_JIT_STRICT=1`: emitted `[engine-demotion] reason=hybrid-interp-splice` and killed (`RC=137`) by `MemoryMax=4G` after 60s.
- Still blocked pending an admitted pure-Simple native runner yielding exact CLI success JSON, final marker, exit 0, and clean stderr.
