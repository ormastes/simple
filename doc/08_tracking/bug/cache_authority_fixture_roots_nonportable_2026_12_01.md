# Cache authority fixtures use nonportable roots

Status: **fix-implemented-verification-pending; test portability patch partially verified**. This is fixture debt,
not a declaration that the compiler/cache product is in development.

Frozen source8c/P1 diagnostic receipts22,28,42,44 reach unavailable cache root
authority. The selected binary SHA256 is
`6a34e043d409575d97018a1909764863936f291dba75a9c1ebcaf518b7024c5b`;
its recorded seed revision is `156d68b87ed07d900f0ee4b354a390bd026bf5f0`.
At that revision `interpreter_extern/cache_host.rs:151` calls the Rust host
owner, whose `cfg(windows)` implementation at
`runtime/src/cache_host_authority_v1.rs:1581-1627` returns unsupported `-1`.
This patch cannot enable that provider. Native C Windows implementation exists,
but its presence is not RC71 qualification.

## Independent fixture defects and repair

The real root authority requires an absolute existing directory. The coherent
CAS fixture instead supplies relative, removed roots without creating them.
The gateway, reader-pin and RR fixtures hardcode POSIX `/tmp` roots, which are
not drive-absolute Windows paths. Each now uses canonical temp/path resolution
and a private fixture factory, following the existing bootstrap Hello runtime
fixture pattern. A PID/case-specific sibling claim is created exclusively;
preexisting roots are refused; the new directory must be real and no-follow.
No startup cleanup deletes an unowned root. Only successfully claimed roots
are cleaned after their scenario, followed by claim removal. Failure leaves the
owned fixture available for diagnosis rather than deleting unrelated paths.

| Fixture | Retained real oracle | Setup correction |
|---|---|---|
| coherent_snapshot_cas_spec | Content identity across roots; corruption quarantine; final-component symlink refusal | Absolute claimed parent and explicitly created worktree-a/worktree-b |
| gateway_reader_pin_spec | Manifest/catalog match; forged/expired pin and corruption refusal | Absolute claimed reader roots; native-object address-only negative remains unprovisioned |
| reader_pin_gc_guard_spec | Pin identity/generation/lifetime and unavailable GC authority refusal | Absolute claimed roots; missing-root negative uses a never-created child of an owned parent |
| reverse_reference_coordinator_p5_spec | Persist/read exact RR shard; typed miss; corrupt object rejection | Absolute claimed roots; fail with existing persistence error and return before empty-digest use |

The deliberate absent-root and invalid-epoch expected errors remain unchanged.
The RR positive persistence/digest/readback/corruption expectations remain after
the new fail-fast guard. No production CAS permissions, path guard, hash,
schema, visibility, runtime implementation or public API changes were made.

## Remaining diagnostic and qualification limits

The RR production facade currently discards the underlying typed CAS Err and
returns `rr_shard_persist_rejected`. The fixture now retains this FIRST visible
error instead of creating a secondary empty-digest address error. Enriching the
production error remains a separate held proposal, requiring error-value
compatibility review; this patch does not claim to recover discarded data.

No test, native compiler or manual-generation command has run for this patch.
Known unsupported P1 Windows CAS cases must not be replayed as verification.
Supported provider admission and serial execution authorization are required
before real positive/negative storage checks. Original cap closures remain.
Current patch and manuals are not release qualification or verifyPASS.

Metadata review: all four manuals are current. Every scan retains one SSDOC-TRC-003 blocker for declared requirements without scenario bindings (effective score 49). Their process exits were zero, but this is not verification PASS. Functional qualification remains pending on a supported native provider; no P1 unsupported-authority cases were retried.

## 2026-12-07 Update (`goal-a3-a1-5`) — Host Authority Buffer & Quarantine Binding Fixes (`fix-implemented-verification-pending`)

- **Fixes:**
  - `src/lib/common/cache_host_authority_v1.spl`: marked `rt_cache_host_pread_receipt_v1` `out` parameter as `out: &mut [u8]`, passed `&mut out` in `cache_host_pread_receipt_v1` / `cache_host_pread_sealed_v2`, and added `cache_host_quarantine_child_v1(quarantine: CacheChildAuthorityV1, ...)`.
  - `src/compiler/80.driver/cache/cas/verified_cas_store.spl`: switched `cache_host_quarantine_v1` on `CacheChildAuthorityV1` to `cache_host_quarantine_child_v1`.
- **Verified (`--mode=interpreter`):**
  - `test/02_integration/compiler/cache/reader_pin_gc_guard_spec.spl`: `4 total, 4 passed, 0 failed`.
  - `test/02_integration/compiler/cache/gateway_reader_pin_spec.spl`: `3 total, 2 passed, 1 failed` (`serves only a canonical object...` now passes; remaining failure writes `"00"` to a `0o444` CAS file where `file_write` returns `false`).
  - `test/02_integration/compiler/cache/coherent_snapshot_cas_spec.spl`: `9 total, 7 passed, 2 failed` (`shares identical envelopes...` now passes; remaining failures hit `file_write` on `0o444` + `rt_cache_host_quarantine_v1` hardlink preservation and `Ok(present: false)` vs `Err` on symlink `O_NOFOLLOW`).
  - `reverse_reference_coordinator_p5_spec.spl`: timed out >4m under interpreted SHA256; requires compiled-mode execution.



## 2026-12-18 Verification Check (`carb2-L2`, `thor` `linux_aarch64`)

- **Verdict:** `verification_pending` (held) on `03f158655a4`.
- **SEED (`7822808ad2d7`, `build-commit f900ca27a82` Dec 5) `--mode=interpreter`:**
  - `test/02_integration/compiler/cache/coherent_snapshot_cas_spec.spl`: `11 total, 10 passed, 1 failed` (`verified immutable CAS > quarantines digest corruption instead of serving bytes`: `expect(file_exists(path)).to_equal(false)` failed because `SEED` predates the Dec 12 `rt_cache_host_quarantine_v1` unlink fix).
  - `test/02_integration/compiler/cache/gateway_reader_pin_spec.spl`: `3 total, 3 passed, 0 failed`.
  - `test/02_integration/compiler/cache/reader_pin_gc_guard_spec.spl`: `4 total, 4 passed, 0 failed`.
- **STAGE2 (`519d0a7279b1`, `pinned-805680411c35` slim-core):**
  - `STAGE2 test` unavailable (`CORE-E-OPTIONAL-TOOL: optional command 'test' is not installed in this slim-core binary`).
  - `STAGE2 run test/02_integration/compiler/cache/coherent_snapshot_cas_spec.spl` timed out at `180s` (`rc=124`, reaching `133/452` HIR modules).

## 2026-12-18 Verification Check (`lane-3-win-verify`, `windows-x86_64`)

- **Verdict:** `verification_pending` (held) on `release/1.0.0` @ `9767541118618aa891bf2b684ce41f355148a056`.
- **Runner:** `C:\dev\simple\bin\release\x86_64-pc-windows-msvc\simple.exe run` (`Simple v1.0.0-rc.1`, Stage-4 interpreter, `SIMPLE_EXECUTION_MODE` unset).
- `test/02_integration/compiler/cache/reader_pin_gc_guard_spec.spl`: `FAIL` (`rc=1`, `139.28s`, `Interpret error: unresolved method call: is_none (receiver kind nil) at src/lib/nogc_sync_mut/sffi/path_absolute.spl:22:8`).
- `test/02_integration/compiler/cache/gateway_reader_pin_spec.spl`: `TIMEOUT` (`rc=-124` at `240s`, `242.50s`).
- `test/02_integration/compiler/cache/coherent_snapshot_cas_spec.spl`: `TIMEOUT` (`rc=-124` at `240s`, `241.32s`).
- **Reason kept `verification_pending`:** Windows CAS host authority / C reader pins are unsupported and native qualification remains pending.

## 2026-12-19 Verification Check (`rel100-p1vp-V4`, `linux_aarch64`, `84a3d6579e0`)

- **Verdict:** `verification_pending` (held).
- **`SEED_TIP` (`59dced1d2b11`) `--mode=interpreter`:**
  - `test/02_integration/compiler/cache/coherent_snapshot_cas_spec.spl`: `11 total, 11 passed, 0 failed` (`32.8s`).
  - `test/02_integration/compiler/cache/gateway_reader_pin_spec.spl`: `3 total, 3 passed, 0 failed` (`14.7s`).
  - `test/02_integration/compiler/cache/reader_pin_gc_guard_spec.spl`: `4 total, 4 passed, 0 failed` (`3.7s`).
  - `test/02_integration/compiler/cache/reverse_reference_coordinator_p5_spec.spl`: `TIMEOUT` at `300s` (`UNVERIFIED: child-timeout budget_ms=300000`).
- **Native C selfcheck (`clang-23`):**
  - `src/runtime/test/rt_cache_host_authority_v1_selfcheck.c`: `7 check group(s) passed` (`rc=0`).
- **Blockers:** `reverse_reference_coordinator_p5_spec.spl` requires compiled/native execution, and Windows `lane-3-win-verify` recorded a failing `reader_pin_gc_guard_spec.spl` receipt (`path_absolute.spl:22:8`).
