# Feature Expert: Cache Identity (Option-C global cache)

## What this is
The identity/digest layer for the global content-addressed cache: SHA-256
ActionKey canonical encoder, hybrid file-stamp index (C fast path / A strict
mode), and disk CAS primitives. Phase 1 = compute-and-log only; NOT wired into
any load path yet.

## Source of truth
- Audit: `doc/01_research/compiler/cache/global_content_addressed_cache_audit_2026-07-24.md`
- Plan: `doc/03_plan/compiler/cache/global_cas_interpreter_cache_option_c_plan_2026-07-24.md`
- **Formal model (normative):** `src/verification/cache_identity/src/CacheIdentity/Model.lean`
  — the `.spl` encoder mirrors it field-for-field; divergence is a defect.
  Theorems: injectivity core (`encode_eq_iff_canon`), field-completeness,
  `no_false_hit`, `stamp_fast_eq_strict` (C≡A bridge). Gate:
  `scripts/check/check-cache-identity-formal-proofs.shs`.

## Code map
| File | Role |
|---|---|
| `src/compiler/80.driver/cache/action_key.spl` | ActionKey (15 fields), canonical length-prefixed encoder, `action_key_digest`, `interface_digest_of`, `resolution_witness_digest` (probes ORDERED — order is semantic) |
| `src/compiler/80.driver/cache/file_stamp.spl` | FileStamp/StampIndex; `file_sha_via_stamp(strict)` = C fast path vs A rehash+divergence recording; torn-read guard (stat→hash→stat, retry once) |
| `src/compiler/80.driver/cache/cas_store.spl` | Disk CAS `<root>/cas/sha256/ab/…`; verify-before-serve, quarantine on mismatch; action manifests refuse mislabeled keys; VERSION schema stamp |
| `src/compiler/80.driver/cache/compile_options_hash.spl` | Combined hash = sha256-prefix i64 over canonical sorted length-prefixed encoding (was rt_hash_text); zero-hash never accepted (`smf_cache.validated_smf_load`) — mismatch = plain miss → rebuild |
| `src/compiler/10.frontend/core/interpreter/load_session_cache.spl` | `lsc_invalidate_module` now also evicts target (`module|` prefix) + freshness entries |

Specs: `test/01_unit/compiler/cache/{action_key,file_stamp,cas_store,compile_options_hash}_spec.spl`,
`test/01_unit/compiler/interpreter/load_session_cache_spec.spl`.

## Landmines
- Text `<` on native backend lowers to pointer compare — encoder uses explicit
  byte-wise compare (`action_key_text_lt`); keep it that way.
- `[text].sort()` is a seed no-op — explicit sorts only.
- Changing ANY encoding detail changes every digest: the golden-digest test in
  `action_key_spec.spl` will fail — that is the point; never "fix" it by
  updating the golden without bumping the domain string version.
- mtime granularity is whole seconds (`rt_file_stat`): same-size same-second
  rewrite is the stamp ceiling; strict mode (A) exists to catch it.

## Next phases (plan §2.2)
2: process-global immutable cache behind flag + shadow strict compare;
3: wire CAS write-through; 4: ArtifactId resolver; 5: SMF manifests;
6: interpreter realization from cached plan; 7: retire path-keyed caches.

## Font cache identity is now scalar-projected (2026-07-26)

`FontRasterizer.cache_identity_snapshot() -> (i64, text)` was removed: the
tuple return arrives corrupt on freestanding lanes. Use
`cache_identity_generation() -> i64` and the guarded `cache_identity() ->
text` — each carries the full generation double-check inline; callers
needing pairing re-read the generation after (the atlas producer does).
The double-read staleness guarantee is preserved per projection, not per
pair. See `doc/07_guide/compiler/backends/freestanding_safe_channels.md`.

- 2026-10-25: persisted digests are algorithm-tagged `DigestV1` (unknown tag = miss); live key declarations are pinned by `scripts/check/check-cache-formal-source-binding.shs`. See `doc/07_guide/tooling/bootstrap_options.md`.

## Incremental TLDR freshness scope (2026-11-06)

Freshness authority is the content digest only (design rule 4). For 1.0.0 the
TLDR/SCV feature is reduced to: complete-inventory TLDR verifier, local
immutable receipt (temp + atomic rename, optional `refs/notes/simple-tldr`
adapter), byte-reconciled validated change, post-build pending/settled records,
`simple tldr status/history`. Edit-event stores (SMET, SourceMetaStoreV1, WAL,
editor adapters, SCV metadata v2) are NOT-NEEDED — see
`doc/03_plan/compiler/incremental_build_tldr_scv_implementation_2026-10-10.md`
§ "Stale-feature review — 2026-11-06".

## PostBuildCoordinatorV1 (2026-11-06)

`src/compiler/80.driver/cache/postbuild_coordinator_v1.spl`: per-build pending vs
settled state for `binary` (ready|failed), `tldr` (verified|stale|failed) and
`tests` (passed|failed|not_requested), keyed by generation = the frozen source
inventory digest (`SIMPLE_SCV_SOURCE_INVENTORY_DIGEST`). One immutable SDN per
kind at `<machine_cache_root>/postbuild/<generation>/<kind>.sdn` (temp + atomic
rename; absent = pending; a settled file is never replaced; a wrong-generation
job is refused and a foreign-generation file is ignored). Kinds are separate
files, so a late TLDR/test failure leaves binary=ready.
`postbuild_wait_required_v1(root, generation, tier)` (tiers binary | verified |
full) is the qualification gate. Callers: `native_build_main.spl`
(`native_build_record_postbuild_v1`, after the worker publishes or fails) and
`tldr_entry.spl` (`status` / `--receipt`). Spec:
`test/01_unit/compiler/driver/postbuild_coordinator_v1_spec.spl`.

## Dynlib compiler closure in the producer identity (2026-11-29)
- A `--link-mode=dynlib` compiler is a thin exe plus `$ORIGIN` `libsimple-*.so`;
  the exe hash alone does not name its code. `native_build_dynlib_closure_term_v1`
  (`src/compiler/80.driver/driver_build/incremental.spl`) folds the sha256 of the
  MAPPED `libsimple*` libraries (`/proc/self/maps`) into the composed producer and
  frontend identity as `<exe>+dynlibs:<digest>`; empty closure = old string.
- Landmine: raw `native_build_compiler_executable_hash()` is compared with external
  receipts (ABI admission, runtime/std authority, parser-qualification parent);
  never fold the closure into it. Audit table:
  `doc/08_tracking/bug/dynlib_compiler_cache_identity_ignores_loaded_so_2026-11-29.md`.
