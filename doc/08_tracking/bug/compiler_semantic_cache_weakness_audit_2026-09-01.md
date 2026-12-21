# Compiler semantic cache weakness audit — 2026-09-01

Status: OPEN (P3) — 2026-12-19 w2b-reconcile: moved from blocked (no missing physical HW)

## Critical correctness gaps

1. `FileAstV1` has canonical codec kind 4, but `verified_cas_store.spl` currently
   admits only `source_blob`, `compile_snapshot`, and `public_summary`. The
   journal also names `semantic_read_set` and `native_object`, which the verified
   CAS cannot decode. No object kind may become an authoritative hit until its
   canonical envelope and semantic decoder are both admitted.
2. `freeze_compile_snapshot_v1` and `build_file_ast_v1` currently have no
   production compiler callers. Focused builders do not prove that compilation
   freezes source generations or reuses ASTs across worktrees.
3. Gateway reader pins and verified hits are still fail-closed. Catalog rows are
   projections and cannot authorize a hit without an opaque even-generation pin,
   descriptor-held object, verified envelope, and unchanged generation receipt.
4. The canonical system specification still contains seven
   `fail("unimplemented oracle")` helpers. Phase 2/3, daemon equivalence,
   virtual-source parity, startup closure, and performance acceptance therefore
   remain RED regardless of focused unit results.

## Performance gaps

1. `SummaryStoreV1.publish` checkpoints PureDatabase after every new row. A cold
   compile over many changed files can pay repeated serialization/fsync cost.
   Publish changed AST/summary rows in one bounded transaction and checkpoint
   once per compile generation.
2. `SummaryStoreV1.rows` queries every row in a snapshot and filters repository
   and directory in Simple. This is bounded only by snapshot size and can make
   virtual listing O(snapshot files). Add an exact indexed prefix/range query or
   a canonical directory projection without SQL wildcard ambiguity.
3. The startup capsule selector and +10% decision function exist, but the actual
   executable closure still imports broad compiler/CLI implementations. There is
   no measured compiler startup or bootstrap improvement until produced binary
   manifests and dispatch are changed.
4. The only retained reverse-reference speedup is the packaged JavaScript SPipe
   reference lane (CLI p95 -47.8%, MCP p95 -34.8%, RSS about -12.7%). It is not
   evidence for the pure-Simple compiler path.

## Lifecycle and portability gaps

1. Production idle constants are 10–12 seconds, while the positive idle test
   uses a scaled 100–120 ms interval. Run one real process timing check before
   release.
2. The daemon process owns lock/epoch/readiness logic alongside the general host
   receipt module. Prove they share one canonical record/lock protocol or merge
   ownership; two subtly different singleton authorities would be unsafe.
3. Rust Linux has the admitted daemon authority. Native C, Windows, and other
   hosts deliberately fail closed; cross-platform daemon operation is not done.
4. Virtual summary protocol tests pass 2/3. The installed-gateway ready path
   still fails under the current self-host runtime with `split` on nil.

## Release gates

- No authority until the kind/decoder matrix, reader pin/GC barrier, and
  production compiler wiring pass.
- No performance claim until paired executable measurements bind baseline and
  candidate revisions, cache identity, outputs, diagnostics, CPU, wall time,
  and peak/retained RSS.
- No completion claim until the RED system oracles are replaced and Phase 2/3
  fixed-point, tools, MCP/LSP, daemon failover, and real idle timing pass.

## Prior-art gap tracker addendum (audit base `2aeb4641c5b`)

<!-- codex-research -->

Status correction for the earlier audit: verified CAS now admits canonical
`file_ast` and `semantic_read_set` envelopes in addition to source/snapshot/
summary. `native_object` remains outside that store. This closes the first
audit's kind-matrix claim for the two frontend kinds, but not production wiring.

| ID | Severity/status | Concrete evidence | Required closure and falsifying test |
|---|---|---|---|
| CSG-001 native authority | **Release-critical, open** | `src/runtime/runtime_cache_host_authority_v1.c:11-19` returns `-1` for peer/lock/boot/epoch/readiness; lines 111-119 return `-1` for reader pins and GC epochs. No native-C definition exists for `rt_cache_daemon_serve_v1` or `rt_cache_daemon_route_v1`. Rust-seed providers are not default-tooling evidence. | Implement the Linux native-C provider while leaving unsupported hosts fail closed. Preserve descriptor-root binding, effective-UID peer authentication, private regular single-link lock/readiness files, kernel boot identity, fsync-before-publish monotonic epoch, nonce binding, opaque nonforgeable receipts, even/odd GC admission, pin expiry/renew/release, and a 250 ms one-retry fallback. Native-build `src/app/cache_daemon/main.spl`; run it as a real process; prove hostile/stale socket rejection, second-writer rejection, wrong UID/nonce/boot/epoch rejection, crash/restart epoch advance, pinned read during GC, expiry, direct-spool fallback, byte/diagnostic equivalence, and 10-12 s idle exit. Bounded lane: `src/runtime/runtime_cache_host_authority_v1.c`, one native daemon-process provider file plus runtime source registration, the two Simple host wrappers only if ABI correction is needed, and focused native integration specs. Do not port Windows in this lane; retain fail-closed behavior. |
| CSG-002 compiler cutover | **Critical, open** | `freeze_compile_snapshot_v1`, `build_semantic_read_set_v1`, `CacheGatewayAdapterV1`, and verified CAS publication have no compiler callers; references are definitions/tests. `action_key.spl:3` is explicitly compute-and-log only. | Wire one shadow lane through real resolver observation, frozen-byte parsing, semantic effect capture, canonical objects, and gateway lookup; compare outputs/diagnostics, then admit reads. Tests must mutate a selected file during capture, create a higher-priority missing import, change a declared and undeclared compile-time input, and demonstrate no successful receipt from a failed/uncacheable compile. |
| CSG-003 remote action poisoning | **Critical, open; keep remote non-authoritative** | `remote_client.spl:110-116` compares two claimed manifest digest fields without recomputing canonical manifest bytes. `receipt_digest` is never read. Lines 132-139 defer target/compiler/dependency/AOP/block validation, and no completing local publisher is present. | Canonically encode and hash the result manifest locally; verify namespace and exact action, compiler/schema/target, dependency/AOP/block roots, closure and sizes, plus an authenticated promotion receipt bound to manifest and trusted builder. Add adversarial tests for self-consistent claimed digest, swapped receipt, valid artifact under wrong action, missing output, oversized/decompression-bomb payload, and same-action/different-manifest quarantine. |
| CSG-004 Unicode/path identity | **High, open** | `PathSemanticsV1` names NFC, but `logical_source_path_valid_v1` checks only separators/components. `compile_snapshot_freezer.spl:91-95` uses `to_lower()` for folded identity. No host capture proves normalization, case sensitivity, symlink chain, mount/filesystem identity, or junction policy. | Introduce one host path-semantics receipt and canonical Unicode normalization/case-fold owner; reject normalization/case collisions and symlink/junction/root escapes before snapshot admission. Test composed/decomposed names, non-ASCII folds, case-only aliases, symlink swap, hard-link alias, mount replacement, and Windows junction/ADS/device spellings on supported hosts. |
| CSG-005 live direct-cache races | **High, open** | `frontend_parse_cache_key` does `file_exists` then path hashing; the compiler later reads separately. HIR repeats path hashing and manually hashes only five environment switches. An existing `SIMPLE_FRONTEND_CACHE_SCOPE` bypasses recomputation at `driver_source_pipeline_parsing.spl:236-240`. | Until CSG-002 lands, treat these caches as private bootstrap optimizations only. Replace caller-controlled scope override with a driver-owned identity receipt, or fail closed when externally set; freeze/hash/parse the same bytes. Test same-size/same-mtime rewrite, replace-after-hash, symlink swap, response/config input, locale/diagnostic env, provider change, and pre-set forged scope. |
| CSG-006 old CAS/index immutability | **High, open** | `cache_v2/cas_poisoning_and_truncation_spec.spl` records action overwrite and dangling artifact behavior. `result_manifest_put` checks `cas_has` before publication but not verified bytes; action/index publication uses check-then-move, so two writers can both observe absence and replacement semantics determine the winner. | Retire old action authority in favor of writer-epoch journal/CAS publication. Before any interim authority, use no-replace publication, verified complete closure, conflict quarantine, and crash-safe ordering. Race two distinct manifests under one action in separate processes and prove neither overwrites or becomes nondeterministically authoritative. |
| CSG-007 GC/read/publication race | **Critical before GC enablement, open** | Native reader-pin/GC ABIs fail closed. Old mark/sweep has no writer epoch and can move a CAS blob between blob publication and action mapping. `fast_gc.spl:210-221` moves victims to trash and deletes the whole trash directory at the end of the same sweep, contradicting the grace-period comment. Lease heartbeat increments `heartbeat_generation`, but reclaim uses original `created_at`, so a live process becomes stale after six hours despite heartbeats. | Enable GC only behind CSG-001 writer/reader epochs. Make publication and root journal atomic relative to GC admission; retain at least two generations; timestamp trash and delete only entries older than grace; bind lease reclaim to observed unchanged heartbeat generation plus liveness/boot identity. Kill/race tests must cover blob-before-mapping, mapping-before-checkpoint, read-open vs tombstone, heartbeat across timeout, PID reuse, and restart recovery. |
| CSG-008 cross-worktree proof | **High, open** | `coherent_snapshot_cas_spec.spl:167-177` stores the same envelope independently below `worktree-a` and `worktree-b`; equal digest is not a shared-cache hit. Live front-end/HIR cache roots are workspace-relative and HIR identity includes `canonical_path`. | Compile identical checkouts from two absolute roots against one admitted per-user cache and prove the second avoids parse/surface work while artifact bytes and remapped diagnostics match. Then vary a semantically path-bearing macro/debug setting and require a miss or correct normalized output. |
| CSG-009 compiler/provider identity | **High, open** | Snapshot/compiler/provider/toolchain digests are supplied DTO fields, not collected production receipts. `ActionKey` has compiler executable/source but not plugin/provider/tool identities. Native cache scope supports receipts but callers may use compiler-bound defaults. | One producer-manifest owner must hash compiler owners, live interpreted sources, grammar/schema, runtime ABI/bundle, optimizer, backend/plugin executable and configuration, link/archive tools, response files, and allowed env. Change each axis independently in a mutation matrix and require a miss; missing/unreadable identity must be uncacheable, never a shared fallback identity. |
| CSG-010 split daemon authority | **High, open** | Rust daemon process uses `.simple-cache-daemon-v1.lock`; Rust writer authority uses `.simple-cache-writer.lock`. Architecture already requires one exclusive writer, but no receipt binds the two locks/epochs. | Select one lock/epoch owner. If process admission and cache-writer admission remain separate capabilities, derive both from one root-bound epoch receipt and prove a second process cannot hold either authority concurrently. Add stale PID/socket/lock and crash-at-readiness tests. |

### Admission order

1. CSG-001 and CSG-010: native production authority and one writer epoch.
2. CSG-004 and CSG-009: trustworthy path and producer identities.
3. CSG-002: shadow-mode compiler cutover with full semantic-effect capture.
4. CSG-006 and CSG-007: no-replace publication and GC/read race closure.
5. CSG-003: remote read admission only after local action verification.
6. CSG-008: cross-worktree performance/equivalence evidence.

No semantic cache, daemon, remote-main, GC, or cross-worktree reuse claim is
release-admissible until its row's falsifying tests pass under the pure-Simple
self-hosted/native runtime rather than only the Rust seed or synthetic DTOs.

## 2026-11-11 addendum (lane ne4, batch p3-ne4-20261111)

Spot-re-verified the audit's load-bearing evidence against release/1.0.0
tip (fa6366ca8bf5, this worktree). Static verification only; no native
builds were run in this lane.

STALE evidence rows (claims no longer hold):

- "seven `fail(\"unimplemented oracle\")` helpers" (Critical gap 4):
  zero matches anywhere in `src/` now. The RED-oracle claim's cited
  mechanism is gone.
- CSG-010 evidence: neither `.simple-cache-daemon-v1.lock` nor
  `.simple-cache-writer.lock` exists in `src/` anymore. A unified
  `std.nogc_sync_mut.daemon_sdk.lock` module (try_acquire_daemon_lock /
  release_daemon_lock / is_daemon_running / read_daemon_pid /
  is_pid_alive) is the shared lock owner now. The split-authority
  *evidence* is stale; whether one epoch receipt binds admission is not
  re-proven here.
- CSG-001 partial: native-C `rt_cache_daemon_serve_v1` /
  `rt_cache_daemon_route_v1` now exist — a Linux implementation
  (descriptor-anchored socket, fsync-before-publish, flock) with a
  deliberate fail-closed `#else !__linux__` branch, i.e. exactly the
  "Linux provider, unsupported hosts fail closed" shape the row
  required. `runtime_cache_host_authority_v1.c` is now 1106 lines with a
  v3 namespace API, capability table, and `renameat2(RENAME_NOREPLACE)`
  no-replace publication (also CSG-006's core requirement) plus a
  Windows file-authority subset. The row's "no native-C definition"
  evidence is stale.
- CSG-002 partial: a `src/compiler/10.frontend/snapshot/` module now
  exists (compile_snapshot_freezer.spl + __init__), so the "no such
  owner" framing is stale — but see OPEN below.

OPEN evidence rows (verified still true):

- CSG-001 core: the v1 daemon-authority entry points
  (`rt_cache_host_authenticate_peer_v1`, `acquire_exclusive_lock_v1`,
  `boot_identity_v1`, `advance_writer_epoch_v1`,
  `publish/validate_readiness_v1`, `commit/read_journal_v1`,
  `release_daemon_receipt_v1`) still return -1 unconditionally at
  `runtime_cache_host_authority_v1.c:11-19`, with the header comment
  "Native-C daemon authority remains fail-closed until its canonical
  byte records and cryptographic corruption checks exactly match the
  Rust provider." The authority gate is still closed.
- CSG-002 core: `freeze_compile_snapshot_v1` /
  `compile_snapshot_freezer` still have no production compiler callers
  in `src/compiler/80.driver` or `src/compiler/10.frontend` outside the
  snapshot module itself.
- CSG-004: `compile_snapshot_freezer.spl:95,184` still folds identity
  with `to_lower()` under `PathSemanticsV1.CaseFoldedNfc` — no NFC
  normalization owner was added.
- CSG-007 core: `fast_gc.spl` `gc_delete_trash` still removes the whole
  trash directory (`gc_dir_remove_all_raw`) rather than per-entry age
  checks; HOWEVER the sweep now early-returns unless
  `reader_pin_gc_authoritative_delete_available()`, which is fail-closed
  while CSG-001 is, so the hazard is latent, not active — matching this
  audit's own admission order.

Verdict: audit remains substantively OPEN — its release gates (native
daemon authority, compiler cutover wiring, trustworthy path identity)
are still unmet — but ~half of its cited evidence is stale and should
be re-based before the next admission-order review. This lane updated
the tracker only; the remaining work is cache-lane scope.

## Addendum 2026-11-13 — lane p3-comp1 (worktree p3comp1-wt, branch work/p3-compiler-p1-20261113)

Concurs with lane ne4's 2026-11-11 addendum: several evidence rows are STALE
at tip (zero "unimplemented oracle" helpers remain), and the surviving cache
weaknesses are design/owner-level items, not bounded defects. No independent
re-verification in this lane; disposition stands.

## 2026-12-11 re-verification (lane sub4-remaining, `release/1.0.0` at `fd1e1692036`)

This pass was static only: source greps and reads, with no native build and no
spec run. Each item below is marked verified or not re-verified. Status stays
**open**, because the release gates (CSG-001 authority, CSG-002 compiler
cutover, CSG-004 path identity) are still unmet. No code was changed.

| Item | 2026-12-11 status | Evidence at `fd1e1692036` |
|---|---|---|
| Critical gap 1 (CAS kinds) | verified, partly closed | `verified_cas_store.spl:118-122` admits `source_blob`, `compile_snapshot`, `public_summary`, `file_ast` and `semantic_read_set`. `native_object` is still not admitted. |
| Critical gap 2 / CSG-002 (compiler cutover) | verified **open** | Outside `10.frontend/snapshot/` and `cache_artifact/`, `freeze_compile_snapshot_v1`, `build_semantic_read_set_v1` and `build_file_ast_v1` are referenced only from `80.driver/cache/semantic_cache_manager_v1.spl`. No `.spl` in `src/` imports `semantic_cache_manager_v1` or `cache_reader_v1`, so nothing reaches them from a driver entry. |
| Critical gap 4 (RED oracles) | verified stale | There is no `unimplemented oracle` in `src/**/*.spl` or `test/`. The only hits are Rust BDD self-tests (`interpreter_call/bdd.rs:3245-3263`). |
| CSG-001 (native authority) | verified **open** | `runtime_cache_host_authority_v1.c:12-20` still `return -1` for authenticate_peer, exclusive_lock, boot_identity, writer_epoch, readiness publish/validate, mutation_scope, and journal commit/read. The Linux serve/route provider exists, as the 11-11 addendum says. |
| CSG-003 (remote poisoning) | verified, partly closed | `remote_client.spl:175-178` now recomputes the canonical manifest digest locally (`remote_result_manifest_digest_v1`) and bounds artifact sizes. Still open: `receipt_digest` (line 50) is never read, and step 7 (target/schema/dependency/AOP/block roots, lines 195-202) is still deferred to the local publisher. Keep remote non-authoritative. |
| CSG-004 (Unicode/path) | verified **open** | `compile_snapshot_freezer.spl:95,184` still folds with `to_lower()` under `CaseFoldedNfc`, and no NFC owner exists. |
| CSG-005 (direct-cache scope) | verified **open** | `driver_source_parse_support.spl:343` still keeps an inherited non-empty `SIMPLE_FRONTEND_CACHE_SCOPE`, and `frontend_parse_cache.spl:104` uses it as published. A pre-set forged scope is honoured. |
| CSG-006 (old CAS publication) | verified **open** | `cas_store.spl:350,412` still publish by tmp-then-`cas_file_move_raw`, which is replace semantics. |
| CSG-007 (GC races) | verified, partly stale | The lease half is **stale**: `lease_is_reclaimable` (`lease/lease.spl:181`) now decides on PID liveness, not on `created_at`, so a live heartbeating process is never reclaimed. Still open but latent: (a) PID reuse is not bound to boot identity; (b) `fast_gc.spl` `gc_delete_trash` removes the whole trash dir with no per-entry grace. The trash names already carry a `{pid}-{micros}-{seq}` stamp (`mark_sweep.spl:86`), so a per-entry grace by stamp is possible. But no trash-grace value exists in `CacheLimits` or the docs, so choosing it is a design call, not a localized fix. Both stay unreachable while `reader_pin_gc_authoritative_delete_available()` returns `false` (`reader_pin_gc_guard.spl:108`; `gc_fast_sweep` and `mark_sweep` early-return). |
| CSG-008 (cross-worktree) | not re-verified | — |
| CSG-009 (producer identity) | not re-verified | — |
| CSG-010 (split authority) | verified, **11-11 addendum corrected** | That addendum said neither lock name exists in `src/`. That is wrong at this tip. The split is the writer lock against the daemon lock: the Rust writer authority uses `.simple-cache-writer.lock` (`cache_daemon_host_authority_v1.rs:17`), while the daemon process lock `.simple-cache-daemon-v1.lock` is used both by the Rust daemon process (`cache_daemon_process_v1.rs:25`) and by the C provider (`runtime_cache_host_authority_v1.c:717`). Two lock names, with no shown binding receipt, so the item is open. |
| Perf 1 (checkpoint per row) | verified **open** | `summary_store_v1.spl:235,301` checkpoints after each insert. |
| Perf 2 (rows filters in Simple) | verified **open** | `summary_store_v1.spl:266-274` selects every row of the snapshot, then filters repository and directory in Simple. |
| Perf 3-4, lifecycle 1-4 | not re-verified | — |

### Decided: per-entry trash grace for CSG-007 (Fable, 2026-12-11; record only, no code yet)

`gc_delete_trash` must stop removing the whole trash directory. It must delete
only entries older than a per-entry grace:

- **Grace:** 60 minutes per entry, configured as `trash_grace_minutes` in
  `gc.limits` / `CacheLimits`.
- **Age source:** the `{pid}-{micros}-{seq}` stamp that `move_to_trash`
  (`mark_sweep.spl:86`) writes into each entry name, never the entry's mtime,
  because a rename preserves mtime.
- **Unparsable stamp:** the entry is kept on ordinary sweeps and is reaped only
  after `quarantine_days`.
- **Ordering:** this must land **before**
  `reader_pin_gc_authoritative_delete_available()`
  (`reader_pin_gc_guard.spl:108`) is ever flipped to `true`.

## 2026-12-20 addendum (`rel100-bug-lane-2`, fix `be86946790efea8e69d18206ef0a3103743d62a1`)

Status remains **open** (CSG-001/002/003/004/005/006/008/009/010 still open).
Linked TODO: `#1314`.

Fixed in this lane (verified on `linux_aarch64`, Dec-16 `bin/local/simple`
`sha256:8fa24ec3f70f7103e1b59f238edf6d55e88568f2faa5bcbda5d64ee35d58eb11`,
`--mode=interpreter`):

- **CSG-007 per-entry trash grace:** Added `DEFAULT_TRASH_GRACE_MINUTES = 60`
  and `CacheLimits.trash_grace_minutes` (`cache_limits.spl`),
  `format_trash_entry_stamp` / `parse_trash_entry_micros` and `_mark_norm_path`
  normalization fix (`mark_sweep.spl`), and `gc_delete_trash_at` /
  `gc_delete_trash` aging strictly by embedded `{pid}-{micros}-{seq}` stamp
  (`fast_gc.spl`; unparsable stamps survive until `quarantine_days`).
  `reader_pin_gc_authoritative_delete_available()` remains `false`.
- **Perf 1 (checkpoint per row):** Added `SummaryStoreV1.publish_batch` with
  pre-validation, intra-batch and existing-row immutable conflict rejection,
  and a single checkpoint per generation batch (`summary_store_v1.spl`).
- **Perf 2 (`rows` filters in Simple):** Added primary-key directory
  projection table `summary_directory_projection_v1` (PureDatabase PK lookup
  `examined == 1`), maintained on `publish_batch` and `cleanup_stale` with
  legacy row backfill in `_init`.
- **Unit verification:** `summary_store_v1_spec` 9/9,
  `summary_store_byte_paging_spec` 4/4, `summary_store_unicode_path_spec` 4/4,
  `summary_store_utf8_page_boundary_spec` 3/3, `cache_v2/gc_spec` 13/13,
  `cache_v2_lease_gc_regression_spec` 7/7, `mark_sweep_index_contract_spec` 1/1.
- **Pre-existing unrelated failures observed:**
  `fast_gc_trash_move_roundtrip_spec` 0/1 (early-returns while
  `reader_pin_gc_authoritative_delete_available()` is `false`) and
  `fast_gc_candidate_order_contract_spec` 0/1 (source-text drift on
  `modified_time` and `protected_paths.contains_key`).

## 2026-12-20 addendum (Lane 3 — `work/rel100-cplan-tooling-cache-20261220`)

Closed the remaining pure-Simple semantic decoder / kind-7 `native_object` /
CSG-004 NFC path-identity correctness gaps (verified on `linux_aarch64`,
`bin/local/simple`
`sha256:8fa24ec3f70f7103e1b59f238edf6d55e88568f2faa5bcbda5d64ee35d58eb11`):

- **Critical Correctness Gap 1 (semantic decoders & `native_object` kind 7):**
  - Hardened `canonical_file_ast_decode_v1` (`canonical_file_ast_decode_bounded_v1`),
    `canonical_semantic_read_set_decode_v1` (`canonical_semantic_read_set_decode_bounded_v1`),
    and `canonical_public_summary_decode_v1` (`canonical_public_summary_decode_bounded_v1`)
    in `src/compiler/00.common/cache_contract/canonical_cache_codec_v1.spl` to
    enforce explicit payload/item/text bounds and exact canonical wire-byte
    equality (`encode(decoded) == bytes`), rejecting unsorted or duplicate wire
    entries fail-closed instead of silently re-sorting during payload validation.
  - Added canonical Kind ID 7 `NativeObjectEnvelopeV1` codec
    (`canonical_cache_kind_native_object_v1() == 7`,
    `canonical_native_object_encode_v1`,
    `canonical_native_object_decode_bounded_v1`,
    `canonical_native_object_decode_v1`,
    `canonical_native_object_digest_v1`) binding `scope_digest`,
    `action_digest`, `producer_receipt_digest`, `object_format`
    (`elf`/`macho`/`coff`/`wasm` with binary magic-header verification), and
    `object_digest == sha256(object_bytes)`.
  - Completed `verified_kind_object_view_v1` dependency extraction across
    `"public_summary"`, `"file_ast"`, `"semantic_read_set"`, and
    `"native_object"`.
  - Added `verified_cas_semantic_kind_admitted_v1`,
    `verified_cas_semantic_digest_v1`, and
    `verified_cas_verify_semantic_bytes_v1` in
    `src/compiler/80.driver/cache/cas/verified_cas_kind_registry_v1.spl` and
    `verified_cas_put_semantic_v1`, `verified_cas_get_semantic_v1`,
    `verified_cas_put_native_object_v1`, `verified_cas_get_native_object_v1`,
    and `verified_cas_native_object_path_v1` in
    `src/compiler/80.driver/cache/cas/verified_cas_store.spl` (preserving the
    13-kind host SFFI registry parity, supporting full 32 MiB
    `VERIFIED_CAS_MAX_ENVELOPE_BYTES_V1` readback via
    `read_only_file_view_open_v1` + `_cas_buffered_read_slice_v1`, enforcing
    per-level `dir_is_real_no_follow` creation and `file_create_exclusive` temp
    staging, and rejecting synthetic unverified envelopes, symlinked object
    hierarchies, and tampered disk objects fail-closed).
- **CSG-004 (Unicode NFC & `CaseFoldedNfc` path identity):**
  - Added `logical_source_path_nfc_utf8_valid_v1` and
    `logical_source_path_case_fold_nfc_v1` in
    `src/compiler/00.common/cache_contract/snapshot_contract_v1.spl`,
    integrating `cache_path_policy_v1` (Windows ADS/device/trim-alias rejection),
    strict RFC 3629 UTF-8 scalar decoding, decomposed NFD combining-mark /
    Hangul-Jamo / NFC-singleton rejection, and non-ASCII Latin-1 / Latin-Ext-A /
    Greek / Cyrillic case folding, and wired `compile_snapshot_freezer.spl`
    (`_path_key` and `_witnesses_match_sources`) through
    `logical_source_path_case_fold_nfc_v1`.
- **Unit verification:** `verified_cas_semantic_decoders_spec` 6/6 PASS,
  `verified_cas_kind_registry_v1_spec` 7/7 PASS,
  `rev02_frozen_file_ast_codec_spec` 5/5 PASS,
  `coherent_snapshot_cas_spec` 11/11 PASS.
- **Audit status:** Remains `open` because CSG-001 native-C daemon v1 authority
  (`src/runtime/runtime_cache_host_authority_v1.c`), CSG-002 production driver
  cutover, and CSG-003/005/006/008/009/010 remain open.
