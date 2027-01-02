# driver_cache Layer Expert

## Role

Own layer-specific process knowledge for the driver's cache layer
(`src/compiler/80.driver/cache/`). This layer owns build artifact identity
(SHA-256 action keys and CAS blobs; BLAKE3-256 package TLDR interface/action
archive keys), content-addressed storage, the workspace/machine/remote
tier router, storage quota and garbage collection, and remote-main promotion
policy.

**It decides what may be REUSED instead of recomputed. A false hit here is
silent miscompilation; a false miss is only wasted time.** Every ambiguity in
this layer resolves toward recomputation.

## Pipeline Links

- [verify skill](../../../../.claude/skills/verify/SKILL.md)
- [impl skill](../../../../.claude/skills/impl.md)

## Layer Links

- Identity/encoder: [src/compiler/80.driver/cache/action_key.spl](../../../../src/compiler/80.driver/cache/action_key.spl)
  — the ONE canonical encoder. Every digest in this layer routes through its
  `canon_str`/`canon_nat`/`canon_field`/`canon_seq` helpers.
- CAS + result manifests: [src/compiler/80.driver/cache/cas_store.spl](../../../../src/compiler/80.driver/cache/cas_store.spl)
- Tier router: [src/compiler/80.driver/cache/tier_router/tier_router.spl](../../../../src/compiler/80.driver/cache/tier_router/tier_router.spl)
- Action index: [src/compiler/80.driver/cache/action_index/action_index.spl](../../../../src/compiler/80.driver/cache/action_index/action_index.spl)
- GC / leases / limits: `src/compiler/80.driver/cache/{gc,lease,metadata}/`
- Promotion / remote policy: `src/compiler/80.driver/cache/{promotion,remote}/`
- Frozen schema: [src/compiler/80.driver/cache/schema/cache_protocol.sdn](../../../../src/compiler/80.driver/cache/schema/cache_protocol.sdn)
- Formal model: `src/verification/cache_protocol/` (imports the frozen
  `cache_identity` v1 project; does not re-declare it)

- Aspect TLDR sections (aspect plan AW-1/AW-2): `aspect-decl|` codec
  `src/compiler/00.common/cache_contract/aspect_decl_section_v1.spl`, `join-point|` codec and
  `JoinPointFactV2` in `cache_contract/join_point_section_v2.spl`, writers in
  `src/compiler/80.driver/cache/aspect_tldr_section_writer_v1.spl`. Sections are byte-framed and
  sealed; a decode is `ok`, `miss` or `reject`, never partial. The writers are not yet called by
  TLDR publication (it runs before typed HIR).

Feature wikis: [cache_identity](../../feature_expert/cache_identity/skill.md),
[cache_tiering](../../feature_expert/cache_tiering/skill.md),
[interface_compat](../../feature_expert/interface_compat/skill.md).

## Layer rules

1. **One hash scheme.** Never add a second encoder or a second CAS. The schema
   freeze (`doc/03_plan/compiler/cache/c0_schema_freeze_2026-08-09.md`) fixes 20
   canonical positions; positions 1–14 are byte-identical to v1 and already
   proven. A rename, reorder, or removal is a `schema_version` bump, not a patch.
   The digest function is part of the key: `package_tldr_interface_key_v1` and
   `package_tldr_action_key_v1` hash with BLAKE3-256 under the `/v2` domain tags
   (2026-10-18). The frontend private parse (`.fpc`) key is XXH3-128 through the
   `rt_xxh3_128_text` accelerator (2026-10-19), and the M2->M3 `.fpc` binding
   re-derives it with `frontend_parse_cache_key`, never the build cache's SHA-256
   `content_hash`. `cas_put`/`cas_get` and HIR body digests stay on SHA-256 (64
   hex is pinned there; switching needs a schema bump, not just the accelerator).
2. **Exact-key lookup only.** No prefix, restore-key, nearest-branch, or
   timestamp fallback may return a compiler artifact.
3. **Git identity is admission, never identity.** Branch, commit, PR number, and
   CI run belong in `PromotionReceipt`, never in `ActionDigest` — putting them in
   the key destroys cross-branch sharing and proves nothing.
4. **Publish an action mapping only after the full artifact closure exists.**
   The crash window between "blob written" and "mapping published" is the bug
   this ordering exists to prevent.
5. **Adding a KEY field requires a matching visibility theorem.** The formal gate
   compares semantic field count against generated theorem count and FAILS when
   they diverge. Do not add a field and defer the proof.
6. **Developer machines never write remote-main.** There is deliberately no flag
   or env var that can flip it; keep it that way.
7. **A cache that cannot store is a slow build, never a failed one (2026-12-04).**
   An HIR publication is retried once at the write; a persistent refusal stays
   `io-write` with `io_class=codec|native`, and a shard worker finishes the
   module PASS+UNCACHED (`hir_shard_store_refusal_note_v1`). Do not reintroduce
   a fatal branch on `hir_cache_last_refusal_is_io_v1()`: one refusal cancelled
   the whole P4 HIR pool (1705 BLOCKED). The refusal reason is per store
   (`_hir_cache_store_reason`, reset at every store entry); never classify a
   store by `_hir_cache_last_reason`. **Trap:** `strace -f` cannot run HIR
   sharding — workers `PTRACE_TRACEME` and exit 127 when already traced.
   A native refusal now carries the writer step and errno
   (`file_atomic_write_last_error_code()` read straight after the refusal and
   kept as an i64; decode with `file_atomic_write_error_text` only when
   printing, never store the text across the store scratch scope).
   See `doc/08_tracking/bug/hir_shard_cache_publication_io_refusal_2026-12-04.md`.
8. **Diagnostics go to stderr.** The cache layer runs inside the user's
   `simple run`, so a `print` here lands in the program's stdout. The
   `[tldr-fallback]` notes (`tldr_summary_v1.spl`, `driver_tldr_import_route_v1.spl`,
   `driver_unit_tldr_imports_v1.spl`) use `eprint` from
   `std.nogc_sync_mut.io.process_ops`, like the `[ir-shm]` notes; a Stage 2
   printed 37 of them ahead of a script's own output before this (2026-12-09).
   Pinned by `test/01_unit/compiler/driver/tldr_fallback_note_stderr_spec.spl`.
   See `doc/08_tracking/bug/tldr_fallback_note_prints_to_stdout_2026-12-09.md`.

## Verification for this layer

```bash
bin/simple test test/01_unit/compiler/cache_v2/tier_router_spec.spl
bin/simple test test/01_unit/compiler/cache_v2/gc_spec.spl
bin/simple test test/01_unit/compiler/cache_v2/promotion_spec.spl
sh scripts/check/check-cache-protocol-formal.shs     # PASS/FAIL/ERROR on last line
```

Guard verdicts are the LAST line of stdout, and the exit code is authoritative:
0 = PASS, 1 = FAIL, 2 = ERROR (nothing checked). **Capture before inspecting** —
`sh guard.shs | tail -1; echo $?` reports `tail`'s status and has already produced
a false "the gate fails open" reading in review.

Sabotage-probe every behavioural change in this layer. A cache test that cannot
fail proves nothing, because the failure mode is silent: wrong bytes served
confidently, or live data deleted while all tests stay green.

## Status caveat

The live cache is still `.build_cache.sdn` + `.build/mir_cache/` — legacy makes
every decision. The only reachable v2 path is **shadow mode**
(`src/compiler/80.driver/cache/integration/shadow_mode.spl`, opt-in
`SIMPLE_CACHE_V2_SHADOW=1`, hooked in `driver_build/incremental.spl`): it
compares, never decides. Its ActionKey is coarser than the frozen 15-field
intent (empty target/cfg/witness fields) — safe only because shadow output is
advisory; do NOT promote shadow to authoritative before real interface digests
populate the key. Shadow sees recompiled modules only (legacy hits bypass it).
C5 block cache (`cache/block/`) and the C9 gateway (`src/app/cache_gateway/`)
exist but have no consumers.
Gateway quota (`quota.spl`) uses `admission_check_bytes` from
`cache/gc/admission.spl`. The gateway still authenticates nobody, so it accepts
no write: it uses local stubs that refuse, not the existing
`cache/remote/namespace_policy` and `remote_client`. Nothing loads tier limits
from configuration, and branch entries only get an expiry time: neither the
gateway nor the GC removes them yet.

- 2026-10-25: landed cache protocol: `.spab` (opt-in `SIMPLE_FRONTEND_SPAB=1`), DigestV1 (unknown algo = miss, at most 3 per side), GuardIdV1, single-flight, usage ledger, reference-aware eviction, Lean gates `check-cache-protocol-formal.shs` / `check-cache-formal-source-binding.shs`. See `doc/07_guide/tooling/bootstrap_options.md`.
- 2026-10-25: Per-file src to obj is the DEFAULT (#4525 compiler, #4542 guide, scripts PR 2026-10-25): each module lowers to its own `aot-<hash>.o` in the per-module object cache under `SIMPLE_NATIVE_BUILD_CACHE_DIR`, codegen fans out over `SIMPLE_NATIVE_BUILD_THREADS` (scripts: host.sdn `max_build_jobs`), then all objects link into one binary. Stage 3 scripts pass `SIMPLE_BOOTSTRAP=` empty so the bootstrap_fixed shortcut is not forced; `SIMPLE_BOOTSTRAP_WHOLE_PROGRAM=1` opts back into the whole-program lane (hashed into the Stage 3 args). First-object proof: 9-module closure, 9 objects, first at 160 s, last at 174 s, binary runs. Object cache: `driver_aot_native_output.spl` (`driver_native_build_cache_dir`, scope dir + `build_cache.sdn`).
- Superseded 2026-10-25; default updated 2026-10-26: `.spab` is the DEFAULT parse-cache store (#4582, #4589 zero-copy hit); `SIMPLE_FRONTEND_SPAB=0` opts out (`src/compiler/10.frontend/frontend_spab_cache_v1.spl:11,40`). The true per-file `--file-worker` pipeline (#4576 #4584 #4585 #4588 #4594 #4575 #4580 #4597 #4598 #4603) is selected by default when `SIMPLE_FILE_WORKERS` is unset (`NATIVE_PER_FILE_PIPELINE_DEFAULT_V1 = "1"`); `SIMPLE_FILE_WORKERS=0` opts out. `SIMPLE_BOOTSTRAP_WHOLE_PROGRAM=1` keeps the whole-program route. No native overlap receipt exists yet, so the shared default is not qualification evidence. Contract: `doc/05_design/compiler/incremental_build/true_per_file_pipeline_v1.md`.

- Latest user override, 2026-10-26: the earlier PR #4865 enablement above is historical. Source default `NATIVE_PER_FILE_PIPELINE_DEFAULT_V1 = "0"` leaves the true file-worker pool off when unset; `SIMPLE_FILE_WORKERS=1` explicitly opts in. `SIMPLE_BOOTSTRAP_WHOLE_PROGRAM=1` retains precedence. Land this default adjustment without new runtime verification as requested; native overlap and full Phase 3 qualification remain pending.

- 2026-11-28: generic instance provider contract (plan S3-F1) landed as data only: `generic-template-section/v3` (template entries plus their open needs) in `src/compiler/00.common/cache_contract/`. Nothing in `80.driver` reads or writes it yet. See `../../feature_expert/generic_instance_tldr/skill.md`.

- 2026-11-29: producer/frontend identity binds the loaded `libsimple*.so` closure of a dynlib compiler (`<exe>+dynlibs:<digest>`; fail closed on unreadable/deleted mappings). See `../../feature_expert/cache_identity/skill.md`.
- 2026-11-28: generic instance consumer contract (plan S3-F2) landed as data only: the `needed-instance|` companion section in `src/compiler/00.common/cache_contract/needed_instance_v1.spl` and its producer in `src/compiler/30.types/generic_subst/generic_concrete_view_v1.spl`. Nothing in `80.driver` reads or writes it yet; rows carry template module, symbol and roots so a cache hit can replay its requests (S3-F3).
- 2026-12-08: HIR cache hits:
  - Entries are read as scope-owned text (`rt_file_read_regular_no_follow_bounded`;
    `rt_file_read_text` is never freed).
  - Decoded texts are shared across entries (`hir_decode_share_arm_v1` /
    `hir_decode_share_commit_v1`, `SIMPLE_HIR_DECODE_SHARE=0` to disable).
  - The `[hir-cache]` summary ends with `shared_text_hits=` and
    `shared_texts=`.
  - See `../../feature_expert/memory_infra/skill.md`.
- 2026-12-12: interpret SMF cache identity compares EFFECTIVE triples
  (`smf_effective_target_triple_v1`: `""` = host) so a default watcher row
  admits; rows/options hashes keep `""`. One validated row writer
  (`smf_record_validated_row_v1` in `watcher_client.spl`). Product writer
  liveness is still open. See `../compiler_driver/skill.md`
  § "Interpret SMF cache: effective target triple".

## Simple Cache Server 4-Set Gateway Policy (2027-01-01)

Landed in **PR #22861** (`c30f4eb5c35c`, `release/1.0.0`; workflows/scripts synced to `main` via PR #22870):

- **Hardened gateway (`src/app/cache_gateway/{gateway,sets,publish,request,main}.spl`):** Replaced the earlier unavailable-helper refusal stubs with real `namespace_policy` auditing, `promotion_receipt`/`promotion_gate` Mode A publishing, constant-time digest authentication, and branch TTL read-expiry/pruning.
- **4 retained logical sets (`sets.spl`):** `main_1` / `main_2` (current/previous main generations) and `release_1` / `release_2` (current/previous release generations) with atomic pointer swap, verified rollback, active-reader lease protection, and fail-closed GC.
- **Workflows & scripts:** `scripts/ci/cache-{preflight,publish-main,promote}.shs`, `.github/workflows/cache-main-writer.yml`, and `.github/workflows/cache-branch-ci.yml` (`cache-preflight-selftest` 18/18, `cache-4sets-selftest` 14/14, `rc76` `compile` 132/132 clean).
- **Live-write boundary:** GitHub repo secrets `CACHE_GATEWAY_URL`, `CACHE_GATEWAY_TOKEN_ID`, `CACHE_GATEWAY_SECRET`, `CACHE_GATEWAY_ROOT`, `PROMOTION_SIGNING_KEY`, and variable `CACHE_APPROVED_WORKFLOW_DIGEST` are not yet provisioned (reported by `scripts/ci/check-gh-ci-readiness.shs`). Until provisioned, remote writes stay gated off and jobs fall back to local/Actions cache.
