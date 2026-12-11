# Handover — Spy Sessions, LLVM-Free Sanitizers, Dynloadable SKLEE, Highly-Dynloadable Codegen (Tracks 0–3)

- **Date:** 2026-12-11
- **Branch:** `work/spy-sanitizers-carbon-plan-20261211`
- **Base:** `origin/release/1.0.0` @ `ad7d1d4586e`, with `17256b3ca7c` merged in before landing (only `carbon_lib_packs.sdn` conflicted)
- **Plan:** [spy_sessions_and_sanitizers_carbon_review_replan_2026-12-11.md](../../03_plan/release/1.0.0/spy_sessions_and_sanitizers_carbon_review_replan_2026-12-11.md) — read § 5 "Landing Status" first
- **Evidence:** [spy_sessions_and_sanitizers_native_qualification_2026-12-11.md](../evidence/spy_sessions_and_sanitizers_native_qualification_2026-12-11.md)

This handover was first written by the implementing session and then corrected
by the landing session after an independent review of the diff. The first
version reported every track "Done" and every binary "All PASS"; neither
survived the review. What follows is the corrected state.

## 1. What lands

| Area | State |
|---|---|
| 4 decision reports (`simple_00..03_*.md`), research / requirements / NFR / arch / design / TUI / GUI / sys-test / agent-task docs | Landed |
| Track 0 Spy contract, evidence codec, CAS control, interpreter dispatch, loader switch, CLI | Landed — see open items in § 3 |
| Track 1 engines: object directory, MSan two-plane, TSan FastTrack, LSan reachability | Landed as additive `_v1` modules, not wired into the cooperative facades |
| Track 1 refcounted `mem_tracker` lease, UBSan checked-arithmetic fixes, LSan in `san_enable_all` | Landed |
| Track 1 **pack inversion (WP-1A / SPY-C2)** and ASan / LSan defect fixes (part of SPY-C3) | **Not landed — deferred** (§ 2) |
| Track 2 SKLEE (lazy dynload provider, strict SDN, QF_BV, witness codec, replay) | Landed |
| Track 3 codegen (host-default static, everything else dynload, stub-ELF reject, verifier, PC map) | Landed |
| 12 SPipe spec + manual pairs | Landed. The `scan=100 gate=100` figures are documentation-shape scores, **not execution results** |

## 2. What the landing review changed

1. **Cooperative sanitizer facades restored.** The first implementation
   rewrote `tsan`/`msan`/`asan`/`lsan` `mod.spl` and `mem_tracker` in both
   nogc tiers. That changed public signatures (`tsan_lock_acquire`,
   `msan_check_init`, `msan_check_overlap`), removed TSan lock-order
   detection, changed `*_reset` and severity semantics, and moved the
   implementation tier. Eighteen pre-existing specs call the old surface and
   `check-private-import-baseline.shs` failed with 35 stale rows. Those files
   are back to their `release/1.0.0` content. Net difference from the base in
   pre-existing facade files: LSan added to enable/disable-all (2 lines per
   root facade), the lease hook in `mem_enable`/`mem_disable`, and the UBSan
   fixes.
2. **UBSan** keeps the corrected implementation, at its base location
   (`nogc_sync_mut` owns it, `nogc_async_mut` re-exports), and `ubsan_reset`
   disables again as before.
3. **`nil` → `None`** in 18 new source files (139 sites) and in the lane's own
   specs and fixtures: `check-nil-outside-unsafe-added.shs` is a blocking push
   gate.
4. **`primitive_api` allowances** with reasons on `semantic_origin_v1.spl`,
   `sanitize_attrs_v1.spl` and two `driver_xray_policy.spl` wrappers.
5. **`rt-base` unit manifest** declares the new `common/rt_base` root.
6. History was squashed to two commits so the range carries no
   rewrite-then-restore of the facade files. The first implementation's tip is
   kept locally at `refs/tmp/spy-wp1a-inversion` (`c2e38289b47`).

## 3. Open items

| Item | Why it is open | Resume |
|---|---|---|
| WP-1A pack inversion; ASan first-match / bounds-overflow and LSan refcount defects | Acceptance is "legacy cooperative API specs green"; this host cannot execute a spec | Needs a spec runner. Move implementations verbatim, repoint the source-guard specs, remove stale private-import rows by hand. Plan § 5 |
| `sklee_analyze_pool_fixture_v1` returns a fixed witness | `spy sklee run` without a profile and `spy demo-joint` print fixture constants (`expected_generation: 1`, `observed_generation: 2`) | Route the CLI through `sklee_engine_v1`, or label the output as a fixture |
| Interpreter module guard | `mir_interpreter.spl` passes `""` as the module name and `set_spy_plan_v1` has no production caller, so the never-checked and `module_filter` guards cannot fire | Thread the owning module name into `MirInterpreter` and wire the plan from the Spy session |
| Unwired modules | `highly_dynloadable_session_v1` has no importer; five others are imported only by specs and probes | Wire or delete with the owning work package |
| Review notes not verified here | `tsan_fasttrack_v1.spl` clock snapshot may alias the live array; `checked_ops_v1.spl` leaves lanes ≥ 64 unchecked; `core_engine_v1.spl` never refunds shadow cost on free | Each needs a reproducing spec first |
| Legacy and new specs | **Not executed on this host**: `bin/simple` is a dangling symlink and no seed is built | Run the 18 legacy sanitizer/mem_tracker specs and the 12 new specs on a host with a deployed CLI |

## 4. Verification at the landed tree

Gates, run against `ad7d1d4586e..HEAD` (verdict lines in the PR body):
carbon pack versions, lib unit graph, compiler/app unit graph, private-import
baseline, primitive-api-added, nil-outside-unsafe-added, nil-option-reader-mix,
text-len-unit-mix, text-encoding, sdn-row-shape, no-monomorphization,
lib-common-no-os-import, continuity-proven-setters, conflict tree, conflict
markers, tree size, runtime-API regression, stale-snapshot rewind,
bug-close-evidence, stage2-parent-runtime (2) — all PASS.

Not green, and not caused by this change:

- `check-sdn-crc32-sealed.shs` cannot run here (no xxh3 hasher). The range
  touches no sealed `.sdn` and no `.csm`.
- `gen-lib-unit-manifests.shs --check` reports `ui-model` drift: upstream added
  `common/ui/access_surface_adapter.spl` without regenerating that manifest.

Native rebuilds with the Stage-2 capsule are recorded in the evidence doc.

## 5. Carbon pack versions (vs `origin/release/1.0.0`)

| Pack | upstream → ours |
|---|---|
| simple_common | 1.25.0 → **1.26.0** |
| simple_nogc_sync_mut | 1.35.0 → **1.36.0** |
| simple_nogc_async_mut | 1.20.0 → **1.21.0** |
| simple_gc_async_mut | 1.13.0 → **1.14.0** |
| compiler_front | 1.13.0 → **1.14.0** |
| compiler_codegen | 1.15.0 → **1.16.0** |
| compiler_interp | 1.3.0 → **1.4.0** |
| compiler_driver | 1.27.0 → **1.28.0** |
| compiler_hir / compiler_mir | unchanged (upstream 1.14.0 / 1.10.0) |

## 6. Stage-2 compiler gotchas met while implementing

Each already has a tracking doc under `doc/08_tracking/bug/`; none is new.

1. Bare enum variant collision across modules → `enum_variant_resolved_globally_by_bare_name_httpmethod_collision_2026-09-06.md`. Workaround applied: unique-prefixed variants.
2. `u64?` payload unboxes as 0 in Cranelift → `jit_if_val_f64_optional_f32_u64_payload_garbage_2026-11-06.md` (fixed in source, the capsule predates it). Workaround applied: `i64?`.
3. Struct-parameter `[T]` field reassignment does not reach the caller → `struct_param_scalar_fields_detach_array_fields_alias_2026-09-03.md`. Workaround applied in `tsan_fasttrack_v1.spl`.
4. No-GC `core-c-bootstrap` heap growth in hot loops unless wrapped in `transient_scope_begin/end`.
5. A closure pulling `compiler.mir.*` hits the pre-existing "Failed to declare module statics" ICE; avoided by splitting `highly_dynloadable_session_v1.spl`.

One build-harness fact found while re-verifying: two `native-build` runs that
share `~/.cache/simple` at the same time fail each other with
`E-UNIT-TLDR-PROVIDER-METADATA` or spurious module ICEs. Give each concurrent
build its own `XDG_CACHE_HOME`.

## 7. Do not touch

- `.spipe/spipe`, `doc/08_tracking/test/test_db.xxh3_4b4dcc83834e0f22.csm` (pre-existing dirty files from other sessions, intentionally left unstaged).
