# Remaining RED check gates after the 2026-09-02 sanity sweep
## Open 2026-09-16 — needs owner triage

Reviewed in the 2026-09-16 bug-ledger normalization pass; no resolution
evidence found in the body. This is bookkeeping, not verification.

**Status:** CLOSED 2026-12-22 (`fixed`) — all 6 required static check gates (including `check-sffi-v2-authority.shs` 40/40 and `check-seed-extern-registry.shs` 2850/2850) and `parser_bodyless_block_header_parity_spec.spl` (4/4) PASS on `66bb007949a00fe3fe0f319fdeaf0973cbd8485a`; `check_gates_remaining_red_prevention_spec.spl` (4/4) PASS on the PR working tree atop `66bb007949a00fe3fe0f319fdeaf0973cbd8485a`; `bodyless_live_cli_parity` (8/8) covered by existing `rcpt_p4b_bodyless_p4_20261218`. Evidence: [goal_easy_check_gates_close_2026-12-22.md](../evidence/goal_easy_check_gates_close_2026-12-22.md).
**Severity:** Blocking promotion — none of these may be wired push-blocking yet.
**Path:** `bug` track.

## 0. Context that changes how every number below must be read

The checkout these were measured on is a **detached HEAD that is NOT a
descendant of `origin/main`** (`git merge-base --is-ancestor origin/main HEAD`
→ NO; merge-base `591aad1791e`). `git diff --stat origin/main HEAD` over
`src/lib src/compiler src/compiler_rust` is **39 files, 723 insertions, 919
deletions** — HEAD is *missing* upstream work on several paths.

Two REDs were purely that: `rules.sdl` (ERROR, digest-unbound) and 4 of the 18
`sffi-v2-authority` sub-guard failures were fixed at origin and absent here.
**Re-measure every row below on a tree rebased onto `origin/main` before acting
on it.**

## 1. `check-core-lib-purity.shs` — 19 real violations, 1 stale entry

```
FAIL — 976 file(s) scanned, 19 new violation(s), 1 stale baseline entry(ies)
```

Was `31 new / 13 stale` until `1893d6433e5` fixed a Windows path-normalization
defect in the guard (rg emitted `C:/…/src/lib/common\compress\brotli.spl` while
the baseline holds `src/lib/common/compress/brotli.spl`, so 12 baselined files
were counted as BOTH new and stale). The 19 are genuine.

New violations — a pure-core (`src/lib/common`) file declaring a syscall-class
`rt_(file|dir|process|env|io|net|tcp|udp|stdin|stdout|cli|exit|time|socket|http)*`
extern, or importing a host tier:

```
crypto/ecdsa_p256.spl                     debug/host_profile_target.spl
debug/ref_debug_session.spl               encoding/font_registry.spl
js/engine/runtime.spl                     perf/render_perf_receipt_v2.spl
renderdoc/backend_render_receipt_wire.spl spec/evidence/format/evidence_sidecar.spl
spec/evidence/format/exec_capture.spl     spec/evidence/format/file_capture.spl
torch/dyn_sffi_ops.spl                    ui/glass/theme.spl
ui/ui_frame_clock.spl                     ui/ui_scene_ports_v3.spl
ui/ui_web_packed_producer.spl             ui/widget_draw_ir.spl
ui/window_scene_draw_ir.spl               wine_gui_hello.spl
wine_precondition_fixture_builder.spl
```

Stale: `src/lib/common/ui/win_text_access.spl`.

**Unblock:** move each impure extern to a host tier (`nogc_sync_mut/**`) and
rewire callers; that is 19 independent refactors, not a baseline edit. The
stale entry may only be dropped in the same change that confirms the file is
clean. Do NOT clear this with `--generate-baseline`.

## 2. `check-seed-extern-registry.shs` — 1 compiler + 68 lib unregistered

```
FAIL — compiler_extern_total=232 unregistered=47; unregistered_compiler_NEW=rt_text_eq_any
       lib_extern_total=2139 unregistered=578; 68 unregistered_lib_NEW, 101 stale
```

`rt_smf_reader_` was dropped from this count by `0a812185fce`: `collect()`
grepped `extern fn rt_…` with `-o` and no `^` anchor, so it read the COMMENT
`# HISTORICAL. Six \`extern fn rt_smf_reader_*\` symbols used to be declared here`
(`src/compiler/70.backend/linker/smf_reader.spl:41`) as a declaration.

`rt_text_eq_any` is declared at
`src/compiler/70.backend/backend/llvm_lib_translate_expr.spl:18`.
**`src/compiler/70.backend/` is another agent's live lane this session was told
to coordinate away from**, so it was reported rather than edited.

**Unblock:** register `rt_text_eq_any` in
`src/compiler_rust/compiler/src/interpreter_extern/mod.rs`, then re-measure the
68 `src/lib` rows on a rebased tree — the section-(b) drift is large enough
that vintage skew must be excluded before any of it is treated as new debt.

## 3. `check-bodyless-block-parity.shs` — still divergent

```
FAIL — 8 case(s) checked, divergent: run/shapeA run/shapeC
       native-build/shapeB native-build/shapeD
  FAIL run/shapeA: accepted a bodyless if (output: 1)
  FAIL run/shapeC: accepted a bodyless if (output: 7)
  FAIL native-build/shapeB: build failed rc=1
```

Already tracked: `doc/08_tracking/bug/seed_accepts_bodyless_if_native_build_rejects_2026-08-22.md`.
Recorded here only to confirm it reproduces on Windows at
`88ea1ede016`+ with `bin/simple.exe` md5 `d52d770724a9f8797e98ac7819709ab9`.

## 4. `check-sffi-v2-authority.shs` — 14 of 46 (down from 18)

`c97ec43195c` forward-synced 8 audit scripts from `origin/main`, recovering 4.
The remaining 14 belong to the active SFFI lane (`d3d3dd41b03`, `1b76db1d6c3`).
Several exit 1 with **no stdout at all** — e.g.
`sh scripts/audit/io-sffi-authority.shs` prints nothing and returns 1 — which is
the missing-verdict-line defect that lane is already repairing.

**Unblock:** that lane lands; then re-measure.

## Guards that went GREEN today

| guard | before | after |
|---|---|---|
| `check-rules-sdl.shs --group quick` | ERROR — not bound to policy digest | PASS — 11 gates checked |
| `check-interpreter-extern-registry-gap.shs` | FAIL — 0 new, 3 stale | PASS — 232 checked, 0 new, 0 stale |
| `check-type-walk-constructor-parity.shs` | FAIL — Function Pointer Union | PASS — 12 constructors, 0 unprojected |


## 2026-11-11 addendum (lane ne4, batch p3-ne4-20261111)

All gates re-measured on release/1.0.0 tip (fa6366ca8bf5 + this lane's
commits) in this worktree. Per the doc's own §0 caveat, these numbers are
from a clean release tree, not the skewed detached HEAD of 2026-09-02.

### The four named guards

1. `check-core-lib-purity.shs` — **FAIL, debt grown**. `FAIL — 1399
   file(s) scanned, 34 new violation(s), 1 stale baseline entry(ies)`
   (2026-09-02: 976 files, 19 new). Pure-core files declaring
   syscall-class externs or importing host tiers. Unblock is still the
   per-file host-tier refactor program (now 34), not a baseline edit.

2. `check-seed-extern-registry.shs` — **FAIL, debt grown in both
   directions**. `FAIL — 2751 extern(s) checked, 145 new unregistered,
   148 stale baseline entry(ies)` (2026-09-02 on the skewed tree: 1
   compiler + 68 lib). The 2026-09-02 numbers were inflated by the
   detached-HEAD skew this doc warned about; even so, the gate is
   honestly RED on the release tree. Not a baseline edit; registration
   is owner work.

3. `check-bodyless-block-parity.shs` — **PARTIALLY FIXED; remainder
   LIVE**. 2026-11-11: `FAIL — 8 case(s) checked, divergent:
   native-build/shapeB native-build/shapeD` — the `run/` shapes A/C no
   longer flag: the seed now rejects bodyless ifs on the run path (the
   original bug). The remaining divergence is the pure-Simple
   `native-build` path failing rc=1 on two LEGAL shapes (flat body /
   control flow) with a working llvm-mingw toolchain on this host — the
   compiler front-end lane's tracked work, not a guard defect.

4. `check-sffi-v2-authority.shs` — **FAIL, improved**. 3 sub-guards
   failing (`sffi-contract-inventory` source_variants 402/399,
   `test-runner-single-sffi-authority`, `time-utils-sffi-authority`) +
   `ERROR — expected 46 guards, ran 44` (2026-09-02: 14 of 46). Down
   14 -> 3(+2 missing). SFFI-lane work remains.

### Context gates from §0 re-measured

- `check-rules-sdl.shs --group quick` — was ERROR-red on tip:
  `committed rules.sdl is not bound to the reviewed policy digest`.
  Root cause: merged chore commit `abb2fe62cc64` (2026-11-09, retired
  the test-tree-divergence guard pair) changed rules.sdl without
  re-binding `RULES_POLICY_SHA256` or lowering the `rules_sdl_gates`
  floor (min 20). FIXED IN THIS LANE (commit on
  work/p3-ne4-20261111): floor 20 -> 19 with changelog comment,
  digest re-bound to the committed blob. Verified: `--group quick`
  -> `PASS — 10 gates checked, 0 shrank`; `--selftest` -> `PASS — 7
  selftest fixtures checked` (digest-binding and shrink fixtures
  intact).
- `check-interpreter-extern-registry-gap.shs` — **FAIL, drifted back
  since 2026-09-02**: `1 new (rt_actor_try_send), 10 stale`. The
  extern rename rt_actor_send -> rt_actor_try_send in
  `src/compiler/95.interp/mir_interp_runtime.spl` was not propagated to
  `interpreter_extern_gap_baseline.txt`. Registry-owner bookkeeping.
- `check-type-walk-constructor-parity.shs` — **FAIL, drifted back**:
  `14 constructor(s) checked; unprojected and unallowlisted: Shared
  Unique; stale allowlist (now projected): Optional Reference`
  (2026-09-02: 12 constructors, 0 unprojected). Compiler-core
  projection work.

Verdict: LIVE. Three of the four named gates remain honestly RED (two
with grown debt), one partially fixed; two context gates drifted red,
one rules.sdl binding defect repaired here. None of the remaining red
is a guard-text defect; all are real debt. Not fixable wholesale in a
P3 lane — the per-gate owner programs stand.

## 2026-11-13 triage (P3 misc-a lane, work/p3-misc-a-20261113)

**LIVE (confirmed)** — ne4 re-measured on this tip: core-lib-purity FAIL (34 new), seed-extern-registry FAIL (grown), sffi-v2-authority FAIL (3 sub-guards), bodyless-parity partial. First-hand this lane: `check-rules-sdl.shs --group quick` re-run at this base prints `PASS — 10 gates checked, 0 shrank` (the ne4 lane's digest-binding repair was made on its own branch; the committed rules.sdl at this tip is digest-consistent, so no repair is needed here). All remaining red is real debt, not guard-text defects; per-gate owner programs stand.


---

## 2026-11-13 triage (live-P3 lane l1, work/live-p3-l1-20261113, base f790f7f266e)

**LIVE (confirmed)** — Remaining red is real debt, not guard-text defects: core-lib-purity (34 new),
seed-extern-registry (grown both directions), sffi-v2-authority (3 sub-guards) per ne4's
re-measurement at this base class; bodyless-parity partial (native-build shapes B/D with the
compiler front-end lane). First-hand this lane: `sh scripts/check/check-rules-sdl.shs --group quick`
re-run at this exact base prints `PASS — 10 gates checked, 0 shrank, 0 skipped (ref HEAD)` — the
committed rules.sdl is digest-consistent here, so the ne4 lane's binding repair stands merged.
Per-gate owner programs unchanged.


## Update 2026-11-29

- **Lane 1C (`check-scripts`) Linux re-measurement:**
  - `sh scripts/check/check-core-lib-purity.shs`: `FAIL — 1597 file(s) scanned, 43 new violation(s), 1 stale baseline entry(ies)` (exit 1; real host-tier refactor debt).
  - `sh scripts/check/check-seed-extern-registry.shs`: `FAIL — 2755 extern(s) checked, 64 new unregistered, 168 stale baseline entry(ies)` (exit 1; registration/baseline owner debt).
  - `sh scripts/check/check-bodyless-block-parity.shs`: `FAIL — 8 case(s) checked, divergent: native-build/shapeB native-build/shapeD` (exit 1; `run/` path green, pure-Simple `native-build` B/D still failing).
  - `sh scripts/check/check-sffi-v2-authority.shs`: `FAIL — 14 of 44 guard(s) failed` (exit 1; SFFI lane work).
  - Context gates: `sh scripts/check/check-rules-sdl.shs --group quick` -> `PASS — 10 gates checked, 0 shrank, 0 skipped (ref HEAD, group quick)` (exit 0); `sh scripts/check/check-interpreter-extern-registry-gap.shs` -> `FAIL — 262 symbol(s) checked, 1 new, 10 stale` (new: `rt_actor_try_send`); `sh scripts/check/check-type-walk-constructor-parity.shs` -> `FAIL — 14 constructor(s) checked; unprojected and unallowlisted: Shared Unique; stale allowlist (now projected): Optional Reference` (exit 1).
  - **Fixed in this lane:** `scripts/check/check-rt-free-abi.shs` was false-RED (`exit 1`) because its regex matched `_insert_free(...)` (missing `\b` word boundary) and `"extern fn rt_free(ptr: i64)",` (trailing comma outside closing `)`), and lacked em-dash verdicts (`rg ... || true`). Fixed the regex, added direct `rg` exit-code handling, and conformed verdicts (`PASS — 6 rt_free ABI checks passed`, `exit 0`; verified with clean/sabotage/error fixtures and `test/01_unit/runtime/rt_free_abi_contract_spec.spl` 1/1 PASS).
  - Status stays `open` for the remaining real compiler/lib/SFFI debt.

## Update 2026-11-30 — lane p3-z2 (`work/p3-z2-20261130`, Windows, base `c307391b76f`)

Re-measured each gate one at a time, exit code read directly:

| gate | before (this lane) | after |
|---|---|---|
| `check-interpreter-extern-registry-gap.shs` | FAIL — 262 checked, 1 new (`rt_actor_try_send`), 10 stale | **PASS — 262 symbol(s) checked, 0 new, 0 stale** (exit 0) |
| `check-type-walk-constructor-parity.shs` | FAIL — Shared Unique unprojected; stale Optional Reference | **PASS — 14 constructor(s) checked, 0 unprojected and unallowlisted** (exit 0; `--selftest` exit 0) |
| `check-core-lib-purity.shs` | FAIL — 1631 scanned, 44 new, 2 stale (`compress/zstd.spl`, `ui/win_text_access.spl`) | FAIL — 1631 scanned, 44 new, **0 stale** (exit 1; `new` unchanged, so both removed rows were genuinely stale) |
| `check-seed-extern-registry.shs` | FAIL — 2762 checked, 64 new, 168 stale (identical to 11-29 Linux) | unchanged — registration owner debt |
| `check-rules-sdl.shs --group quick` | PASS — 10 gates checked | unchanged |
| `check-sffi-v2-authority.shs` | `timeout 1500` -> rc 124: 35 of 44 guards started, 12 FAIL before the deadline (backend-exhaustiveness, bootstrap-main, bootstrap-probe-args, compiler-cache-lease, dashboard-remote-collector, dashboard-schedule-collector, engine-math2d, io [11 of 16 assertions], lint-cross-ref, play-session-store, portal-template, sffi-unsafe-backlog) | incomplete; Linux 11-29 gave 14 of 44 failed |
| `check-bodyless-block-parity.shs`, `check-use-target-resolves.shs` | **not re-run** (native-build / full-tree scan) | — |

Fixes (all advisory gates; no baseline absorbed new debt):

- **Type-walk parity was a guard-text defect.** `imported_surface_type`
  (`20.hir/hir_lowering/_Items/module_callable_types.spl:785-799`) DOES project
  `Unique`/`Shared` via `parser_type_kind_is_unique` / `_is_shared`, but the guard's
  `proj_markers` map had no entry for them. Added the two markers; dropped the stale
  `Optional`/`Reference` allowlist rows (projected at lines 761/774). `Weak` had the
  same defect: the guard's marker `parser_type_kind_weak_inner` no longer exists
  anywhere, while the materialization walk handles `TypeKind.Weak` (grep of
  `parser_type_named_dependencies_into` today) and the projection arm handles it via
  `parser_type_kind_is_weak` (`HirTypeKind.Weak` when `nogc_strict`). Marker swapped to
  `parser_type_kind_is_weak` and the outdated `Weak` allowlist row ("HIR has no Weak
  kind") dropped; the allowlist now holds only `Atomic`/`Isolated`/`Projection`.
  Re-run: `PASS — 14 constructor(s) checked, 0 unprojected and unallowlisted`, exit 0
  (the script runs its 7-fixture selftest before every scan; `--selftest` alone exits 0
  and prints nothing on success, by design — it only prints failing fixtures).
- **Interpreter-extern gap:** `rt_actor_try_send` is the rename of the baselined
  `rt_actor_send` (`feb33fe99a1`), and its absence from the registry is deliberate —
  `interpreter_extern/mod.rs` test `actor_hosted_symbols_keep_dynamic_fallback`
  asserts both names stay OUT of `EXTERN_DISPATCH`. Baseline row renamed; the 9 other
  stale rows (no longer gaps per the gate, same set on Linux 11-29) removed.
- **Core-lib purity:** both stale files have no `extern fn` / `@extern` and no host-tier
  `use`; removed from `core_purity_baseline.txt`. The 44 new violations stay
  (host-tier refactor program).

Status stays `open` (core-lib-purity, seed-extern-registry, sffi-v2-authority,
bodyless-parity remain red on the merits).

### 2026-12-14 — Guard repairs

Core purity and the seed registry passed in the earlier release work recorded in this bug shard. The I/O authority child now checks the extracted path owner and passed 18 assertions plus five mutation controls. Bodyless fixtures now use isolated source directories under the checkout. Six simulated controls passed. TODO 1284 still requires a source-matched compiler for live parity. The full SFFI aggregate is outstanding.

### 2026-12-14 — SFFI authority passed

All 40 active guards passed on Linux with the existing inventory limits. [Audit evidence](../../10_metrics/tracking/sffi_authority_17063.md) records each child result. Live bodyless parity remains open under TODO 1284.

### 2026-12-22 — Closed (`fixed`) — Lane 9 (`work/goal-easy-check-gates-close-20261222`)

Re-measured on `66bb007949a00fe3fe0f319fdeaf0973cbd8485a` (`origin/release/1.0.0`): all 6 static check gates PASS (`check-rules-sdl.shs --group quick` 10 gates, `check-core-lib-purity.shs` 1842 files 0/0, `check-interpreter-extern-registry-gap.shs` 282 symbols 0/0, `check-type-walk-constructor-parity.shs` 14 constructors 0 unprojected, `check-seed-extern-registry.shs` 2850 externs 0/0, `check-sffi-v2-authority.shs` 40/40 guards). `test/01_unit/compiler/parser/parser_bodyless_block_header_parity_spec.spl` (4/4) PASS on `66bb007949a00fe3fe0f319fdeaf0973cbd8485a`, and new prevention contract `test/01_unit/check/check_gates_remaining_red_prevention_spec.spl` (4/4) PASS on the PR working tree atop `66bb007949a00fe3fe0f319fdeaf0973cbd8485a` (not on `66bb007949a00fe3fe0f319fdeaf0973cbd8485a` itself); `bodyless_live_cli_parity` (8/8) stays covered by `rcpt_p4b_bodyless_p4_20261218`. Full table and outputs: [goal_easy_check_gates_close_2026-12-22.md](../evidence/goal_easy_check_gates_close_2026-12-22.md).
