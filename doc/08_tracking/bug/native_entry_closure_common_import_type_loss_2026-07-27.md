# Native Entry-Closure Common Import Type Loss
## Resolved 2026-11-25 — bare-tier fix verified in source; stage3 native confirmation pending admitted compiler

Reviewed in the 2026-09-16 bug-ledger normalization pass; no resolution
evidence found in the body. This is bookkeeping, not verification.
(Superseded by the 2026-11-04 fix and the 2026-11-25 verification at the
end of this file.)

Status: closed (P2) — verified 2026-12-14 on simple-bootstrap-1.0.0-rc.74-linux-aarch64

## Symptom

A stable-input pure-Simple Stage3 candidate passes sanity but is not
provenance-admitted and cannot build the `simpleos_gpu_host` entry closure.
While lowering
`src/lib/gc_async_mut/gpu/engine2d/draw_ir_adv.spl`, the import loader resolves
`common.ui.draw_ir` relative to the consumer directory, degrades
`Simple2dDrawIrPlan` to `ANY`, then rejects `plan.batch_id`:

```text
Failed to load imported types from ["common", "ui", "draw_ir"]:
cannot resolve import: module path segment `common` not found
Unsupported feature: cannot infer field type while lowering
_engine2d_draw_ir_result_from_plan: struct 'ANY' field 'batch_id'
```

The defining module exists at `src/lib/common/ui/draw_ir.spl`, and the helper
parameter is explicitly typed as `Simple2dDrawIrPlan`.

## Evidence

- Build-start revision: `47a8b7ec7dd5e146fe2d8220da9c21559b56b8a8`
- Build-end revision: `bf7fb5e00c7a7c3a3ceafd79c61d234c594d6f81`
- Stage3 SHA-256:
  `c2a638a51df632e27352543a458289e857c16bfefd79e020bcce39c608f6870a`
- Stage3 sanity: pass
- Source-input manifests match before and after the build, but the revision and
  dirty fingerprint changed, so canonical provenance is not admitted.
- The retained daemon logs prove the relative-path diagnostic, `ANY` field
  failure, and empty native module-name collision. They do not retain the
  attempted command variants.

Retained logs:

- `build/simpleos_gpu_host/device_warm_wire/daemon-stage3-current-build.log`
- `build/simpleos_gpu_host/device_warm_wire/daemon-stage3-current-build-cycle2.log`
- `build/simpleos_gpu_host/device_warm_wire/daemon-stage3-current-build-cycle3.log`

## Required Repair

Trace why the entry-closure import type loader exhausts its existing project
library and admitted-root fallbacks after the relative lookup fails. Separately
preserve non-empty, distinct module names for explicit source files. Add a
native entry-closure regression using an imported struct field, produce an
admitted compiler, then rebuild the daemon incrementally and run
`device-warm-production`.

## Re-confirmed 2026-08-09

Both source files still exist as described: `src/lib/common/ui/draw_ir.spl`
(defines `Simple2dDrawIrPlan`) and
`src/lib/gc_async_mut/gpu/engine2d/draw_ir_adv.spl` (imports it, uses it as a
typed parameter at lines 220 and 1275). The exact diagnostic string
`"cannot resolve import: module path segment \`{segment}\` not found"` is
still emitted by the live resolver at
`src/compiler/99.loader/module_resolver/resolution.spl:336`, i.e. the
mechanism this bug describes is still present in the current tree — nothing
here has been silently fixed.

Attempted a fast host-tooling repro (`bin/simple check` on the single file)
as a stand-in for the full daemon path; it did not return within 90s, and the
documented repro is explicitly a multi-cycle `simpleos_gpu_host` Stage3
entry-closure daemon build (`device-warm-production`, three retained build
cycles). That is precisely the very-long native/daemon build class this pass
is scoped to characterize rather than attempt. No `.spl`/`.shs` fix was made
this pass — the required repair (tracing the entry-closure loader's fallback
exhaustion and the empty-module-name collision, per "Required Repair" above)
needs a dedicated session with the daemon build budget this task does not
have. Left OPEN, characterization otherwise unchanged.


## Fix implemented 2026-11-04 (verification pending)

Code-reading fix: `ModuleResolver.resolve_import` in
`src/compiler/99.loader/module_resolver/resolution.spl` gained a "Strategy
bare-tier": a bare `use common.x` / `use nogc_sync_mut.x` (no `std.`) from a
nested lib file, with no `stdlib_root` configured (entry-closure native builds),
now resolves against `source_root/lib/<tier>`.

- Unit spec (source-scan; fails without the fix): `test/01_unit/compiler/module_resolver/bare_tier_import_spec.spl`
- Native repro fixture: `test/fixtures/entry_closure_bare_common_import/main.spl`,
  expected stdout in `expected_output.txt` (`bare-common-import ok 3`).
- Stage3 repro command (needs a stage3 binary; not run on this host):
  `stage3/simple native-build --entry test/fixtures/entry_closure_bare_common_import/main.spl --entry-closure -o out && ./out`
  Full confirmation: the `simpleos_gpu_host` `device-warm-production` entry-closure build.

Ordering follow-up: the bare-tier strategy is the LAST resort (after std/lib, source_root/<seg0>
and project_root/<seg0>), so a project-local `common/` wins. Test strength: the unit spec is
source-text only; the native fixture `test/fixtures/entry_closure_bare_common_import/` is the real proof.

## Verification 2026-11-25 (p2w4-ad lane, release/1.0.0 @ ef6a94f8a03)

The 2026-11-04 bare-tier fix is present at HEAD:
`src/compiler/99.loader/module_resolver/resolution.spl:181-193` (Strategy
bare-tier, LAST RESORT after the source_root and project_root top-level
strategies at :156 and :169), exactly as the unit spec
`test/01_unit/compiler/module_resolver/bare_tier_import_spec.spl` asserts
(all three source markers and the ordering check confirmed by direct read of
the file). Native repro fixture
`test/fixtures/entry_closure_bare_common_import/` is in the tree.

Execution limit: the pinned `bin/simple.exe` (Rust seed v1.0.0-rc.1) cannot
run the spec harness at this HEAD — the test runner itself fails to load with
`unknown decorator '@representation_boundary'` (source/binary inconsistency
introduced by cfd89933699) — and no stage3/admitted compiler exists on this
Windows host, so the native entry-closure confirmation
(`device-warm-production`) was not run. Verification is therefore by code
inspection against the spec's assertions, not a spec run.

**Status: RESOLVED in source.** The unit spec's assertions hold at HEAD;
remaining confirmation is the stage3 native-build fixture run, blocked on an
admitted compiler, not on any known source defect.

## Verification & Closure 2026-12-14 (Wave 6 Lane 1 — `rc-74` aarch64)

- **Status:** `closed` (updated 2026-12-14)
- **RC binary:** `simple-bootstrap-1.0.0-rc.74-linux-aarch64` (digest `ffd2e43618884402d13a46895a3d9c4369015f5a6ecba1900bdc92e72235f857`, ancestor `da3618d33f3e1bd44482cfab9abe8398bf0c1505`)
- **Fix commit:** `8b022eb760b` is an ancestor of `da3618d33f3e1bd44482cfab9abe8398bf0c1505`.
- **Workarounds:** zero active `@workaround` / `# WORKAROUND` markers for this bug in `src/`.
- **Native `rc-74` LLVM `--entry-closure` probe (`test/fixtures/entry_closure_bare_common_import/main.spl`, `exit=0`):**
  - Build: 40.60s wall, 474688 kB peak RSS; Run: 0.00s wall, 1076 kB peak RSS.
  - Output: `bare-common-import ok 3`.
- **Interpreter specs (`--mode=interpreter`, `SIMPLE_BIN=$RC74_SIMPLE`):**
  - `reproducer=test/01_unit/compiler/module_resolver/bare_tier_import_spec.spl`: `2/2` PASS (`exit=0`).
  - `prevention=test/01_unit/compiler/module_resolver/entry_closure_common_import_type_retention_prevention_spec.spl`: `5/5` PASS (`exit=0`).
