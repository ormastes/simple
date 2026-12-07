# Neutral common inherits GC pointer defaults but is misclassified as an allocating GC family

- **ID:** `common_gc_family_provenance_and_boundary_doc_2026_11_30`
- **Status:** FIXED (P2)
- **Severity:** P2
- **Filed:** 2026-11-30
- **Updated:** 2026-11-30
- **Location:** `src/compiler/00.common/gc_config.spl:173`
- **Reproducer:** `test/01_unit/compiler/00.common/common_family_provenance_spec.spl`

## Symptom and Notes

- Baseline source examples gc_config194/222 expect common.text to be neither GC family nor allocating family, but common branch returns explicit module GC. Accepted runtime_family_tier_defaults ADR says common stays tier-neutral without allocation policy. gc_boundary_check174 says common inherits default pointer mode. Minimal correction preserves Gc mode with default inherited provenance.
- Companion stale gc_boundary_check348 source example expects GC to NoGC warning0. Existing real gc_boundary_check_spec20 explicitly requires symmetric warning1; current implementation rule3 matches. Correct only stale documentation expectation; no boundary-policy relaxation. Usage telemetry unavailable, no estimated token or release qualification claims.
- Focused canonical default Simple interpreter runner exit0 at90.74s: declared3 executed3 passed3 failed0 skipped0 blocked0 dropped0. Tests call actual compiler APIs and preserve Gc pointer mode while common provenance becomes default inherited. Docgen and documentize each1complete0stubs; final deny-blocker scan exit0. No prior green boundary specification rerun and no boundary policy relaxation.

## Difficulty

- Level 2: Localized provenance correction and stale example alignment with existing symmetric enforcement, preserve default pointer semantics

## Verification 2026-12-07 (ARM64 Linux, goal-a2-a2-6)

- Seed T0/SSpec interpreter (`bin/local/simple test --mode=interpreter --no-db --no-session-daemon`):
  - `test/01_unit/compiler/00.common/common_family_provenance_spec.spl`: 3/3 PASS
  - `test/01_unit/compiler/semantics/gc_boundary_check_spec.spl`: 20/20 PASS
