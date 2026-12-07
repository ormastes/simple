# Temporary Phase 3 compiler enum-owner qualification

Status: FIXED (2026-12-07; verified on Linux ARM64; all `TEMPORARY_BOOTSTRAP_WORKAROUND_P3_OR_18` tags retired).

Full LLVM Phase 3, source a0e3b4ff2 / producer aa404c21, completed 1,160 HIR module attempts: 1,142 PASS/CACHE_STORED and 18 FAILED with 86 strict OR-binding diagnostics. No object was attempted because the aggregate HIR guard stopped the pipeline. The twelve compiler files in this change account for 53 diagnostics; six plugin files are a separate owned change.

Evidence: `/mnt/c/Temp/simple-phase3-latest-ord-baseline-evidence-20261010/failed-file-manifest.json` and the sibling complete log/queue archive.

Tag: **TEMPORARY_BOOTSTRAP_WORKAROUND_P3_OR_18**. Qualify only unit alternatives in affected OR arms using the actual declared enum owner. Keep payload bindings, branch order, guards and bodies unchanged. Explicit named imports expose the owner where the original code had only a wildcard route. This does not weaken the binding validator or fix type propagation; it is a removable source workaround while the compiler defect is investigated.

The sibling JSON records every before/after arm and declaration evidence. The fixture imports actual owners and covers member/nonmember dispatch; execution is pending. Required continuation: normal-fingerprint HIR reuse, compile all eighteen changed files and dependent closure, then mono/MIR/object diagnostics. Manual linking requires a complete compatible object/entry/runtime manifest; the independent 1,000-unit diagnostic objects are not automatically compatible full-compiler inputs.

**Revalidated 2026-11-02: still plausible because SOURCE REVIEW ONLY; native regressions UNEXECUTED; no merged fix commit with a passing regression is cited in this doc.**

## Verification Update (2026-12-07, Batch A1-V3, Linux ARM64)

- **Seed interpreter specs (`bin/local/simple --mode=interpreter`):**
  - `test/01_unit/compiler/mir/or_unit_alternative_owner_spec.spl`: `11/11 PASS`
  - `test/01_unit/compiler/50.mir/enum_match_or_arm_lowering_spec.spl`: `PASS`
  - `test/01_unit/compiler/50.mir/enum_match_or_binding_lowering_spec.spl`: `PASS`
  - `test/01_unit/compiler/20.hir/plugin_bare_unit_or_owner_spec.spl`: `6/6 PASS`
- **Stage-3 LLVM native probe (`/home/yoon/dev/simple/bin/simple native-build --backend llvm`):**
  - `p10_or_unit` (`Skip | Stop: ()` / `Write(v)` match lowering): `BUILD_RC=0`, `P10_DIRECT_RC=0` (`r1=0 r2=0 r3=99`, `PASS:p10_or_unit`)
- **Workaround audit:** 0 `TEMPORARY_BOOTSTRAP_WORKAROUND_P3_OR_18` tags remain in `src/`.
- **Disposition:** `fixed` (`close_evidence`: `or_unit_alternative_owner_spec.spl` + `plugin_bare_unit_or_owner_spec.spl`).
